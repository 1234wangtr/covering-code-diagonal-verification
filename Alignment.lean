import Std

/-! Aligning the cells, the finite combinatorial argument.
    A finite domain is given by a complete duplicate-free enumeration.
    The two distinguished blocks are irrelevant: only the p cells are used.
    Points outside those cells are allowed. -/
namespace Diagonal.Alignment
noncomputable section
open Classical

structure Domain (A : Type) where
  xs : List A
  nd : xs.Nodup
  all : ∀ a, a ∈ xs

def ind (P : Prop) : Nat := if P then 1 else 0

variable {A B : Type}

namespace Domain
def total (T : Domain A) (f : A → Nat) := (T.xs.map f).sum
def num (T : Domain A) (P : A → Prop) := T.total (fun a => ind (P a))

variable (T : Domain A) (U : Domain B)

theorem mono {f g : A → Nat} (h : ∀ a, f a ≤ g a) : T.total f ≤ T.total g := by
  unfold total
  induction T.xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem add (f g : A → Nat) : T.total (fun x => f x + g x) = T.total f + T.total g := by
  unfold total
  induction T.xs with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem constant (c : Nat) : T.total (fun _ => c) = T.xs.length*c := by
  unfold total
  induction T.xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

theorem swap (f : A → B → Nat) :
    T.total (fun x => U.total (f x)) = U.total (fun y => T.total (fun x => f x y)) := by
  unfold total
  induction T.xs with
  | nil => simpa [total] using (U.constant 0).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (U.add _ _).symm

theorem witness {P : A → Prop} {x : A} (hx : P x) : 1 ≤ T.num P := by
  have hm := T.all x
  unfold num total
  revert hm
  induction T.xs with
  | nil => simp
  | cons a l ih =>
    intro hm
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with h|h
    · subst a; simp [ind, hx]
    · have := ih h; omega

theorem zero {P : A → Prop} (hp : ∀ a, ¬ P a) : T.num P = 0 := by
  unfold num
  simp only [ind, hp, if_false]
  rw [T.constant, Nat.mul_zero]

theorem uniq {P : A → Prop} (h : ∀ a b, P a → P b → a = b) : T.num P ≤ 1 := by
  have nd := T.nd
  unfold num total
  revert nd
  induction T.xs with
  | nil => simp
  | cons a l ih =>
    intro nd
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp nd
    by_cases ha : P a
    · have he : (l.map (fun x => ind (P x))).sum = 0 := by
        have aux : ∀ x ∈ l, ¬ P x := fun x hx hp => hn ((h x a hp ha) ▸ hx)
        clear ih hn hl nd
        induction l with
        | nil => rfl
        | cons x xs hi =>
          have hh := aux x (by simp)
          have h0 := hi (fun y hy => aux y (by simp [hy]))
          simp [ind, hh] at h0 ⊢
          exact h0
      simp only [List.map_cons, List.sum_cons, he]
      simp [ind, ha]
    · simp only [List.map_cons, List.sum_cons]
      simpa [ind, ha] using ih hl

theorem unique {P : A → Prop} (h : T.num P ≤ 1) {x y : A} (hx : P x) (hy : P y) :
    x = y := by
  have mx := T.all x
  have my := T.all y
  unfold num total at h
  have hit (z : A) (hz : P z) (t : List A) (ht : z ∈ t) :
      1 ≤ (t.map (fun x => ind (P x))).sum := by
    induction t with
    | nil => contradiction
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ht with he|he
      · subst a; simp [ind, hz]
      · have := ih he; omega
  revert mx my h
  induction T.xs with
  | nil => simp
  | cons a l ih =>
    intro h mx my
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp mx with he|he <;> rcases List.mem_cons.mp my with hf|hf
    · exact he.trans hf.symm
    · subst a; have := hit y hy l hf; simp only [ind, if_pos hx] at h; unfold ind at this; omega
    · subst a; have := hit x hx l he; simp only [ind, if_pos hy] at h; unfold ind at this; omega
    · exact ih (by omega) he hf

/-- Count left vertices admitting a witness by summing the fiber bounds. -/
theorem charge (P : A → Prop) (R : A → B → Prop) (g : B → Nat)
    (give : ∀ i, P i → ∃ j, R i j)
    (bound : ∀ j, T.num (fun i => R i j) ≤ g j) :
    T.num P ≤ U.total g := by
  have h : T.num P ≤ T.total (fun i => U.num (R i)) := by
    apply T.mono
    intro i
    by_cases hi : P i
    · obtain ⟨j,hj⟩ := give i hi
      exact Nat.le_trans (by simp [ind, hi]) (U.witness (x := j) hj)
    · simp [ind, hi]
  unfold num at *
  rw [T.swap U (fun i j => ind (R i j))] at h
  exact Nat.le_trans h (U.mono bound)
end Domain

/-- The same p labels index the ordinary cells of every partition. -/
structure System (I X G : Type) where
  ids : Domain I
  pts : Domain X
  cell : G → I → X → Prop
  disj : ∀ {g i j x}, cell g i x → cell g j x → i = j

namespace System
variable {I X G : Type} (S : System I X G)

def apart (u v : G × I) := ∀ x, S.cell u.1 u.2 x → S.cell v.1 v.2 x → False

/-- Assumption 1 in the weighted antichain lemma. Repetitions of a
    partition are allowed among the tags. -/
def NoPacking : Prop :=
  ∀ L : List (G × I), L.Pairwise S.apart → L.length ≠ S.ids.xs.length + 2

def region (f : G) (x : X) := ∃ i, S.cell f i x
def deg (f g : G) (i : I) := S.pts.num (fun x => S.cell f i x ∧ S.region g x)
def overlap (f g : G) := S.pts.num (fun x => S.region f x ∧ S.region g x)
def excess (f g : G) := S.overlap f g + 1 - S.ids.xs.length

def meets (f g : G) (i j : I) := ∃ x, S.cell f i x ∧ S.cell g j x
def link (f g : G) (i j : I) :=
  S.meets f g i j ∧ S.deg f g i = 1 ∧ S.deg g f j = 1
def empty (f g : G) (i : I) := ¬∃ j, S.link f g i j
def aligned (f g : G) (i : I) (x : X) := ∃ j, S.link f g i j ∧ S.cell g j x

theorem excess_symm (f g : G) : S.excess f g = S.excess g f := by
  unfold excess overlap
  simp only [and_comm]

theorem sum_deg (f g : G) : S.ids.total (S.deg f g) = S.overlap f g := by
  unfold deg overlap Domain.num
  rw [S.ids.swap S.pts (fun i x => ind (S.cell f i x ∧ S.region g x))]
  have point (x : X) :
      S.ids.num (fun i => S.cell f i x ∧ S.region g x) = ind (S.region f x ∧ S.region g x) := by
    by_cases h : S.region f x ∧ S.region g x
    · obtain ⟨i,hi⟩ := h.1
      rw [show ind (S.region f x ∧ S.region g x) = 1 by simp [ind,h]]
      exact Nat.le_antisymm (S.ids.uniq (fun _ _ a b => S.disj a.1 b.1))
        (S.ids.witness (x := i) ⟨hi,h.2⟩)
    · rw [S.ids.zero (fun i hi => h ⟨⟨i,hi.1⟩,hi.2⟩)]
      simp [ind,h]
  exact congrArg S.pts.total (funext point)

theorem misses (no : S.NoPacking) (f g : G) :
    S.ids.num (fun i => S.deg f g i = 0) ≤ 1 := by
  apply S.ids.uniq
  intro i k hi hk
  apply Classical.byContradiction
  intro ne
  let L := S.ids.xs.map (fun j => (g,j))
  have hp : L.Pairwise S.apart :=
    List.pairwise_map.mpr (S.ids.nd.imp (fun h _ a b => h (S.disj a b)))
  have dis (u : I) (h : S.deg f g u = 0) :
      ∀ y ∈ L, S.apart (f,u) y := by
    intro y hy x a b
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    have ht : 1 ≤ S.deg f g u := S.pts.witness (x := x) ⟨a,j,b⟩
    omega
  apply no ((f,i)::(f,k)::L)
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, dis k hk, hp⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · subst y; exact fun _ a b => ne (S.disj a b)
    · exact dis i hi y e
  · simp [L]

/-- Total excess and the two charges for multiply hit cells. -/
theorem incidence_bounds (no : S.NoPacking) (f g : G) :
    S.ids.xs.length ≤ S.overlap f g + 1 ∧
    S.ids.num (fun i => 2 ≤ S.deg f g i) ≤ S.excess f g ∧
    S.ids.total (fun i => if 2 ≤ S.deg f g i then S.deg f g i else 0) ≤
       2*S.excess f g := by
  let v := S.deg f g
  have h1 := S.ids.mono (f := fun i => 1 + ind (2 ≤ v i))
    (g := fun i => v i + ind (v i = 0)) (by
      intro i; simp only [ind]; split <;> split <;> omega)
  have h2 := S.ids.mono (f := fun i => (if 2 ≤ v i then v i else 0) + 2)
    (g := fun i => (v i + ind (v i = 0)) + (v i + ind (v i = 0))) (by
      intro i; simp only [ind]; split <;> split <;> omega)
  rw [S.ids.add, S.ids.constant, S.ids.add v] at h1
  rw [S.ids.add, S.ids.constant, S.ids.add _ (fun i => v i + _), S.ids.add v] at h2
  have hm := S.misses no f g
  simp only [Domain.num] at hm
  unfold v at *
  rw [S.sum_deg] at h1 h2
  simp only [excess, Domain.num]
  omega

private theorem hit_count (f g : G) (j : I) :
    S.ids.num (fun i => S.meets f g i j) ≤ S.deg g f j := by
  apply S.ids.charge S.pts _ (fun i x => S.cell f i x ∧ S.cell g j x)
    (fun x => ind (S.cell g j x ∧ S.region f x)) (fun _ hi => hi)
  intro x
  by_cases h : S.cell g j x ∧ S.region f x
  · rw [show ind (S.cell g j x ∧ S.region f x) = 1 by simp [ind,h]]
    exact S.ids.uniq (fun _ _ a b => S.disj a.1 b.1)
  · rw [S.ids.zero (fun i hi => h ⟨hi.2,i,hi.1⟩)]
    exact Nat.zero_le _

private theorem link_unique {f g : G} {i j k : I}
    (h : S.link f g i j) (l : S.link f g k j) : i = k := by
  obtain ⟨x,a,b⟩ := h.1
  obtain ⟨y,c,d⟩ := l.1
  have he : x = y := S.pts.unique (P := fun z => S.cell g j z ∧ S.region f z)
    (Nat.le_of_eq h.2.2) ⟨b,i,a⟩ ⟨d,k,c⟩
  subst y
  exact S.disj a c

private theorem link_symm {f g : G} {i j : I}
    (h : S.link f g i j) : S.link g f j i := by
  obtain ⟨x,a,b⟩ := h.1
  exact ⟨⟨x,b,a⟩,h.2.2,h.2.1⟩

private theorem avoid {f g : G} {i j k : I}
    (h : S.link f g i j) (ne : i ≠ k) : S.apart (g,j) (f,k) := by
  intro y b c
  obtain ⟨x,a,d⟩ := h.1
  have he : x = y := S.pts.unique (P := fun z => S.cell g j z ∧ S.region f z)
    (Nat.le_of_eq h.2.2) ⟨d,i,a⟩ ⟨b,k,c⟩
  subst y
  exact ne (S.disj a c)

theorem aligned_unique {f g : G} {i k : I} {x : X}
    (h : S.aligned f g i x) (l : S.aligned f g k x) : i = k := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := l
  have he := S.disj b d
  subst v
  exact S.link_unique a c

/-- At most 1 + 3e labels are left unassigned. -/
theorem empty_bound (no : S.NoPacking) (f g : G) :
    S.ids.num (S.empty f g) ≤ 1+3*S.excess f g := by
  let large := fun i => ∃ j, S.meets f g i j ∧ 2 ≤ S.deg g f j
  have hg : S.ids.num large ≤ 2*S.excess g f := by
    refine Nat.le_trans ?_ (S.incidence_bounds no g f).2.2
    apply S.ids.charge S.ids _ (fun i j => S.meets f g i j ∧ 2 ≤ S.deg g f j)
      _ (fun _ hi => hi)
    intro j
    by_cases hj : 2 ≤ S.deg g f j
    · simpa only [hj, and_true, if_true] using S.hit_count f g j
    · rw [S.ids.zero (fun _ h => hj h.2)]
      exact Nat.zero_le _
  have hh := S.ids.mono (f := fun i => ind (S.empty f g i))
    (g := fun i => ind (S.deg f g i = 0) + ind (2 ≤ S.deg f g i) + ind (large i)) (by
      intro i
      by_cases h : S.empty f g i
      · by_cases h1 : S.deg f g i = 1
        · have hl : large i := by
            have he : ∃ x, S.cell f i x ∧ S.region g x := by
              apply Classical.byContradiction
              intro hn
              have hz : S.deg f g i = 0 := S.pts.zero (fun x hx => hn ⟨x,hx⟩)
              omega
            obtain ⟨x,a,j,b⟩ := he
            have hb : 1 ≤ S.deg g f j := S.pts.witness (x := x) ⟨b,i,a⟩
            have hn : S.deg g f j ≠ 1 := fun ht => h ⟨j,⟨x,a,b⟩,h1,ht⟩
            exact ⟨j, ⟨x,a,b⟩, by omega⟩
          simp [ind,h,hl]
        simp only [ind,h,if_true]
        split <;> split <;> split <;> omega
      · simp [ind,h])
  rw [S.ids.add, S.ids.add] at hh
  rw [S.excess_symm g f] at hg
  have h1 := S.misses no f g
  have h2 := (S.incidence_bounds no f g).2.1
  simp only [Domain.num] at *
  omega

def heavy (f g h : G) (i : I) := ∃ j, S.link f g i j ∧ 2 ≤ S.deg g h j

theorem heavy_bound (no : S.NoPacking) (f g h : G) :
    S.ids.num (S.heavy f g h) ≤ S.excess g h := by
  refine Nat.le_trans ?_ (S.incidence_bounds no g h).2.1
  apply S.ids.charge S.ids _ (fun i j => S.link f g i j ∧ 2 ≤ S.deg g h j)
    (fun j => ind (2 ≤ S.deg g h j)) (fun _ hi => hi)
  intro j
  by_cases hj : 2 ≤ S.deg g h j
  · rw [show ind (2 ≤ S.deg g h j) = 1 by simp [ind,hj]]
    exact S.ids.uniq (fun _ _ a b => S.link_unique a.1 b.1)
  · rw [S.ids.zero (fun _ h => hj h.2)]
    exact Nat.zero_le _

def bad (f g h : G) (i : I) := ∀ x, S.aligned f g i x → S.aligned f h i x → False

def clean (f g h : G) (i : I) :=
  S.bad f g h i ∧ ¬ S.empty f g i ∧ ¬ S.empty f h i ∧
    ¬ S.heavy f g h i ∧ ¬ S.heavy f h g i

def arrow (f g h : G) (i k : I) :=
  ∃ x, S.aligned f g i x ∧ S.aligned f h k x

private theorem one_neighbor {f g h : G} {i : I} (light : ¬ S.heavy f g h i) :
    S.ids.num (S.arrow f g h i) ≤ 1 := by
  apply S.ids.uniq
  intro a b ha hb
  obtain ⟨x,⟨j,hj,c⟩,hx⟩ := ha
  obtain ⟨y,⟨k,hk,d⟩,hy⟩ := hb
  have he := S.link_unique (S.link_symm hj) (S.link_symm hk)
  subst k
  have hd : S.deg g h j ≤ 1 := Nat.le_of_not_gt (fun ht => light ⟨j,hj,ht⟩)
  have touch {a : I} {z : X} (ht : S.aligned f h a z) : S.region h z := by
    obtain ⟨l,_,t⟩ := ht
    exact ⟨l,t⟩
  have hxy : x = y := S.pts.unique (P := fun z => S.cell g j z ∧ S.region h z)
    hd ⟨c,touch hx⟩ ⟨d,touch hy⟩
  subst y
  exact S.aligned_unique hx hy

/-- If two surviving indices were nonadjacent, remove their two F cells
    and insert all four linked cells. This constructs a forbidden packing. -/
theorem adjacent (no : S.NoPacking) {f g h : G} {i k : I} (ne : i ≠ k)
    (hi : S.clean f g h i) (hk : S.clean f g h k) :
    S.arrow f g h i k ∨ S.arrow f h g i k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha⟩ := Classical.not_not.mp hi.2.1
  obtain ⟨b,hb⟩ := Classical.not_not.mp hi.2.2.1
  obtain ⟨c,hc⟩ := Classical.not_not.mp hk.2.1
  obtain ⟨d,hd⟩ := Classical.not_not.mp hk.2.2.1
  have ab : S.apart (g,a) (h,b) := fun x u v => hi.1 x ⟨a,ha,u⟩ ⟨b,hb,v⟩
  have cd : S.apart (g,c) (h,d) := fun x u v => hk.1 x ⟨c,hc,u⟩ ⟨d,hd,v⟩
  have ad : S.apart (g,a) (h,d) :=
    fun x u v => hn (Or.inl ⟨x,⟨a,ha,u⟩,⟨d,hd,v⟩⟩)
  have bc : S.apart (h,b) (g,c) :=
    fun x u v => hn (Or.inr ⟨x,⟨b,hb,u⟩,⟨c,hc,v⟩⟩)
  have ac : S.apart (g,a) (g,c) :=
    fun _ u v => ne (S.aligned_unique (f := f) (g := g) ⟨a,ha,u⟩ ⟨c,hc,v⟩)
  have bd : S.apart (h,b) (h,d) :=
    fun _ u v => ne (S.aligned_unique (f := f) (g := h) ⟨b,hb,u⟩ ⟨d,hd,v⟩)
  let rest := (S.ids.xs.erase i).erase k
  let L := rest.map (fun j => (f,j))
  have nd : rest.Nodup := (S.ids.nd.erase i).erase k
  have pw : L.Pairwise S.apart :=
    List.pairwise_map.mpr (nd.imp (fun h _ a b => h (S.disj a b)))
  have apartL {u : G} {t s : I} (ht : t = i ∨ t = k) (hlink : S.link f u t s) :
      ∀ y ∈ L, S.apart (u,s) y := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    apply S.avoid hlink
    intro he
    subst j
    rcases ht with e|e
    · subst t
      exact S.ids.nd.not_mem_erase (List.mem_of_mem_erase hj)
    · subst t
      exact (S.ids.nd.erase i).not_mem_erase hj
  have pa := apartL (Or.inl rfl) ha
  have pb := apartL (Or.inl rfl) hb
  have pc := apartL (Or.inr rfl) hc
  have pd := apartL (Or.inr rfl) hd
  apply no ((g,a)::(h,b)::(g,c)::(h,d)::L)
  · simp only [List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨ab,ac,ad,pa⟩,⟨bc,bd,pb⟩,⟨cd,pc⟩,pd,pw⟩
  · have ki := (List.mem_erase_of_ne ne.symm).mpr (S.ids.all k)
    have hi' := S.ids.all i
    have hk' := List.length_erase_of_mem ki
    have hi'' := List.length_erase_of_mem hi'
    have hp := List.length_pos_of_mem ki
    simp only [List.length_cons, L, rest, List.length_map]
    omega

theorem clean_bound (no : S.NoPacking) (f g h : G) :
    S.ids.num (S.clean f g h) ≤ 3 := by
  by_cases h0 : ∃ i, S.clean f g h i
  · obtain ⟨i,hi⟩ := h0
    have h1 := S.one_neighbor hi.2.2.2.1
    have h2 := S.one_neighbor hi.2.2.2.2
    have h3 : S.ids.num (fun k => i = k) ≤ 1 :=
      S.ids.uniq (fun _ _ a b => a.symm.trans b)
    have hm := S.ids.mono (f := fun k => ind (S.clean f g h k))
      (g := fun k => ind (i=k) + ind (S.arrow f g h i k) + ind (S.arrow f h g i k)) (by
        intro k
        by_cases hk : S.clean f g h k
        · by_cases ne : i = k
          · simp [ind, hk, ne]; omega
          rcases S.adjacent no ne hi hk with a|a <;> simp [ind, hk, a] <;> omega
        · simp [ind,hk])
    rw [S.ids.add, S.ids.add] at hm
    simp only [Domain.num] at h1 h2 h3 ⊢
    omega
  · rw [S.ids.zero (fun i hi => h0 ⟨i,hi⟩)]
    decide

/-- Pairwise bad-index bound, including empty cells in both partitions. -/
theorem bad_bound (no : S.NoPacking) (f g h : G) :
    S.ids.num (S.bad f g h) ≤
      5 + 3*S.excess f g + 3*S.excess f h + 2*S.excess g h := by
  have h1 := S.empty_bound no f g
  have h2 := S.empty_bound no f h
  have h3 := S.heavy_bound no f g h
  have h4 := S.heavy_bound no f h g
  rw [S.excess_symm h g] at h4
  have h5 := S.clean_bound no f g h
  have hm := S.ids.mono (f := fun i => ind (S.bad f g h i))
    (g := fun i => ind (S.empty f g i) + ind (S.empty f h i) +
          ind (S.heavy f g h i) + ind (S.heavy f h g i) + ind (S.clean f g h i)) (by
      intro i
      by_cases t : S.bad f g h i
      · by_cases a : S.empty f g i
        · simp [ind,a,t]; omega
        by_cases b : S.empty f h i
        · simp [ind,b,t]; omega
        by_cases c : S.heavy f g h i
        · simp [ind,c,t]; omega
        by_cases d : S.heavy f h g i
        · simp [ind,d,t]; omega
        have he : S.clean f g h i := ⟨t,a,b,c,d⟩
        simp [ind,he,t]
      · simp [ind,t])
  rw [S.ids.add, S.ids.add, S.ids.add, S.ids.add] at hm
  simp only [Domain.num] at h1 h2 h3 h4 h5 ⊢
  omega

/-- Sums over ordered, independent draws. -/
def pairSum (U : Domain G) (f : G → G → Nat) : Nat :=
  U.total fun g => U.total (f g)

private theorem minimum (U : Domain G) (init : G) (f : G → Nat) :
    ∃ g, ∀ h, f g ≤ f h := by
  have aux (L : List G) : ∃ g, ∀ h ∈ L, f g ≤ f h := by
    induction L with
    | nil => exact ⟨init,by simp⟩
    | cons a l ih =>
      obtain ⟨g,hg⟩ := ih
      rcases Nat.le_total (f g) (f a) with h|h
      · exact ⟨g,List.forall_mem_cons.mpr ⟨h,hg⟩⟩
      · exact ⟨a,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun t ht => Nat.le_trans h (hg t ht)⟩⟩
  obtain ⟨g,hg⟩ := aux U.xs
  exact ⟨g,fun h => hg h (U.all h)⟩

private theorem scale (T : Domain A) (k : Nat) (f : A → Nat) :
    T.total (fun i => k * f i) = k * T.total f := by
  unfold Domain.total
  induction T.xs with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem pair_mono (U : Domain G) {a b : G → G → Nat}
    (h : ∀ g t, a g t ≤ b g t) : pairSum U a ≤ pairSum U b :=
  U.mono (fun g => U.mono (h g))

theorem pair_add (U : Domain G) (a b : G → G → Nat) :
    pairSum U (fun g t => a g t + b g t) = pairSum U a + pairSum U b := by
  simp only [pairSum, Domain.add]

theorem pair_const (U : Domain G) (k : Nat) :
    pairSum U (fun _ _ => k) = U.xs.length^2 * k := by
  simp only [pairSum, Domain.constant, Nat.pow_two, Nat.mul_assoc]

theorem pair_scale (U : Domain G) (k : Nat) (a : G → G → Nat) :
    pairSum U (fun g t => k * a g t) = k * pairSum U a := by
  simp only [pairSum, scale]

theorem pair_swap (U : Domain G) (a : G → G → Nat) :
    pairSum U (fun g h => a h g) = pairSum U a := (U.swap U a).symm

/-- N² times Lambda. The +1 inside each excess is already included. -/
def lambdaNum (U : Domain G) : Nat := U.xs.length^2 + pairSum U S.excess

/-- Choose the anchor with smallest total excess. This proves (aligned)
    after clearing the common denominator N², with the sharper 5+8 Delta. -/
theorem aligned_average (no : S.NoPacking) (U : Domain G) (init : G) :
    ∃ f, pairSum U (fun g h => S.ids.num (S.bad f g h)) ≤
      U.xs.length^2 * 5 + 8 * pairSum U S.excess := by
  obtain ⟨f,hf⟩ := minimum U init (fun g => U.total (S.excess g))
  have hl : pairSum U (fun _ => S.excess f) ≤ pairSum U S.excess := U.mono hf
  have hr : pairSum U (fun t _ => S.excess f t) ≤ pairSum U S.excess := by
    rw [pair_swap U (fun _ t => S.excess f t)]
    exact hl
  have h := pair_mono U
    (a := fun g t => S.ids.num (S.bad f g t))
    (b := fun g t => 5+3*S.excess f g+3*S.excess f t+2*S.excess g t)
    (S.bad_bound no f)
  rw [pair_add, pair_add, pair_add, pair_scale, pair_scale, pair_scale, pair_const] at h
  exact ⟨f,by omega⟩

def hits (f g h : G) (i : I) :=
  S.pts.num (fun x => S.aligned f g i x ∧ S.aligned f h i x)
def diagonal (f g h : G) := S.ids.total (S.hits f g h)
def defect (f g h : G) :=
  S.ids.total (fun i => (S.hits f g h i - 1) + (1 - S.hits f g h i))

theorem diagonal_le (f g h : G) : S.diagonal f g h ≤ S.overlap g h := by
  unfold diagonal hits overlap Domain.num
  rw [S.ids.swap S.pts (fun i x => ind (S.aligned f g i x ∧ S.aligned f h i x))]
  apply S.pts.mono
  intro x
  change S.ids.num (fun i => S.aligned f g i x ∧ S.aligned f h i x) ≤
    ind (S.region g x ∧ S.region h x)
  by_cases ht : S.region g x ∧ S.region h x
  · rw [show ind (S.region g x ∧ S.region h x) = 1 by simp [ind,ht]]
    exact S.ids.uniq (fun _ _ a b => S.aligned_unique a.1 b.1)
  · rw [S.ids.zero (by
      rintro i ⟨⟨j,_,a⟩,⟨k,_,b⟩⟩
      exact ht ⟨⟨j,a⟩,k,b⟩)]
    exact Nat.zero_le _

theorem hit_zero (f g h : G) (i : I) :
    S.hits f g h i = 0 ↔ S.bad f g h i := by
  constructor
  · intro h0 x a b
    have hp : 1 ≤ S.hits f g h i := S.pts.witness (x := x) ⟨a,b⟩
    omega
  · exact fun hb => S.pts.zero (fun x a => hb x a.1 a.2)

/-- Pointwise bounds for the sum of |intersection size - 1| and the
    difference between the two overlap counts. -/
theorem deficit_each (no : S.NoPacking) (f g h : G) :
    S.defect f g h ≤ S.excess g h + 2*S.ids.num (S.bad f g h) ∧
    S.overlap g h ≤ S.diagonal f g h + S.excess g h + S.ids.num (S.bad f g h) := by
  let a := S.hits f g h
  let b := fun i => ind (S.bad f g h i)
  have identity (i : I) : a i - 1 + (1 - a i) + 1 = a i + 2*b i := by
    unfold a b ind
    rw [← S.hit_zero]
    split <;> omega
  have h1 : S.defect f g h + S.ids.xs.length =
      S.diagonal f g h + 2*S.ids.num (S.bad f g h) := by
    have hh := congrArg S.ids.total (funext identity)
    rw [S.ids.add, S.ids.constant, Nat.mul_one, S.ids.add a, scale] at hh
    exact hh
  have h2 : S.ids.xs.length ≤ S.diagonal f g h + S.ids.num (S.bad f g h) := by
    have hh := S.ids.mono (f := fun _ => 1) (g := fun i => a i+b i) (by
      intro i
      simp only [a,b,ind,← S.hit_zero]
      split <;> omega)
    rw [S.ids.constant, Nat.mul_one, S.ids.add] at hh
    exact hh
  have h3 := S.diagonal_le f g h
  have h4 := (S.incidence_bounds no g h).1
  unfold excess
  omega

theorem pair_total (U : Domain G) (T : Domain A) (f : G → G → A → Nat) :
    pairSum U (fun g h => T.total (f g h)) =
      T.total (fun i => pairSum U (fun g h => f g h i)) := by
  unfold pairSum
  have aux (g : G) : U.total (fun h => T.total (f g h)) =
      T.total (fun i => U.total (fun h => f g h i)) := U.swap T (f g)
  simp only [aux]
  exact U.swap T _

theorem pair_indicator (U : Domain G) (P : G → Prop) :
    pairSum U (fun g h => ind (P g ∧ P h)) = (U.num P)^2 := by
  have hm (g h : G) : ind (P g ∧ P h) = ind (P g)*ind (P h) := by
    by_cases a : P g <;> simp [ind,a]
  unfold pairSum Domain.num
  simp only [hm, scale]
  have he (g : G) : ind (P g) * U.total (fun i => ind (P i)) =
      U.total (fun i => ind (P i)) * ind (P g) := Nat.mul_comm _ _
  rw [show (fun g => ind (P g) * U.total (fun i => ind (P i))) =
    (fun g => U.total (fun i => ind (P i)) * ind (P g)) from funext he, scale, Nat.pow_two]

def totalSquares (U : Domain G) :=
  S.pts.total (fun x => (U.num (fun g => S.region g x))^2)
def alignedSquares (U : Domain G) (f : G) :=
  S.ids.total (fun i => S.pts.total (fun x => (U.num (fun g => S.aligned f g i x))^2))

theorem overlap_squares (U : Domain G) : pairSum U S.overlap = S.totalSquares U := by
  unfold totalSquares
  change pairSum U (fun g h => S.pts.total (fun x => ind (S.region g x ∧ S.region h x))) = _
  rw [pair_total]
  exact congrArg S.pts.total (funext (fun x => pair_indicator U (fun g => S.region g x)))

theorem diagonal_squares (U : Domain G) (f : G) :
    pairSum U (S.diagonal f) = S.alignedSquares U f := by
  unfold alignedSquares
  change pairSum U (fun g h => S.ids.total (fun i => S.pts.total
    (fun x => ind (S.aligned f g i x ∧ S.aligned f h i x)))) = _
  rw [pair_total]
  apply congrArg S.ids.total
  funext i
  rw [pair_total]
  exact congrArg S.pts.total (funext (fun x => pair_indicator U (fun g => S.aligned f g i x)))

/-- The intersection-count excess agrees with the frequency definition
    Lambda = T-p+2. The no-packing condition prevents truncated subtraction. -/
theorem lambda_eq (no : S.NoPacking) (U : Domain G) :
    S.lambdaNum U + U.xs.length^2 * S.ids.xs.length =
    S.totalSquares U + 2*U.xs.length^2 := by
  have he (g h : G) : S.excess g h + S.ids.xs.length = S.overlap g h + 1 :=
    Nat.sub_add_cancel (S.incidence_bounds no g h).1
  have ht := congrArg (pairSum U) (funext (fun g => funext (he g)))
  rw [pair_add, pair_const, pair_add, pair_const, S.overlap_squares] at ht
  unfold lambdaNum
  omega


/-- Equation (aligned) and the two estimates in (deficits).
    All quantities are multiplied by N². In particular totalSquares is
    N² T, alignedSquares is N² times the sum of squared norms, and
    the pair sum of defect is N² times the sum of the delta_i. -/
theorem deficits (no : S.NoPacking) (U : Domain G) (init : G) :
    ∃ f, pairSum U (fun g h => S.ids.num (S.bad f g h)) ≤ 8*S.lambdaNum U ∧
      pairSum U (S.defect f) ≤ 17*S.lambdaNum U ∧
      U.xs.length^2 * S.ids.xs.length ≤ S.alignedSquares U f + 8*S.lambdaNum U ∧
      S.alignedSquares U f ≤ S.totalSquares U ∧
      S.totalSquares U ≤ S.alignedSquares U f + 9*S.lambdaNum U := by
  obtain ⟨f, hf⟩ := S.aligned_average no U init
  have h1 := pair_mono U (a := S.defect f)
    (b := fun g h => S.excess g h + 2*S.ids.num (S.bad f g h))
    (fun g h => (S.deficit_each no f g h).1)
  rw [pair_add, pair_scale] at h1
  have h2 := pair_mono U (a := S.overlap)
    (b := fun g h => S.diagonal f g h + S.excess g h + S.ids.num (S.bad f g h))
    (fun g h => (S.deficit_each no f g h).2)
  rw [pair_add, pair_add] at h2
  have h3 := pair_mono U (a := S.diagonal f) (b := S.overlap) (S.diagonal_le f)
  rw [S.diagonal_squares U f, S.overlap_squares U] at h2 h3
  have he := S.lambda_eq no U
  unfold lambdaNum at he ⊢
  refine ⟨f, ?_⟩
  omega

end System
end
end Diagonal.Alignment
