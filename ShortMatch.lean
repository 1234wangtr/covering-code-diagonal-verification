import Unions
import Shortening

/-! Two maximal recordings for the shortened diagonal. All block-size lists
below store excess over two. Counting lemmas are supplied as uniform theorems,
so the construction itself does not depend on a particular subset encoding. -/

namespace Diagonal.ShortMatch
open BlockSystem BlockSystem.Reduction Shortening Classical
noncomputable section

def SurvivorCount : Prop :=
  ∀ {X C B I : Type} {E : BlockSystem X C B} {p : Nat}
    (F : E.Layout p I), E.NoRainbow (p+2) →
    ∀ (rows : List X), (∀ x, x ∈ rows) →
    ∀ (cols : List I), cols.Nodup → ∀ (w : Nat),
    (∀ i ∈ cols, ∃ L : List X, L.Nodup ∧ w ≤ L.length ∧ ∀ x ∈ L, F.rest i x) →
    cols.length * 2^((p+1)+w) ≤ 2^rows.length

private theorem mem_all {k : Nat} (i : Fin k) : i ∈ List.finRange k := by
  have h : i.val < (List.finRange k).length := by simp
  have eq : (List.finRange k)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  exact eq ▸ List.getElem_mem h

private theorem nd_all (k : Nat) : (List.finRange k).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h e
  rw [List.getElem_finRange, List.getElem_finRange] at e
  exact (Nat.ne_of_lt h) (congrArg Fin.val e)

private theorem min_nat {P : Nat → Prop} {k : Nat} (h : P k) :
    ∃ t, P t ∧ ∀ u, P u → t ≤ u := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ex : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, h'⟩ := ex
      exact ih j hj h'
    · refine ⟨k, h, ?_⟩
      intro j hp
      exact Nat.le_of_not_gt (fun hj => ex ⟨j, hj, hp⟩)

private theorem nd_attach {A : Type} {l : List A} (nd : l.Nodup) : l.attach.Nodup := by
  have mapped : (l.attach.map Subtype.val).Nodup := by
    change l.attach.unattach.Nodup
    simpa using nd
  exact (List.pairwise_map.mp mapped).imp (fun h eq => h (congrArg Subtype.val eq))

private theorem list_size {B : Type} {l t : List B} (nd : l.Nodup)
    (sub : ∀ b ∈ l, b ∈ t) : l.length ≤ t.length := by
  classical
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have le := ih (t := t.erase a) hn (by
      intro b hb
      have neq : b ≠ a := by intro eq; subst b; contradiction
      exact (List.mem_erase_of_ne neq).mpr (sub b (by simp [hb])))
    rw [List.length_erase_of_mem mem] at le
    have pos : 0 < t.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega


structure Data (X C B : Type) (d D p : Nat) where
  E : BlockSystem X C B
  rows : List X
  all : ∀ x, x ∈ rows
  nd : rows.Nodup
  total : rows.length = d+(p+3)
  names : List B
  allB : ∀ b, b ∈ names
  nb : names.Nodup
  size : names.length = p+3
  hd : d = D+(p+3)
  no : E.NoRainbow (p+2)
  covers : ∀ i x, ∃ b, E.mem i b x
  two : ∀ i b, ∃ x y, x ≠ y ∧ E.mem i b x ∧ E.mem i b y

namespace Data
variable {X C B : Type} {d D p : Nat} (G : Data X C B d D p)

def width (i : C) (b : B) := (part G.E G.rows i b).length
def cost (i : C) (b : B) := G.width i b - 2

theorem width_eq (i : C) (b : B) : G.width i b = 2 + G.cost i b := by
  have h : 2 ≤ G.width i b := part_two G.E G.all (G.two i b)
  unfold cost
  omega

def free (book : C → Option B) (i : C) :=
  G.names.filter (fun b => !decide (G.E.represented book i b))
def reps (book : C → Option B) (i : C) :=
  G.names.filter (fun b => decide (G.E.represented book i b))
def u (book : C → Option B) (i : C) := (G.free book i).map (G.cost i)
def v (book : C → Option B) (i : C) := (G.reps book i).map (G.cost i)

theorem mem_free {book : C → Option B} {i : C} {b : B} :
    b ∈ G.free book i ↔ ¬ G.E.represented book i b := by
  simp [free,G.allB]

theorem mem_reps {book : C → Option B} {i : C} {b : B} :
    b ∈ G.reps book i ↔ G.E.represented book i b := by
  simp [reps,G.allB]

private theorem split_sum (i : C) (f : B → Bool) (l : List B) :
    let a := (l.filter (fun b => !f b)).map (G.cost i)
    let b := (l.filter f).map (G.cost i)
    a.length + b.length = l.length ∧
      a.sum + b.sum + 2*l.length = (l.flatMap (part G.E G.rows i)).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h := G.width_eq i b
    unfold width at h
    dsimp only at ih ⊢
    simp at ih
    cases eq : f b <;> simp [eq] <;> omega

theorem split (book : C → Option B) (i : C) :
    (G.u book i).length + (G.v book i).length = p+3 ∧
      (G.u book i).sum + (G.v book i).sum = D := by
  have bound := parts_bound G.E G.nd i G.names G.nb
  have rev : G.rows.length ≤ (G.names.flatMap (part G.E G.rows i)).length := by
    apply list_size G.nd
    intro x hx
    obtain ⟨b,hb⟩ := G.covers i x
    exact List.mem_flatMap.mpr ⟨b,G.allB b,List.mem_filter.mpr ⟨hx,decide_eq_true hb⟩⟩
  have h : (G.u book i).length + (G.v book i).length = G.names.length ∧
      (G.u book i).sum + (G.v book i).sum + 2*G.names.length =
        (G.names.flatMap (part G.E G.rows i)).length :=
    G.split_sum i (fun b => decide (G.E.represented book i b)) G.names
  have := G.hd
  have := G.size
  have := G.total
  omega

theorem few {book : C → Option B} {i : C} (fresh : book i = none) :
    (G.v book i).length ≤ (p+3)-3 := by
  have h := G.E.represented_le G.no fresh G.names G.nb (by rw [G.size]; omega)
    (G.reps book i) (G.nb.sublist List.filter_sublist) (fun _ hb => G.mem_reps.mp hb)
  rw [v,List.length_map]
  omega

def first (i : C) (b : B) := G.width i b ≤ firstCut d D
def second (a : C → Option B) (i : C) (b : B) : Prop :=
  a i = none ∧ (G.u a i).length = 4 ∧ ¬ G.E.represented a i b ∧
    G.width i b ≤ secondCut D

def join (a z : C → Option B) (i : C) := (a i).or (z i)

private theorem extend {a z : C → Option B} {i : C} {b : B}
    (h : G.E.represented a i b) : G.E.represented (join a z) i b := by
  obtain ⟨e,he,sub⟩ := h
  exact ⟨e,by simp [join,he],sub⟩

private theorem big {a z : C → Option B} {i : C}
    (ha : G.E.MaximalRecording G.first a) (fresh : a i = none)
    (inc : ∀ b, G.E.represented a i b → G.E.represented z i b) :
    ∀ t ∈ G.u z i, firstCut d D < 2+t := by
  intro t ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  rw [← G.width_eq]
  exact Nat.lt_of_not_ge (fun h =>
    G.mem_free.mp hb (inc b (G.E.represented_of_small ha fresh h)))

private theorem closed {a z : C → Option B} {i : C}
    (ha : G.E.MaximalRecording G.first a)
    (hz : G.E.MaximalRecording (G.second a) z)
    (fa : a i = none) (fz : z i = none) :
    (G.u (join a z) i).length = 4 →
    ∀ t ∈ G.u (join a z) i, secondCut D < 2+t := by
  intro four t ht
  have sub : (G.free (join a z) i).length ≤ (G.free a i).length :=
    list_size (G.nb.sublist List.filter_sublist) (fun _ h =>
      G.mem_free.mpr (fun yes => G.mem_free.mp h (G.extend yes)))
  obtain ⟨hl,htot⟩ := G.split a i
  have few := (first_survival G.hd (by omega) hl htot (G.few fa)
    (G.big ha fa (fun _ h => h))).2.1
  have eq : (G.u a i).length = 4 := by
    simp only [u,List.length_map] at four few ⊢
    omega
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  rw [← G.width_eq]
  apply Nat.lt_of_not_ge
  intro small
  have notin := G.mem_free.mp hb
  have ok : G.second a i b := ⟨fa,eq,fun h => notin (G.extend h),small⟩
  obtain ⟨e,he,inside⟩ := G.E.represented_of_small hz fz ok
  have f := (hz.1.1 _ _ he).1
  exact notin ⟨e,by simp [join,f,he],inside⟩

theorem sizes {a z : C → Option B} {i : C}
    (ha : G.E.MaximalRecording G.first a)
    (hz : G.E.MaximalRecording (G.second a) z)
    (fa : a i = none) (fz : z i = none) :
    (G.free (join a z) i).length = 3 ∧ (G.reps (join a z) i).length = p := by
  obtain ⟨hl,htot⟩ := G.split (join a z) i
  have f : join a z i = none := by simp [join,fa,fz]
  have large := G.big (z := join a z) ha fa (fun _ h => G.extend h)
  obtain ⟨h3,hp,_⟩ := after_two_rounds G.hd (by omega) hl htot (G.few f) large
    (G.closed ha hz fa fz)
  simp only [u,v,List.length_map] at h3 hp
  omega

/-- Order the three unrepresented blocks. The first two form the two choices
in the unions lemma and the third supplies all the extra rows. -/
theorem layout {book : C → Option B} (cols : List C)
    (fresh : ∀ i ∈ cols, book i = none)
    (sizes : ∀ i ∈ cols, (G.free book i).length = 3 ∧ (G.reps book i).length = p) :
    ∃ F : G.E.Layout p {i // i ∈ cols}, ∃ w : {i // i ∈ cols} → Nat,
      ∀ i, w i ∈ G.u book i.val ∧
        ∃ L : List X, L.Nodup ∧ 2 + w i = L.length ∧ ∀ x ∈ L, F.rest i x := by
  let I := {i // i ∈ cols}
  let bg := fun i : I => G.free book i.val
  have triples : ∀ i : I, ∃ t : B × B × B, bg i = [t.1,t.2.1,t.2.2] := by
    intro i
    have h : (bg i).length = 3 := (sizes _ i.property).1
    cases hl : bg i with
    | nil => simp [hl] at h
    | cons a l =>
      cases l with
      | nil => simp [hl] at h
      | cons b l =>
        cases l with
        | nil => simp [hl] at h
        | cons c l =>
          have eq : l = [] := by simpa [hl] using h
          exact ⟨(a,b,c), by rw [eq]⟩
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice triples
  let pick := fun i f => if f = true then (t i).2.1 else (t i).1
  have named (i : I) (f : Bool) : pick i f ∈ bg i := by
    rw [ht]
    cases f <;> simp [pick]
  have dis (i : I) :
      ((t i).1 ≠ (t i).2.1 ∧ (t i).1 ≠ (t i).2.2) ∧ (t i).2.1 ≠ (t i).2.2 := by
    have nd : (bg i).Nodup := G.nb.sublist List.filter_sublist
    rw [ht] at nd
    simpa using nd
  let F : G.E.Layout p I := {
    book := book
    col := Subtype.val
    inj := fun _ _ e => Subtype.ext e
    fresh := fun i => fresh _ i.property
    pick := pick
    pickInj := by
      intro i a b e
      have ne := (dis i).1.1
      cases a <;> cases b <;> simp [pick,ne,Ne.symm ne] at e ⊢
    reps := fun i => G.reps book i.val
    size := fun i => (sizes _ i.property).2
    nd := fun _ => G.nb.sublist List.filter_sublist
    other := fun i f h => G.mem_free.mp (named i f) (G.mem_reps.mp h)
    ready := fun _ _ h => G.mem_reps.mp h }
  refine ⟨F,fun i => G.cost i.val (t i).2.2,?_⟩
  intro i
  have last : (t i).2.2 ∈ bg i := by rw [ht]; simp
  refine ⟨List.mem_map.mpr ⟨_,last,rfl⟩,part G.E G.rows i.val (t i).2.2,
    G.nd.sublist List.filter_sublist,(G.width_eq _ _).symm,?_⟩
  intro x hx
  have mem : G.E.mem i.val (t i).2.2 x := of_decide_eq_true (List.mem_filter.mp hx).2
  constructor
  · intro f h
    have eq : pick i f = (t i).2.2 := G.E.unique h mem
    cases f
    · exact (dis i).1.2 eq
    · exact (dis i).2 eq
  · intro b hb h
    have eq : b = (t i).2.2 := G.E.unique h mem
    subst b
    exact G.mem_free.mp last (G.mem_reps.mp hb)

/-- Choose a column attaining the minimum size of the last block. -/
theorem finish (cap : SurvivorCount) {a z : C → Option B}
    (ha : G.E.MaximalRecording G.first a)
    (hz : G.E.MaximalRecording (G.second a) z)
    (cols : List C) (nd : cols.Nodup)
    (fresh : ∀ i ∈ cols, a i = none ∧ z i = none) (ne : cols.length ≠ 0) :
    ∃ (u v : List Nat) (w : Nat),
      u.length + v.length = p+3 ∧ u.sum + v.sum = D ∧ v.length ≤ (p+3)-3 ∧
      (∀ t ∈ u, firstCut d D < 2+t) ∧
      (u.length = 4 → ∀ t ∈ u, secondCut D < 2+t) ∧
      w ∈ u ∧ cols.length * 2^((v.length+1)+(2+w)) ≤ 2^(d+(p+3)) := by
  let book := join a z
  have f (i) (hi : i ∈ cols) : book i = none := by
    simp [book,join,(fresh i hi).1,(fresh i hi).2]
  have h (i) (hi : i ∈ cols) := G.sizes ha hz (fresh i hi).1 (fresh i hi).2
  obtain ⟨F,w,hs⟩ := G.layout cols f h
  obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero ne)
  let I := {i // i ∈ cols}
  obtain ⟨t,⟨j,hj⟩,least⟩ := min_nat (P := fun t => ∃ j : I, w j = t)
    (k := w ⟨i,hi⟩) ⟨_,rfl⟩
  subst t
  have cnt := cap F G.no G.rows G.all cols.attach (nd_attach nd) (2 + w j) (by
    intro k _
    obtain ⟨L,hnd,eq,rest⟩ := (hs k).2
    exact ⟨L,hnd,by rw [← eq]; exact Nat.add_le_add_left (least _ ⟨k,rfl⟩) 2,rest⟩)
  obtain ⟨fa,fz⟩ := fresh j.val j.property
  obtain ⟨hl,ht⟩ := G.split book j.val
  refine ⟨G.u book j.val,G.v book j.val,w j,hl,ht,G.few (f _ j.property),
    G.big ha fa (fun _ h => G.extend h),G.closed ha hz fa fz,(hs j).1,?_⟩
  have len : (G.v book j.val).length = p := by
    rw [v,List.length_map]
    exact (h _ j.property).2
  rw [len]
  rw [List.length_attach,G.total] at cnt
  exact cnt



private theorem nd_append {A : Type} {l r : List A} (a : l.Nodup) (b : r.Nodup)
    (dis : ∀ i ∈ l, i ∈ r → False) : (l ++ r).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨a,b,?_⟩
  intro i hi j hj eq
  subst j
  exact dis i hi hj

private theorem parts_nd (D : BlockSystem X C B) {rows : List X} (nd : rows.Nodup) (i : C)
    (l : List B) (nb : l.Nodup) : (l.flatMap (part D rows i)).Nodup := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨out, tail⟩ := List.nodup_cons.mp nb
    rw [List.flatMap_cons]
    apply nd_append (nd.sublist List.filter_sublist) (ih tail)
    intro x hx hy
    obtain ⟨c,hc,hy'⟩ := List.mem_flatMap.mp hy
    have mb : D.mem i b x := of_decide_eq_true (List.mem_filter.mp hx).2
    have mc : D.mem i c x := of_decide_eq_true (List.mem_filter.mp hy').2
    exact out ((D.unique mb mc) ▸ hc)


/-- Extract ordered pairs from the actual two-row parts, preserving
disjointness and the identity of their original blocks. -/
private theorem pair_list (i : C) (l : List B)
    (two : ∀ b ∈ l, G.cost i b = 0) :
    ∃ P : List (X × X), P.length = l.length ∧
      (P.flatMap (fun e => [e.1,e.2])) = l.flatMap (part G.E G.rows i) ∧
      ∀ e ∈ P, ∃ b ∈ l, part G.E G.rows i b = [e.1,e.2] := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons b l ih =>
    obtain ⟨P,hp,flat,sub⟩ := ih (fun c hc => two c (by simp [hc]))
    have len : (part G.E G.rows i b).length = 2 := by
      change G.width i b = 2
      rw [G.width_eq,two b (by simp)]
    have pair : ∃ x y, part G.E G.rows i b = [x,y] := by
      cases h : part G.E G.rows i b with
      | nil => simp [h] at len
      | cons x t =>
        cases t with
        | nil => simp [h] at len
        | cons y t =>
          have eq : t = [] := by simpa [h] using len
          exact ⟨x,y,by rw [eq]⟩
    obtain ⟨x,y,hxy⟩ := pair
    refine ⟨(x,y) :: P,by simp [hp],by rw [List.flatMap_cons,flat,List.flatMap_cons,hxy],?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact ⟨b,by simp,hxy⟩
    · obtain ⟨c,hc,eq⟩ := sub _ mem
      exact ⟨c,by simp [hc],eq⟩

/-- Every represented pair in a first-round survivor is itself a first-round
recording. Thus it is forbidden as a subset of every second-round candidate. -/
theorem forbidden {a : C → Option B} {i : C}
    (ha : G.E.MaximalRecording G.first a) (fa : a i = none) :
    ∃ P : List (X × X), P.length = (G.v a i).count 0 ∧
      (P.flatMap (fun e => [e.1,e.2])).Nodup ∧
      ∀ j c, G.second a j c → ∀ e ∈ P, G.E.mem j c e.1 → G.E.mem j c e.2 → False := by
  let l := (G.reps a i).filter (fun b => G.cost i b == 0)
  have nd : l.Nodup :=
    (G.nb.sublist (List.filter_sublist (p := fun b => decide (G.E.represented a i b)))).sublist
      List.filter_sublist
  have two (b) (hb : b ∈ l) : G.cost i b = 0 := eq_of_beq (List.mem_filter.mp hb).2
  have len : (G.v a i).count 0 = l.length := by
    rw [v,List.count_eq_length_filter,List.filter_map,List.length_map]
    rfl
  obtain ⟨P,hp,flat,sub⟩ := G.pair_list i l two
  refine ⟨P,hp.trans len.symm,by rw [flat]; exact parts_nd G.E G.nd i l nd,?_⟩
  intro j c ok e he h₁ h₂
  obtain ⟨b,hb,eq⟩ := sub e he
  have small : G.first i b := by
    rw [first,G.width_eq,two b hb]
    unfold firstCut
    omega
  obtain ⟨k,g,hk,same⟩ := G.E.recorded_of_small ha fa small
  apply ok.2.2.1
  refine ⟨(k,g),hk,?_⟩
  intro x hx
  have mem : x ∈ part G.E G.rows i b :=
    List.mem_filter.mpr ⟨G.all x,decide_eq_true ((same x).mp hx)⟩
  rw [eq] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact h₁
  · exact h₂

end Data

def PairBound (count : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {X C : Type} (rows : List X) (P : List (X × X)) (cols : List C)
    (hit : C → X → Prop) (cut : Nat),
    rows.Nodup → (∀ x, x ∈ rows) → (P.flatMap (fun e => [e.1,e.2])).Nodup →
    cols.Nodup →
    (∀ i ∈ cols, (rows.filter (fun x => decide (hit i x))).length ≤ cut) →
    (∀ i ∈ cols, ∀ e ∈ P, hit i e.1 → hit i e.2 → False) →
    (∀ i ∈ cols, ∀ j ∈ cols, (∀ x, hit i x ↔ hit j x) → i = j) →
    cols.length ≤ count (rows.length-2*P.length) P.length cut

namespace Data
variable {X C B : Type} {d D p : Nat} (G : Data X C B d D p)
  {count : Nat → Nat → Nat → Nat}

theorem used_count (pair : PairBound count) (cols : List C) (nd : cols.Nodup)
    (P : List (X × X)) (dis : (P.flatMap (fun e => [e.1,e.2])).Nodup)
    (cut : Nat) {small : C → B → Prop} {book : C → Option B}
    (recB : G.E.Recording small book)
    (len : ∀ i b, small i b → G.width i b ≤ cut)
    (avoid : ∀ i b, small i b → ∀ e ∈ P, G.E.mem i b e.1 → G.E.mem i b e.2 → False) :
    (used cols book).length ≤ count (d+(p+3)-2*P.length) P.length cut := by
  obtain ⟨b,_⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < G.names.length by rw [G.size]; omega)
  let name := fun i => (book i).getD b
  have gets (i) (hi : i ∈ used cols book) : book i = some (name i) := by
    obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hi).2
    simp [name,h]
  rw [← G.total]
  apply pair G.rows P (used cols book) (fun i => G.E.mem i (name i)) cut
    G.nd G.all dis (nd.sublist List.filter_sublist)
  · exact fun i hi => len i _ (recB.1 i _ (gets i hi))
  · exact fun i hi => avoid i _ (recB.1 i _ (gets i hi))
  · exact fun i hi j hj => recB.2 i _ j _ (gets i hi) (gets j hj)

theorem second_count (pair : PairBound count) (cols : List C) (nd : cols.Nodup)
    {a z : C → Option B} (ha : G.E.MaximalRecording G.first a)
    (hz : G.E.MaximalRecording (G.second a) z) (ne : (used cols z).length ≠ 0) :
    ∃ u v : List Nat,
      u.length + v.length = p+3 ∧ u.sum + v.sum = D ∧ u.length = 4 ∧
      (∀ t ∈ u, firstCut d D < 2+t) ∧
      (used cols z).length ≤ count (d+(p+3)-2*v.count 0) (v.count 0) (secondCut D) := by
  obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hi).2
  obtain ⟨fa,four,_,_⟩ := hz.1.1 i b hb
  obtain ⟨P,hp,dis,avoid⟩ := G.forbidden ha fa
  obtain ⟨hl,ht⟩ := G.split a i
  refine ⟨G.u a i,G.v a i,hl,ht,four,G.big ha fa (fun _ h => h),?_⟩
  rw [← hp]
  exact G.used_count pair cols nd P dis _ hz.1 (fun _ _ h => h.2.2.2) avoid

private theorem not_used {cols : List C} {a : C → Option B} {i : C}
    (mem : i ∈ left cols a) : a i = none := by
  have h := (List.mem_filter.mp mem).2
  cases eq : a i <;> simp [eq] at h ⊢

include G in
theorem rounds (pair : PairBound count) (cap : SurvivorCount)
    (cols : List C) (nd : cols.Nodup) (all : ∀ i, i ∈ cols)
    {q : Nat} (hsize : q ≤ 1 + (p+2)*D + cols.length) : RoundData count q d := by
  obtain ⟨a,ha⟩ := exists_recording G.E G.first cols all
  obtain ⟨z,hz⟩ := exists_recording G.E (G.second a) cols all
  let l := left cols a
  let t := left l z
  have ndl : l.Nodup := nd.sublist List.filter_sublist
  have ndt : t.Nodup := ndl.sublist List.filter_sublist
  have fresh (i) (hi : i ∈ t) : a i = none ∧ z i = none :=
    ⟨not_used (List.mem_filter.mp hi).1,not_used hi⟩
  refine ⟨p+2,p+3,D,(p+2)*D,(used cols a).length,(used l z).length,t.length,
    by omega,rfl,G.hd,?_,Nat.le_refl _,?_,G.second_count pair l ndl ha hz,
    G.finish cap ha hz t ndt fresh⟩
  · have h₁ : (used cols a).length + l.length = cols.length := split_book _ _
    have h₂ : (used l z).length + t.length = l.length := split_book _ _
    omega
  · have h := G.used_count pair cols nd [] (by simp) (firstCut d D) ha.1
      (fun _ _ h => h) (by simp)
    simpa using h

end Data

/-- Starting with any two-hit matrix of length n = q-1, obtain all the
finite structural inputs of the shortened diagonal estimate. -/
theorem from_matrix {count : Nat → Nat → Nat → Nat}
    (pair : PairBound count) (cap : SurvivorCount)
    {q n m d : Nat} (hn : 2 ≤ n) (qn : q = n+1) (mq : m = q+d)
    (A : Fin m → Fin n → Fin q)
    (cover : ∀ y : Fin n → Fin q, ∃ i : Fin m, ∃ j k : Fin n,
      j ≠ k ∧ A i j = y j ∧ A i k = y k) :
    RoundData count q d := by
  obtain ⟨M,full,_,_,two,le,labels,rowsLen,hsize,_,no,wholeRows,atLeastTwo⟩ :=
    BlockSystem.Reduction.from_matrix hn qn mq A cover
  let p := M.unmatched.length - 2
  let D := d - (p+3)
  have rc : M.unmatched.length = p+2 := by unfold p; omega
  rw [rc] at no hsize
  let G : Data (LocalRow M) (GoodCol M) (Label M) d D p := {
    E := blocks M full
    rows := (U M).attach
    all := (all_rows M).2.1
    nd := (all_rows M).1
    total := by rw [List.length_attach]; omega
    names := List.finRange (q - (S M).length)
    allB := mem_all
    nb := nd_all _
    size := by rw [List.length_finRange]; omega
    hd := by unfold D; omega
    no := no
    covers := wholeRows
    two := atLeastTwo }
  apply G.rounds pair cap (H M).attach (all_cols M).1 (all_cols M).2.1
  rw [List.length_attach]
  change n ≤ (H M).length + (p+2)*D at hsize
  omega

/-- End-to-end finite shortened bound, with only uniform counting theorems
as parameters. -/
theorem shortened {count : Nat → Nat → Nat → Nat}
    (pair : PairBound count) (cap : SurvivorCount) (bound : CoefficientBound count)
    {q n m d : Nat} (hn : 2 ≤ n) (qn : q = n+1) (mq : m = q+d)
    (A : Fin m → Fin n → Fin q)
    (cover : ∀ y : Fin n → Fin q, ∃ i : Fin m, ∃ j k : Fin n,
      j ≠ k ∧ A i j = y j ∧ A i k = y k) :
    q^4 * (d+1)^2 * 3^(3*d) ≤ 10^44 * 2^(8*d) :=
  final_bound bound (from_matrix pair cap hn qn mq A cover)

end
end Diagonal.ShortMatch
