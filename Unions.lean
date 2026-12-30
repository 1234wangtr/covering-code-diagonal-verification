import Std

/-!
# Block unions in the diagonal covering argument

Rows have type X, columns in the exposed family have type C, and blocks of
each such column have names in B. A list of entries uses pairs (column, name).
There is no finiteness or decidable equality assumption on the row universe.
-/
namespace Diagonal

universe u v w z

/-- Nonempty, disjoint blocks in each column. We do not need their union to
be the whole row universe, which may also include the singleton rows S. -/
structure BlockSystem (X : Type u) (C : Type v) (B : Type w) where
  mem : C → B → X → Prop
  inhabited : ∀ i b, ∃ x, mem i b x
  unique : ∀ {i b c x}, mem i b x → mem i c x → b = c

namespace BlockSystem
variable {X : Type u} {C : Type v} {B : Type w} (D : BlockSystem X C B)

def inside (e : C × B) (V : X → Prop) : Prop :=
  ∀ x, D.mem e.1 e.2 x → V x

def apart (e f : C × B) : Prop :=
  ∀ x, D.mem e.1 e.2 x → D.mem f.1 f.2 x → False

def rainbow (e f : C × B) : Prop := e.1 ≠ f.1 ∧ D.apart e f

/-- Exactly r blocks are forbidden. The longer-list version is a consequence. -/
def NoRainbow (r : Nat) : Prop :=
  ∀ L : List (C × B), L.length = r → L.Pairwise D.rainbow → False

theorem short {r : Nat} (no : D.NoRainbow r) {L : List (C × B)}
    (ok : L.Pairwise D.rainbow) : L.length < r := by
  by_cases h : r ≤ L.length
  · exact False.elim (no (L.take r) (by rw [List.length_take, Nat.min_eq_left h]) ok.take)
  · omega

/-- The option function records at most one block per set-aside column.
A remaining column i has book i = none. -/
def represented (book : C → Option B) (i : C) (b : B) : Prop :=
  ∃ e : C × B, book e.1 = some e.2 ∧ D.inside e (D.mem i b)

private theorem different_recorders {book : C → Option B} {e f : C × B}
    (he : book e.1 = some e.2) (hf : book f.1 = some f.2)
    (ha : D.apart e f) : e.1 ≠ f.1 := by
  intro eq
  have hb : e.2 = f.2 := Option.some.inj (he.symm.trans ((congrArg book eq).trans hf))
  have same : e = f := Prod.ext eq hb
  subst f
  obtain ⟨x, hx⟩ := D.inhabited e.1 e.2
  exact ha x hx hx

/-- Replace any list of represented blocks in a single column by their
recorded subblocks, preserving the size of the list. -/
private theorem replace_blocks {book : C → Option B} {i : C} (l : List B)
    (nd : l.Nodup) (ready : ∀ b ∈ l, D.represented book i b) :
    ∃ L : List (C × B), L.length = l.length ∧ L.Pairwise D.rainbow ∧
      ∀ e ∈ L, book e.1 = some e.2 ∧ ∃ b ∈ l, D.inside e (D.mem i b) := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨notin, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨e, recE, subE⟩ := ready a (by simp)
    obtain ⟨L, len, pw, spec⟩ := ih nd' (fun b hb => ready b (by simp [hb]))
    refine ⟨e :: L, by simp [len], List.pairwise_cons.mpr ⟨?_, pw⟩, ?_⟩
    · intro f hf
      obtain ⟨recF, b, hb, subF⟩ := spec f hf
      have dis : D.apart e f := by
        intro x hx hy
        have eq := D.unique (subE x hx) (subF x hy)
        exact notin (eq ▸ hb)
      exact ⟨D.different_recorders recE recF dis, dis⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact ⟨recE, a, by simp, subE⟩
      · obtain ⟨recF, b, hb, subF⟩ := spec f h
        exact ⟨recF, b, by simp [hb], subF⟩

/-- Add a distinguished block to the replaced list. All entries remain in
the same region V and use either the fresh column i or a recorded column. -/
private theorem group {book : C → Option B} {i : C} {a : B} (l : List B)
    (fresh : book i = none) (nd : l.Nodup) (outside : a ∉ l)
    (ready : ∀ b ∈ l, D.represented book i b) (V : X → Prop)
    (head : D.inside (i,a) V) (tail : ∀ b ∈ l, D.inside (i,b) V) :
    ∃ L : List (C × B), L.length = l.length + 1 ∧ L.Pairwise D.rainbow ∧
      ∀ e ∈ L, D.inside e V ∧ (e.1 = i ∨ book e.1 = some e.2) := by
  obtain ⟨L, len, pw, spec⟩ := D.replace_blocks l nd ready
  refine ⟨(i,a) :: L, by simp [len], List.pairwise_cons.mpr ⟨?_, pw⟩, ?_⟩
  · intro e he
    obtain ⟨re, b, hb, sub⟩ := spec e he
    constructor
    · intro eq
      change i = e.1 at eq
      rw [← eq, fresh] at re
      contradiction
    · intro x hx hy
      have eq : a = b := D.unique hx (sub x hy)
      exact outside (eq ▸ hb)
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨head, Or.inl rfl⟩
    · obtain ⟨re, b, hb, sub⟩ := spec e h
      exact ⟨fun x hx => tail b hb x (sub x hx), Or.inr re⟩

private theorem list_size {l t : List B} (nd : l.Nodup)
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

/-- Paper, lines 213–220. Any list of distinct represented blocks of a
fresh column has size at most p, where r = p + 2. The list available need
only witness that there are at least r block names in that column. -/
theorem represented_le {p : Nat} {book : C → Option B} {i : C}
    (no : D.NoRainbow (p+2)) (fresh : book i = none)
    (available : List B) (distinct : available.Nodup)
    (many : p+2 ≤ available.length) (l : List B)
    (nd : l.Nodup) (ready : ∀ b ∈ l, D.represented book i b) : l.length ≤ p := by
  classical
  by_cases h : l.length ≤ p
  · exact h
  let t := l.take (p+1)
  have len : t.length = p+1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have existsOther : ∃ b ∈ available, b ∉ t := by
    apply Classical.byContradiction
    intro absent
    have le := list_size (t := t) distinct (by
      intro b hb
      exact Classical.byContradiction (fun ht => absent ⟨b, hb, ht⟩))
    omega
  obtain ⟨a, _, ha⟩ := existsOther
  obtain ⟨L, nL, pw, _⟩ := D.group t fresh (nd.sublist (List.take_sublist _ _)) ha
    (fun b hb => ready b (List.mem_of_mem_take hb)) (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have := D.short no pw
  omega

/-- A partial second matching has one small block per recorded column,
with distinct block sets. Names of equal sets may differ by column. -/
def Recording (small : C → B → Prop) (book : C → Option B) : Prop :=
  (∀ i b, book i = some b → small i b) ∧
  ∀ i b j c, book i = some b → book j = some c →
    (∀ x, D.mem i b x ↔ D.mem j c x) → i = j

/-- Maximal under extension of the recording, not maximum cardinality. -/
def MaximalRecording (small : C → B → Prop) (book : C → Option B) : Prop :=
  D.Recording small book ∧ ∀ next : C → Option B, D.Recording small next →
    (∀ j b, book j = some b → next j = some b) → next = book

/-- A small block in a remaining column must have been recorded verbatim. -/
theorem recorded_of_small {small : C → B → Prop} {book : C → Option B}
    (maximal : D.MaximalRecording small book) {i : C} {b : B}
    (fresh : book i = none) (hs : small i b) :
    ∃ j c, book j = some c ∧ ∀ x, D.mem j c x ↔ D.mem i b x := by
  classical
  apply Classical.byContradiction
  intro missing
  let next := fun j => if j = i then some b else book j
  have keeps : ∀ j c, book j = some c → next j = some c := by
    intro j c h
    by_cases eq : j = i
    · rw [eq, fresh] at h
      contradiction
    · simpa [next, eq] using h
  have casesNext : ∀ j c, next j = some c → (j = i ∧ c = b) ∨ book j = some c := by
    intro j c h
    by_cases eq : j = i
    · left
      exact ⟨eq, by simpa [next, eq] using h.symm⟩
    · right
      simpa [next, eq] using h
  have valid : D.Recording small next := by
    constructor
    · intro j c hj
      rcases casesNext j c hj with ⟨rfl, rfl⟩ | old
      · exact hs
      · exact maximal.1.1 j c old
    · intro j c k d hj hk same
      rcases casesNext j c hj with ⟨hj', hc⟩ | oldJ <;>
        rcases casesNext k d hk with ⟨hk', hd⟩ | oldK
      · exact hj'.trans hk'.symm
      · subst j c
        exact False.elim (missing ⟨k, d, oldK, fun x => (same x).symm⟩)
      · subst k d
        exact False.elim (missing ⟨j, c, oldJ, same⟩)
      · exact maximal.1.2 j c k d oldJ oldK same
  have eq : next i = book i := congrFun (maximal.2 next valid keeps) i
  simp [next, fresh] at eq

theorem represented_of_small {small : C → B → Prop} {book : C → Option B}
    (maximal : D.MaximalRecording small book) {i : C} {b : B}
    (fresh : book i = none) (hs : small i b) : D.represented book i b := by
  obtain ⟨j, c, used, same⟩ := D.recorded_of_small maximal fresh hs
  exact ⟨(j,c), used, fun x hx => (same x).mp hx⟩


/-- Joining the two lists uses no assumption that the recorded columns on
the two sides are different. Their nonempty blocks lie on opposite sides. -/
private theorem across {book : C → Option B} {i k : C} {V W : X → Prop}
    {e f : C × B} (hi : book i = none) (hk : book k = none) (ne : i ≠ k)
    (split : ∀ x, V x → W x → False)
    (left : D.inside e V ∧ (e.1 = i ∨ book e.1 = some e.2))
    (right : D.inside f W ∧ (f.1 = k ∨ book f.1 = some f.2)) : D.rainbow e f := by
  have dis : D.apart e f := fun x hx hy => split x (left.1 x hx) (right.1 x hy)
  refine ⟨?_, dis⟩
  intro eq
  rcases left.2 with li | le <;> rcases right.2 with rk | rf
  · exact ne (li.symm.trans (eq.trans rk))
  · rw [← eq, li, hi] at rf
    contradiction
  · rw [eq, rk, hk] at le
    contradiction
  · exact D.different_recorders le rf dis eq

/-- A fixed naming of the remaining columns, with their p represented
blocks and two additional distinguished blocks. Larger blocks outside all
these names constitute W. No size bound or maximality of W is required. -/
structure Layout (p : Nat) (I : Type z) where
  book : C → Option B
  col : I → C
  inj : Function.Injective col
  fresh : ∀ i, book (col i) = none
  pick : I → Bool → B
  pickInj : ∀ i, Function.Injective (pick i)
  reps : I → List B
  size : ∀ i, (reps i).length = p
  nd : ∀ i, (reps i).Nodup
  other : ∀ i t, pick i t ∉ reps i
  ready : ∀ i b, b ∈ reps i → D.represented book (col i) b

namespace Layout
variable {D : BlockSystem X C B} {p : Nat} {I : Type z} (F : D.Layout p I)

/-- Once p different represented names are listed, they exhaust all
represented blocks. This does not need an additional exhaustion hypothesis. -/
theorem exact_reps (no : D.NoRainbow (p+2)) (i : I) (b : B) :
    D.represented F.book (F.col i) b ↔ b ∈ F.reps i := by
  refine ⟨fun hb => ?_, F.ready i b⟩
  apply Classical.byContradiction
  intro miss
  let avail := F.pick i true :: F.pick i false :: F.reps i
  have neq : F.pick i true ≠ F.pick i false := by
    intro eq
    have := F.pickInj i eq
    contradiction
  have ndA : avail.Nodup := by
    simp [avail, List.nodup_cons, neq, F.other, F.nd]
  have bound := D.represented_le no (F.fresh i) avail ndA (by simp [avail, F.size])
    (b :: F.reps i) (List.nodup_cons.mpr ⟨miss, F.nd i⟩) (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact hb
      · exact F.ready i c h)
  simp [F.size] at bound
  omega

/-- Relative to the row universe of interest, W is the complement of the
distinguished and represented parts. -/
def rest (i : I) (x : X) : Prop :=
  (∀ t, ¬ D.mem (F.col i) (F.pick i t) x) ∧
  (∀ b ∈ F.reps i, ¬ D.mem (F.col i) b x)

/-- A parameter tuple for (unions). The subset J is a Boolean indicator
on block names, normalized to be false off the represented list. -/
structure Choice where
  idx : I
  side : Bool
  sel : B → Bool
  extra : X → Prop
  supported : ∀ b, sel b = true → b ∈ F.reps idx
  allowed : ∀ x, extra x → F.rest idx x

namespace Choice
variable {F : D.Layout p I} (a : F.Choice)

def chosen : List B := (F.reps a.idx).filter a.sel
def omitted : List B := (F.reps a.idx).filter (fun b => !a.sel b)
def weight : Nat := a.chosen.length

def carrier (x : X) : Prop :=
  D.mem (F.col a.idx) (F.pick a.idx a.side) x ∨
    (∃ b, a.sel b = true ∧ D.mem (F.col a.idx) b x) ∨ a.extra x

private theorem split_length (l : List B) (f : B → Bool) :
    (l.filter f).length + (l.filter (fun b => !f b)).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases e : f b <;> simp [e] <;> omega

theorem weight_add_omitted : a.weight + a.omitted.length = p :=
  (split_length (F.reps a.idx) a.sel).trans (F.size a.idx)

private theorem read_pick {t : Bool} {x : X}
    (hx : D.mem (F.col a.idx) (F.pick a.idx t) x) :
    a.carrier x ↔ t = a.side := by
  constructor
  · intro h
    rcases h with main | ⟨b, yes, hb⟩ | ext
    · exact F.pickInj a.idx (D.unique hx main)
    · have eq := D.unique hx hb
      exact False.elim (F.other a.idx t (eq ▸ a.supported b yes))
    · exact False.elim ((a.allowed x ext).1 t hx)
  · intro eq
    subst t
    exact Or.inl hx

private theorem read_sel {b : B} (hb : b ∈ F.reps a.idx) {x : X}
    (hx : D.mem (F.col a.idx) b x) : a.carrier x ↔ a.sel b = true := by
  constructor
  · intro h
    rcases h with main | ⟨d, yes, hd⟩ | ext
    · have eq := D.unique hx main
      exact False.elim (F.other a.idx a.side (eq ▸ hb))
    · rw [D.unique hx hd]
      exact yes
    · exact False.elim ((a.allowed x ext).2 b hb hx)
  · exact fun yes => Or.inr (Or.inl ⟨b, yes, hx⟩)

private theorem read_extra {x : X} (remain : F.rest a.idx x) :
    a.carrier x ↔ a.extra x := by
  constructor
  · intro h
    rcases h with main | ⟨b, yes, hb⟩ | ext
    · exact False.elim (remain.1 _ main)
    · exact False.elim (remain.2 b (a.supported b yes) hb)
    · exact ext
  · exact fun h => Or.inr (Or.inr h)

private theorem inner :
    ∃ L : List (C × B), L.length = a.weight + 1 ∧ L.Pairwise D.rainbow ∧
      ∀ e ∈ L, D.inside e a.carrier ∧ (e.1 = F.col a.idx ∨ F.book e.1 = some e.2) := by
  apply D.group (a := F.pick a.idx a.side) a.chosen (F.fresh a.idx)
  · exact (F.nd a.idx).sublist List.filter_sublist
  · exact fun h => F.other _ _ (List.mem_filter.mp h).1
  · exact fun b h => F.ready _ b (List.mem_filter.mp h).1
  · exact fun _ hx => Or.inl hx
  · exact fun b h _ hx => Or.inr (Or.inl ⟨b, (List.mem_filter.mp h).2, hx⟩)

private theorem outer :
    ∃ L : List (C × B), L.length = a.omitted.length + 1 ∧ L.Pairwise D.rainbow ∧
      ∀ e ∈ L, D.inside e (fun x => ¬ a.carrier x) ∧
        (e.1 = F.col a.idx ∨ F.book e.1 = some e.2) := by
  apply D.group (a := F.pick a.idx (!a.side)) a.omitted (F.fresh a.idx)
  · exact (F.nd a.idx).sublist List.filter_sublist
  · exact fun h => F.other _ _ (List.mem_filter.mp h).1
  · exact fun b h => F.ready _ b (List.mem_filter.mp h).1
  · intro x hx h
    have contra := (a.read_pick (t := !a.side) hx).mp h
    cases e : a.side <;> simp [e] at contra
  · intro b h x hx hmem
    have yes := (a.read_sel (List.mem_filter.mp h).1 hx).mp hmem
    have no : (!a.sel b) = true := (List.mem_filter.mp h).2
    simp [yes] at no

/-- For different columns, inclusion forces strict growth of the number
of selected represented blocks, even for arbitrary permitted Y. -/
theorem cross_lt (no : D.NoRainbow (p+2)) {b : F.Choice}
    (diff : a.idx ≠ b.idx) (incl : ∀ x, a.carrier x → b.carrier x) :
    a.weight < b.weight := by
  obtain ⟨L, leftLen, leftPw, left⟩ := a.inner
  obtain ⟨R, rightLen, rightPw, right⟩ := b.outer
  have pw : (L ++ R).Pairwise D.rainbow := by
    apply List.pairwise_append.mpr
    refine ⟨leftPw, rightPw, ?_⟩
    intro e he f hf
    exact D.across (F.fresh a.idx) (F.fresh b.idx) (fun h => diff (F.inj h))
      (fun x hx hy => hy (incl x hx)) (left e he) (right f hf)
  have len := D.short no pw
  rw [List.length_append, leftLen, rightLen] at len
  have := b.weight_add_omitted
  omega


private theorem within {b : F.Choice} (same : a.idx = b.idx)
    (incl : ∀ x, a.carrier x → b.carrier x) :
    a.side = b.side ∧ (∀ d, a.sel d = true → b.sel d = true) ∧
      ∀ x, a.extra x → b.extra x := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := D.inhabited (F.col a.idx) (F.pick a.idx a.side)
    have hx' := incl x (Or.inl hx)
    rw [same] at hx
    exact (b.read_pick hx).mp hx'
  · intro d hd
    obtain ⟨x, hx⟩ := D.inhabited (F.col a.idx) d
    have hx' := incl x (Or.inr (Or.inl ⟨d, hd, hx⟩))
    have mem := a.supported d hd
    rw [same] at hx mem
    exact (b.read_sel mem hx).mp hx'
  · intro x hx
    have hy := a.allowed x hx
    rw [same] at hy
    exact (b.read_extra hy).mp (incl x (Or.inr (Or.inr hx)))

private theorem mono_filter {f g : B → Bool} (imp : ∀ d, f d = true → g d = true)
    (l : List B) : (l.filter f).Sublist (l.filter g) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons x l ih =>
    by_cases hf : f x = true
    · simpa [hf, imp x hf] using ih.cons₂ x
    · by_cases hg : g x = true
      · simpa [hf, hg] using ih.cons x
      · simpa [hf, hg] using ih

private theorem ext_choice {b : F.Choice} (hi : a.idx = b.idx) (hs : a.side = b.side)
    (hj : a.sel = b.sel) (hy : a.extra = b.extra) : a = b := by
  cases a
  cases b
  simp_all

/-- Distinctness in (unions), including the free subsets of W. -/
theorem distinct (no : D.NoRainbow (p+2)) {b : F.Choice}
    (same : ∀ x, a.carrier x ↔ b.carrier x) : a = b := by
  have inc := fun x => (same x).mp
  have rev := fun x => (same x).mpr
  by_cases idxEq : a.idx = b.idx
  · obtain ⟨sideEq, fw, fwY⟩ := a.within idxEq inc
    obtain ⟨_, bw, bwY⟩ := b.within idxEq.symm rev
    exact a.ext_choice idxEq sideEq
      (funext fun d => Bool.eq_iff_iff.mpr ⟨fw d, bw d⟩)
      (funext fun x => propext ⟨fwY x, bwY x⟩)
  · have := a.cross_lt no idxEq inc
    have := b.cross_lt no (Ne.symm idxEq) rev
    omega

/-- The map sending a parameter tuple to its union is injective. -/
theorem carrier_injective (no : D.NoRainbow (p+2)) :
    Function.Injective (carrier (F := F)) := by
  intro a b h
  exact a.distinct no (by intro x; rw [h])

/-- Even if W is nonempty, every fixed level with the same extra set is
an antichain. -/
theorem fixed_extra (no : D.NoRainbow (p+2)) {b : F.Choice}
    (level : a.weight = b.weight) (sameExtra : a.extra = b.extra)
    (incl : ∀ x, a.carrier x → b.carrier x) : a = b := by
  by_cases idxEq : a.idx = b.idx
  · obtain ⟨sideEq, fw, _⟩ := a.within idxEq incl
    have sub : a.chosen.Sublist b.chosen := by
      unfold chosen
      rw [idxEq]
      exact mono_filter fw _
    have eq := sub.eq_of_length level
    refine a.ext_choice idxEq sideEq (funext fun d => Bool.eq_iff_iff.mpr ⟨fw d, ?_⟩) sameExtra
    intro yes
    have mem : d ∈ b.chosen := List.mem_filter.mpr ⟨b.supported d yes, yes⟩
    rw [← eq] at mem
    exact (List.mem_filter.mp mem).2
  · have := a.cross_lt no idxEq incl
    omega

/-- Paper, lines 232–251. At fixed |J| and with W empty, inclusion of
the unions forces identical choices. -/
theorem antichain (no : D.NoRainbow (p+2)) (empty : ∀ i x, ¬ F.rest i x)
    {b : F.Choice} (level : a.weight = b.weight)
    (incl : ∀ x, a.carrier x → b.carrier x) : a = b := by
  apply a.fixed_extra no level _ incl
  exact funext fun x => propext ⟨fun hx => False.elim (empty _ x (a.allowed x hx)),
    fun hx => False.elim (empty _ x (b.allowed x hx))⟩

end Choice
end Layout


/-! ## From the original matrix and the first matching to NoRainbow -/

/-- Pair two lists of the same size, injectively on the first list when
the second list has no repetitions. -/
private theorem pair_lists {A : Type z} (l r : List A)
    (eq : l.length = r.length) (nd : r.Nodup) :
    ∃ f : A → A, (∀ x ∈ l, f x ∈ r) ∧
      ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  classical
  induction l generalizing r with
  | nil => exact ⟨id, by simp⟩
  | cons a l ih =>
    cases r with
    | nil => simp at eq
    | cons b r =>
      obtain ⟨notin, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨g, maps, inj⟩ := ih r (by simpa using eq) nd'
      refine ⟨fun x => if x = a then b else g x, ?_, ?_⟩
      · intro x hx
        by_cases h : x = a
        · simp [h]
        · have ht := (List.mem_cons.mp hx).resolve_left h
          simp [h, maps x ht]
      · intro x hx y hy e
        by_cases h : x = a
        · subst x
          by_cases k : y = a
          · exact k.symm
          · have hy' := maps y ((List.mem_cons.mp hy).resolve_left k)
            simp [k] at e
            exact False.elim (notin (e ▸ hy'))
        · have hx' := (List.mem_cons.mp hx).resolve_left h
          by_cases k : y = a
          · subst y
            simp [h] at e
            exact False.elim (notin (e ▸ maps x hx'))
          · have hy' := (List.mem_cons.mp hy).resolve_left k
            exact inj x hx' y hy' (by simpa [h,k] using e)

/-- Pair A minus T with T minus A, keeping the original column labels. -/
private theorem exchange {A : Type z} (l r : List A) (eq : l.length = r.length)
    (nl : l.Nodup) (nr : r.Nodup) :
    ∃ f : A → A, (∀ x, x ∈ l → x ∉ r → f x ∈ r ∧ f x ∉ l) ∧
      ∀ x, x ∈ l → x ∉ r → ∀ y, y ∈ l → y ∉ r → f x = f y → x = y := by
  classical
  let mem := fun (s : List A) (x : A) => decide (x ∈ s)
  have sub (s t : List A) (ns : s.Nodup) :
      (s.filter (mem t)).length ≤ (t.filter (mem s)).length := by
    apply list_size (ns.sublist List.filter_sublist)
    intro x hx
    simp [mem] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  have lengths : (l.filter (fun x => !mem r x)).length =
      (r.filter (fun x => !mem l x)).length := by
    have hl := Layout.Choice.split_length l (mem r)
    have hr := Layout.Choice.split_length r (mem l)
    have a := sub l r nl
    have b := sub r l nr
    omega
  obtain ⟨f, maps, inj⟩ := pair_lists _ _ lengths (nr.sublist List.filter_sublist)
  refine ⟨f, ?_, ?_⟩
  · intro x hx hy
    have := maps x (by simp [mem, hx, hy])
    simpa [mem] using this
  · intro x hx hx' y hy hy'
    exact inj x (by simp [mem, hx, hx']) y (by simp [mem, hy, hy'])

universe r c s
variable {Row : Type r} {Col : Type c} {Sym : Type s}

/-- The first matching. The data are needed only on matched columns.
A matching of maximum size is not required for the exchange argument. -/
structure SingletonMatch (Row : Type r) (Col : Type c) (Sym : Type s) where
  matrix : Col → Row → Sym
  unmatched : List Col
  nd : unmatched.Nodup
  point : Col → Row
  injective : ∀ i, i ∉ unmatched → ∀ j, j ∉ unmatched → point i = point j → i = j
  singleton : ∀ i, i ∉ unmatched → ∀ x, matrix i x = matrix i (point i) → x = point i

namespace SingletonMatch
variable (M : SingletonMatch Row Col Sym)

/-- Two agreements in every target. -/
def covers : Prop := ∀ word : Col → Sym,
  ∃ x i j, i ≠ j ∧ M.matrix i x = word i ∧ M.matrix j x = word j

/-- Defining condition for H, including the unmatched columns. -/
def good (i : Col) : Prop := i ∉ M.unmatched →
  ∀ a ∈ M.unmatched, ∀ x, M.matrix a x = M.matrix a (M.point i) → x = M.point i

/-- Any r distinct columns of H can simultaneously be left out. The other
columns use distinct old singleton rows, with the corresponding singleton
property checked in their new columns. -/
theorem reroute (T : List Col) (cnt : M.unmatched.length = T.length)
    (nd : T.Nodup) (ok : ∀ i ∈ T, M.good i) :
    ∃ f : Col → Col,
      (∀ i, i ∉ T → f i ∉ M.unmatched ∧
        ∀ x, M.matrix i x = M.matrix i (M.point (f i)) → x = M.point (f i)) ∧
      ∀ i, i ∉ T → ∀ j, j ∉ T → f i = f j → i = j := by
  classical
  obtain ⟨g, change, inj⟩ := exchange M.unmatched T cnt M.nd nd
  refine ⟨fun i => if i ∈ M.unmatched then g i else i, ?_, ?_⟩
  · intro i hi
    by_cases a : i ∈ M.unmatched
    · simp only [if_pos a]
      obtain ⟨inside, free⟩ := change i a hi
      exact ⟨free, ok (g i) inside free i a⟩
    · simp only [if_neg a]
      exact ⟨a, M.singleton i a⟩
  · intro i hi j hj h
    by_cases a : i ∈ M.unmatched <;> by_cases b : j ∈ M.unmatched <;>
      simp only [a,b, if_true, if_false] at h
    · exact inj i a hi j b hj h
    · exact False.elim (hj (h ▸ (change i a hi).1))
    · exact False.elim (hi (h ▸ (change j b hj).1))
    · exact h

end SingletonMatch


/-- Connection to the enlarged blocks of H. The map view identifies a row
in U with its local name and sends the matched rows to none. Each enlarged
block contains the original symbol block specified by symbol. -/
structure Exposure (M : SingletonMatch Row Col Sym) where
  column : C → Col
  inj : Function.Injective column
  good : ∀ i, M.good (column i)
  view : Row → Option X
  away : ∀ j, j ∉ M.unmatched → view (M.point j) = none
  symbol : C → B → Sym
  shrink : ∀ i b x, M.matrix (column i) x = symbol i b →
    ∃ y, view x = some y ∧ D.mem i b y

private theorem unique_hit {L : List (C × B)} (pw : L.Pairwise D.rainbow)
    {e f : C × B} (he : e ∈ L) (hf : f ∈ L) {y : X}
    (a : D.mem e.1 e.2 y) (b : D.mem f.1 f.2 y) : e = f := by
  induction L with
  | nil => simp at he
  | cons q l ih =>
    obtain ⟨out, inner⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp he with h | h <;> rcases List.mem_cons.mp hf with k | k
    · exact h.trans k.symm
    · subst q
      exact False.elim ((out f k).2 y a b)
    · subst q
      exact False.elim ((out e h).2 y b a)
    · exact ih inner h k

/-- Lines 188–198. Starting with a covering matrix, the singleton matching
and enlarged whole blocks, rule out r disjoint blocks in distinct columns.
No disjoint-choice impossibility is assumed here. -/
theorem noRainbow_of_cover {M : SingletonMatch Row Col Sym}
    (cover : M.covers) (E : D.Exposure M) : D.NoRainbow M.unmatched.length := by
  classical
  intro L len pw
  let T := L.map (fun e => E.column e.1)
  have nd : T.Nodup := List.pairwise_map.mpr
    (pw.imp (fun h eq => h.1 (E.inj eq)))
  have good : ∀ i ∈ T, M.good i := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    exact E.good _
  obtain ⟨f, fixed, inj⟩ := M.reroute T (by simp [T, len]) nd good
  -- At exposed columns take the original symbol, and elsewhere choose
  -- the symbol of the reassigned singleton.
  have chooseWord : ∀ i : Col, ∃ a : Sym, ∀ x, M.matrix i x = a →
      (∃ e ∈ L, E.column e.1 = i ∧ ∃ y, E.view x = some y ∧ D.mem e.1 e.2 y) ∨
      (i ∉ T ∧ x = M.point (f i) ∧ E.view x = none) := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
      exact ⟨E.symbol e.1 e.2, fun x hx =>
        Or.inl ⟨e, he, rfl, E.shrink e.1 e.2 x hx⟩⟩
    · refine ⟨M.matrix i (M.point (f i)), ?_⟩
      intro x hx
      have eq := (fixed i hi).2 x hx
      exact Or.inr ⟨hi, eq, (congrArg E.view eq).trans (E.away _ (fixed i hi).1)⟩
  obtain ⟨word, spec⟩ := Classical.axiomOfChoice chooseWord
  obtain ⟨x, i, j, ne, left, right⟩ := cover word
  rcases spec i x left with ⟨e, he, ie, y, ey, my⟩ | ⟨hi, a, u⟩ <;>
    rcases spec j x right with ⟨g, hg, jg, z, ez, mz⟩ | ⟨hj, b, v⟩
  · have yz := Option.some.inj (ey.symm.trans ez)
    subst z
    have eq := D.unique_hit pw he hg my mz
    subst g
    exact ne (ie.symm.trans jg)
  · rw [v] at ey
    contradiction
  · rw [u] at ez
    contradiction
  · have eq := M.injective _ (fixed i hi).1 _ (fixed j hj).1 (a.symm.trans b)
    exact ne (inj i hi j hj eq)

/-- As soon as H offers a single named block, at least two columns
were unmatched. This follows by applying the bound to a singleton list. -/
theorem two_le_unmatched {M : SingletonMatch Row Col Sym}
    (cover : M.covers) (E : D.Exposure M) (e : C × B) : 2 ≤ M.unmatched.length := by
  exact D.short (D.noRainbow_of_cover cover E) (L := [e]) (by simp)

/-- Both claims of the unions lemma, with the matrix and matching as input.
Here p = r - 2 is written as r = p + 2 to keep the small cases explicit. -/
theorem unions {M : SingletonMatch Row Col Sym} {p : Nat} {I : Type z}
    (cover : M.covers) (E : D.Exposure M) (count : M.unmatched.length = p+2)
    (F : D.Layout p I) :
    Function.Injective (Layout.Choice.carrier (F := F)) ∧
      ((∀ i x, ¬ F.rest i x) → ∀ a b : F.Choice, a.weight = b.weight →
        (∀ x, a.carrier x → b.carrier x) → a = b) := by
  have no := D.noRainbow_of_cover cover E
  rw [count] at no
  exact ⟨Layout.Choice.carrier_injective no,
    fun empty a _ level inc => a.antichain no empty level inc⟩

end BlockSystem
end Diagonal


/-! ## Construction of the first matching, the exposed family and its blocks

Input is the row-major two-agreement assertion. It is stated inline to
avoid a second definition of TwoHits. No distinctness of the rows is needed.
-/
namespace Diagonal.BlockSystem
namespace Reduction

variable {m n q : Nat}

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

private theorem nd_map {A B : Type} {l : List A} (nd : l.Nodup) (f : A → B)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hx hy hne he => hne (inj _ hx _ hy he)) nd)

private theorem nd_append {A : Type} {l r : List A} (a : l.Nodup) (b : r.Nodup)
    (dis : ∀ i ∈ l, i ∈ r → False) : (l ++ r).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨a,b,?_⟩
  intro i hi j hj eq
  subst j
  exact dis i hi hj

private theorem fin_size {k : Nat} {l : List (Fin k)} (nd : l.Nodup) :
    l.length ≤ k := by
  simpa using list_size (t := List.finRange k) nd (fun i _ => mem_all i)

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

abbrev Match (m n q : Nat) := SingletonMatch (Fin m) (Fin n) (Fin q)

def Full (M : Match m n q) : Prop := ∀ i b, ∃ x, M.matrix i x = b

def Best (M : Match m n q) : Prop :=
  ∀ N : Match m n q, N.matrix = M.matrix → M.unmatched.length ≤ N.unmatched.length

/-- Replace each deficient column by an arbitrary surjective column.
To transfer coverage, request an old missing symbol in every such column.
Both hits must then be in the unchanged columns. Minimize the number of
unmatched columns over the singleton matchings of the new matrix. -/
theorem match_exists (hq : 0 < q) (hm : q ≤ m) (A : Fin m → Fin n → Fin q)
    (cover : ∀ y : Fin n → Fin q, ∃ i : Fin m, ∃ j k : Fin n,
      j ≠ k ∧ A i j = y j ∧ A i k = y k) :
    ∃ M : Match m n q, M.covers ∧ Full M ∧ Best M := by
  classical
  let good := fun j => ∀ b, ∃ i, A i j = b
  let new : Fin n → Fin m → Fin q := fun j i =>
    if good j then A i j else ⟨i.val % q, Nat.mod_lt _ hq⟩
  have full : ∀ j b, ∃ i, new j i = b := by
    intro j b
    by_cases g : good j
    · simpa [new, g] using g b
    · refine ⟨⟨b.val, by omega⟩, ?_⟩
      simp only [new, if_neg g]
      exact Fin.ext (Nat.mod_eq_of_lt b.isLt)
  have hits : ∀ w : Fin n → Fin q, ∃ i j k,
      j ≠ k ∧ new j i = w j ∧ new k i = w k := by
    intro w
    have chooseY : ∀ j, ∃ b, ∀ i, A i j = b → new j i = w j := by
      intro j
      by_cases g : good j
      · exact ⟨w j, fun i eq => by simpa [new, g] using eq⟩
      · have miss : ∃ b, ¬∃ i, A i j = b := by
          apply Classical.byContradiction
          intro h
          exact g (fun b => Classical.byContradiction (fun h' => h ⟨b,h'⟩))
        obtain ⟨b,h⟩ := miss
        exact ⟨b, fun i eq => False.elim (h ⟨i,eq⟩)⟩
    obtain ⟨y, spec⟩ := Classical.axiomOfChoice chooseY
    obtain ⟨i,j,k,ne,hj,hk⟩ := cover y
    exact ⟨i,j,k,ne,spec j i hj,spec k i hk⟩
  let start : Match m n q := {
    matrix := new
    unmatched := List.finRange n
    nd := nd_all n
    point := fun _ => ⟨0, by omega⟩
    injective := fun j hj => False.elim (hj (mem_all j))
    singleton := fun j hj => False.elim (hj (mem_all j)) }
  let P := fun t => ∃ N : Match m n q, N.matrix = new ∧ N.unmatched.length = t
  obtain ⟨t, ⟨M, eq, len⟩, least⟩ := min_nat (P := P) (k := start.unmatched.length)
    ⟨start,rfl,rfl⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · unfold SingletonMatch.covers
    rw [eq]
    exact hits
  · unfold Full
    rw [eq]
    exact full
  · intro N hn
    rw [len]
    exact least _ ⟨N, hn.trans eq, rfl⟩

noncomputable section
open Classical

variable (M : Match m n q)

def matched := (List.finRange n).filter (fun j => decide (j ∉ M.unmatched))
def S := (matched M).map M.point
def U := (List.finRange m).filter (fun x => !(decide (x ∈ S M)))
def H := (List.finRange n).filter (fun i => decide (M.good i))

private theorem mem_matched {j : Fin n} : j ∈ matched M ↔ j ∉ M.unmatched := by
  simp [matched, mem_all]

private theorem mem_U {x : Fin m} : x ∈ U M ↔ x ∉ S M := by
  simp [U, mem_all]

private theorem mem_H {i : Fin n} : i ∈ H M ↔ M.good i := by
  simp [H, mem_all]

private theorem nd_S : (S M).Nodup :=
  nd_map ((nd_all n).sublist List.filter_sublist) M.point fun i hi j hj =>
    M.injective i ((mem_matched M).mp hi) j ((mem_matched M).mp hj)

private theorem matched_row {j : Fin n} (hj : j ∉ M.unmatched) : M.point j ∈ S M :=
  List.mem_map_of_mem ((mem_matched M).mpr hj)

private theorem sizes {k : Nat} (l : List (Fin k)) (nd : l.Nodup) :
    l.length + ((List.finRange k).filter (fun i => !decide (i ∈ l))).length = k := by
  let f := fun i => decide (i ∈ l)
  let pos := (List.finRange k).filter f
  have h : pos.length = l.length := by
    apply Nat.le_antisymm
    · apply list_size ((nd_all k).sublist List.filter_sublist)
      intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    · exact list_size nd (fun i hi => List.mem_filter.mpr ⟨mem_all i, decide_eq_true hi⟩)
  have := Layout.Choice.split_length (List.finRange k) f
  rw [List.length_finRange] at this
  exact (congrArg (fun t => t + ((List.finRange k).filter (fun i => !f i)).length) h.symm).trans this

theorem S_count : M.unmatched.length + (S M).length = n := by
  simpa [S, matched] using sizes _ M.nd

theorem U_count : (S M).length + (U M).length = m := sizes _ (nd_S M)

theorem one_unmatched (cover : M.covers) : 0 < M.unmatched.length := by
  by_cases h : M.unmatched = []
  · have free (j : Fin n) : j ∉ M.unmatched := by simp [h]
    obtain ⟨x,i,j,diff,a,b⟩ := cover (fun j => M.matrix j (M.point j))
    exact False.elim (diff (M.injective _ (free i) _ (free j)
      ((M.singleton _ (free i) _ a).symm.trans (M.singleton _ (free j) _ b))))
  · exact List.length_pos_iff.mpr h


def isolated (j : Fin n) (x : Fin m) : Prop :=
  ∀ y, M.matrix j y = M.matrix j x → y = x

/-- A good column can be included in an exposable tuple. -/
private theorem expose_one (rpos : 0 < M.unmatched.length)
    {i : Fin n} (hi : M.good i) :
    ∃ T : List (Fin n), T.Nodup ∧ T.length = M.unmatched.length ∧
      i ∈ T ∧ ∀ j ∈ T, M.good j := by
  have allGood (j : Fin n) (hj : j ∈ M.unmatched) : M.good j :=
    fun contra => False.elim (contra hj)
  by_cases h : i ∈ M.unmatched
  · exact ⟨M.unmatched, M.nd, rfl, h, allGood⟩
  · cases e : M.unmatched with
    | nil => simp [e] at rpos
    | cons a l =>
      have nd := M.nd
      rw [e] at nd h
      refine ⟨i :: l, List.nodup_cons.mpr ⟨fun h' => h (by simp [h']),
        (List.nodup_cons.mp nd).2⟩, rfl, by simp, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | inL
      · exact hi
      · exact allGood j (by simp [e,inL])

/-- An exposed column cannot have any singleton among the rows in U.
Otherwise the rerouted matching can be augmented by that singleton. -/
theorem singleton_in_S (cover : M.covers) (best : Best M)
    {i : Fin n} (hi : M.good i) {x : Fin m} (iso : isolated M i x) : x ∈ S M := by
  apply Classical.byContradiction
  intro free
  have pos := one_unmatched M cover
  obtain ⟨T, nd, count, inT, ok⟩ := expose_one M pos hi
  obtain ⟨f, fixed, inj⟩ := M.reroute T count.symm nd ok
  let g : Fin n → Fin m := fun j => if j = i then x else M.point (f j)
  have outside (j) (hj : j ∉ T.erase i) (ne : j ≠ i) : j ∉ T :=
    fun h => hj ((List.mem_erase_of_ne ne).mpr h)
  have old (j) (hj : j ∉ T) : M.point (f j) ∈ S M := matched_row M (fixed j hj).1
  have pin (j) (hj : j ∉ T.erase i) : isolated M j (g j) := by
    by_cases ne : j = i
    · subst j
      simpa [g] using iso
    · simp only [g,if_neg ne]
      exact (fixed _ (outside j hj ne)).2
  have sep (j) (hj : j ∉ T.erase i) (k) (hk : k ∉ T.erase i) (eq : g j = g k) :
      j = k := by
    by_cases a : j = i <;> by_cases b : k = i <;> simp only [g,a,b,if_true,if_false] at eq
    · exact a.trans b.symm
    · exact False.elim (free (eq ▸ old k (outside k hk b)))
    · exact False.elim (free (eq ▸ old j (outside j hj a)))
    · have jT := outside j hj a
      have kT := outside k hk b
      exact inj j jT k kT (M.injective _ (fixed j jT).1 _ (fixed k kT).1 eq)
  let N : Match m n q := {
    matrix := M.matrix
    unmatched := T.erase i
    nd := nd.erase i
    point := g
    injective := sep
    singleton := pin }
  have impossible := best N rfl
  change M.unmatched.length ≤ (T.erase i).length at impossible
  rw [List.length_erase_of_mem inT] at impossible
  omega

/-- All points of S that fail to be singleton blocks in a column. -/
def bad (j : Fin n) := (S M).filter fun x => !decide (isolated M j x)

private theorem mem_bad (i : Fin n) {x : Fin m} :
    x ∈ bad M i ↔ x ∈ S M ∧ ¬ isolated M i x := by
  simp [bad]

/-- In one good column, use one row for every symbol plus one more
for each symbol represented by a nonsingleton. This proves the bound on
omitted singletons without a formula for the sum of the block sizes. -/
theorem bad_bound (cover : M.covers) (full : Full M) (best : Best M)
    {j : Fin n} (hj : M.good j) :
    q + q + (bad M j).length ≤ m + (S M).length := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (full j)
  let iso := fun b => decide (isolated M j (f b))
  let singles := (List.finRange q).filter iso
  let multi := (List.finRange q).filter (fun b => !iso b)
  have total : singles.length + multi.length = q :=
    (Layout.Choice.split_length _ _).trans List.length_finRange
  have inj : Function.Injective f := by
    intro b c e
    exact (hf b).symm.trans ((congrArg (M.matrix j) e).trans (hf c))
  have allnd := nd_map (nd_all q) f (fun _ _ _ _ he => inj he)
  have single (b) (h : b ∈ singles) : isolated M j (f b) :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have nd1 : (singles.map f ++ bad M j).Nodup := by
    apply nd_append (nd_map ((nd_all q).sublist List.filter_sublist) f (fun _ _ _ _ he => inj he))
      ((nd_S M).sublist List.filter_sublist)
    intro x hx h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact ((mem_bad M j).mp h).2 (single b hb)
  have atMostS := list_size (t := S M) nd1 (by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact singleton_in_S M cover best hj (single b hb)
    · exact ((mem_bad M j).mp h).1)
  rw [List.length_append, List.length_map] at atMostS
  have second : ∀ b, ∃ y, b ∈ multi → M.matrix j y = b ∧ y ≠ f b := by
    intro b
    by_cases h : b ∈ multi
    · have ns : ¬ isolated M j (f b) := by
        intro h'
        have ne : (!iso b) = true := (List.mem_filter.mp h).2
        simp [iso, h'] at ne
      have ex : ∃ y, M.matrix j y = b ∧ y ≠ f b := by
        apply Classical.byContradiction
        intro fail
        exact ns (fun y eq => Classical.byContradiction (fun ne =>
          fail ⟨y,eq.trans (hf b),ne⟩))
      obtain ⟨y,yes⟩ := ex
      exact ⟨y, fun _ => yes⟩
    · exact ⟨f b, fun hb => False.elim (h hb)⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice second
  have nd2 : ((List.finRange q).map f ++ multi.map g).Nodup := by
    apply nd_append allnd
    · apply nd_map ((nd_all q).sublist List.filter_sublist)
      intro a ha b hb eq
      exact (hg a ha).1.symm.trans ((congrArg (M.matrix j) eq).trans (hg b hb).1)
    · intro x hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp hy
      have same := (hg b hb).1.symm.trans ((congrArg (M.matrix j) eq).trans (hf a))
      subst b
      exact (hg a hb).2 eq
  have atMostRows := fin_size nd2
  simp only [List.length_append, List.length_map, List.length_finRange] at atMostRows
  omega


/-- Number of columns in H. A column excluded from H contributes its
matched row to the union of the bad lists of the unmatched columns. -/
theorem H_bound (cover : M.covers) (full : Full M) (best : Best M) :
    n ≤ (H M).length + M.unmatched.length * (m + (S M).length - (q+q)) := by
  let other := (List.finRange n).filter fun i => !decide (M.good i)
  have deleted {i} (h : i ∈ other) : ¬M.good i := by
    simpa [other,mem_all] using h
  have used (i) (h : i ∈ other) : i ∉ M.unmatched :=
    fun a => deleted h (fun ne => False.elim (ne a))
  have nd : (other.map M.point).Nodup := nd_map ((nd_all n).sublist List.filter_sublist)
    M.point (fun i hi j hj => M.injective i (used i hi) j (used j hj))
  have sub : ∀ x ∈ other.map M.point, x ∈ M.unmatched.flatMap (bad M) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    apply Classical.byContradiction
    intro missed
    apply deleted hi
    intro _ a ha
    change isolated M a (M.point i)
    apply Classical.byContradiction
    intro h
    exact missed (List.mem_flatMap.mpr ⟨a, ha,
      (mem_bad M a).mpr ⟨matched_row M (used i hi), h⟩⟩)
  have left := list_size nd sub
  rw [List.length_map] at left
  have right (l : List (Fin n)) (h : ∀ j ∈ l, j ∈ M.unmatched) :
      (l.flatMap (bad M)).length ≤ l.length * (m + (S M).length - (q+q)) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have good : M.good a := fun ne => False.elim (ne (h a (by simp)))
      have hb := bad_bound M cover full best good
      have tail := ih (fun j hj => h j (by simp [hj]))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  have r := right M.unmatched (fun _ h => h)
  have count : (H M).length + other.length = n :=
    (Layout.Choice.split_length _ _).trans List.length_finRange
  omega

/-- At least s = q - |S| symbols are missed by S in any column. -/
def whole (i : Fin n) := (List.finRange q).filter fun b =>
  !decide (b ∈ (S M).map (M.matrix i))

theorem whole_bound (i : Fin n) : q ≤ (S M).length + (whole M i).length := by
  let f := fun b => decide (b ∈ (S M).map (M.matrix i))
  have eq : ((List.finRange q).filter f).length + (whole M i).length = q :=
    (Layout.Choice.split_length _ _).trans List.length_finRange
  have le := list_size (t := (S M).map (M.matrix i))
    (l := (List.finRange q).filter f) ((nd_all q).sublist List.filter_sublist)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [List.length_map] at le
  omega

private theorem whole_free {i : Fin n} {b : Fin q} (hb : b ∈ whole M i) {x : Fin m}
    (hx : M.matrix i x = b) : x ∈ U M := by
  have miss : b ∉ (S M).map (M.matrix i) := by simpa [whole, mem_all] using hb
  exact (mem_U M).mpr (fun sx => miss (List.mem_map.mpr ⟨x,sx,hx⟩))

abbrev LocalRow := { x // x ∈ U M }
abbrev GoodCol := { i // i ∈ H M }
abbrev Label := Fin (q - (S M).length)

def original (i : GoodCol M) (j : Label M) : Fin q :=
  (whole M i.val)[j.val]'(by have := whole_bound M i.val; have := j.isLt; unfold Label at j; omega)

private theorem original_mem (i : GoodCol M) (j : Label M) :
    original M i j ∈ whole M i.val := List.getElem_mem _

private theorem original_distinct (i : GoodCol M) : Function.Injective (original M i) := by
  have nd : (whole M i.val).Nodup := (nd_all q).sublist List.filter_sublist
  intro a b e
  have ha : a.val < (whole M i.val).length := by
    have le : a.val < q - (S M).length := a.isLt
    have := whole_bound M i.val
    omega
  have hb : b.val < (whole M i.val).length := by
    have le : b.val < q - (S M).length := b.isLt
    have := whole_bound M i.val
    omega
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ ha hb lt) e)
  · exact eq
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ hb ha gt) e.symm)


/-- Keep s whole blocks. Put all remaining rows of U into the first
block, so the enlarged blocks partition U when s is positive. -/
def expanded (i : GoodCol M) (b : Label M) (x : LocalRow M) : Prop :=
  M.matrix i.val x.val = original M i b ∨
    (b.val = 0 ∧ ∀ j, M.matrix i.val x.val ≠ original M i j)

def blocks (full : Full M) : BlockSystem (LocalRow M) (GoodCol M) (Label M) where
  mem := expanded M
  inhabited := by
    intro i b
    obtain ⟨x,hx⟩ := full i.val (original M i b)
    exact ⟨⟨x,whole_free M (original_mem M i b) hx⟩, Or.inl hx⟩
  unique := by
    intro i b c x hb hc
    rcases hb with a | ⟨a,ha⟩ <;> rcases hc with d | ⟨d,hd⟩
    · exact original_distinct M i (a.symm.trans d)
    · exact False.elim (hd b a)
    · exact False.elim (ha c d)
    · exact Fin.ext (a.trans d.symm)

theorem exhaust (cover : M.covers) (full : Full M) (nq : n ≤ q)
    (i : GoodCol M) (x : LocalRow M) : ∃ b, (blocks M full).mem i b x := by
  by_cases h : ∃ b, M.matrix i.val x.val = original M i b
  · obtain ⟨b,hb⟩ := h
    exact ⟨b,Or.inl hb⟩
  · have sz := S_count M
    have pos := one_unmatched M cover
    exact ⟨⟨0, by omega⟩,Or.inr ⟨rfl,fun b hb => h ⟨b,hb⟩⟩⟩

theorem two_rows (cover : M.covers) (full : Full M) (best : Best M)
    (i : GoodCol M) (b : Label M) :
    ∃ x y, x ≠ y ∧ (blocks M full).mem i b x ∧ (blocks M full).mem i b y := by
  obtain ⟨x,hx⟩ := full i.val (original M i b)
  have xu := whole_free M (original_mem M i b) hx
  have second : ∃ y, x ≠ y ∧ M.matrix i.val y = original M i b := by
    apply Classical.byContradiction
    intro missing
    apply (mem_U M).mp xu
    apply singleton_in_S M cover best ((mem_H M).mp i.property)
    intro y hy
    apply Classical.byContradiction
    intro neq
    exact missing ⟨y,Ne.symm neq,hy.trans hx⟩
  obtain ⟨y,diff,hy⟩ := second
  exact ⟨⟨x,xu⟩, ⟨y,whole_free M (original_mem M i b) hy⟩,
    fun eq => diff (congrArg Subtype.val eq), Or.inl hx, Or.inl hy⟩

def exposure (full : Full M) : (blocks M full).Exposure M where
  column := Subtype.val
  inj := fun _ _ h => Subtype.ext h
  good := fun i => (mem_H M).mp i.property
  view := fun x => if h : x ∈ U M then some ⟨x,h⟩ else none
  away := by
    intro j hj
    have free : M.point j ∉ U M := fun h => (mem_U M).mp h (matched_row M hj)
    simp [free]
  symbol := original M
  shrink := by
    intro i b x hx
    have u := whole_free M (original_mem M i b) hx
    exact ⟨⟨x,u⟩, by simp [u], Or.inl hx⟩

theorem r_bound (cover : M.covers) (full : Full M) (nq : n ≤ q) :
    2 ≤ M.unmatched.length := by
  have one := one_unmatched M cover
  have sz := S_count M
  have haveCol : ∃ i, i ∈ M.unmatched := by
    cases h : M.unmatched with
    | nil => simp [h] at one
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨i, hi⟩ := haveCol
  have ok : M.good i := fun missed => False.elim (missed hi)
  exact (blocks M full).two_le_unmatched cover (exposure M full)
    (⟨i,(mem_H M).mpr ok⟩,⟨0,by omega⟩)

/-- All the first-matching estimates in the notation n = q-a,
m = q+d, r unmatched columns, s = r+a, excess D = d-s. -/
theorem counts (cover : M.covers) (full : Full M) (best : Best M)
    {a d : Nat} (qn : q = n + a) (mq : m = q + d) :
    let r := M.unmatched.length
    let s := r + a
    2 ≤ r ∧ (S M).length + s = q ∧ q - (S M).length = s ∧
    (U M).length = d + s ∧ s ≤ d ∧
    n ≤ (H M).length + r * (d - s) ∧
    (∀ i : GoodCol M, (bad M i.val).length ≤ d - s) := by
  dsimp only
  have two := r_bound M cover full (by omega)
  have sc := S_count M
  have uc := U_count M
  have someGood : ∃ i, M.good i := by
    cases h : M.unmatched with
    | nil => simp [h] at two
    | cons a l => exact ⟨a,fun miss => False.elim (miss (by simp [h]))⟩
  obtain ⟨i, hi⟩ := someGood
  have bound := bad_bound M cover full best hi
  have countEq : m + (S M).length - (q+q) = d - (M.unmatched.length + a) := by omega
  have hc := H_bound M cover full best
  rw [countEq] at hc
  refine ⟨two, by omega, by omega, by omega, by omega, hc, ?_⟩
  intro j
  have := bad_bound M cover full best ((mem_H M).mp j.property)
  omega

private theorem nd_attach {A : Type} {l : List A} (nd : l.Nodup) : l.attach.Nodup := by
  have mapped : (l.attach.map Subtype.val).Nodup := by
    change l.attach.unattach.Nodup
    simpa using nd
  exact (List.pairwise_map.mp mapped).imp (fun h eq => h (congrArg Subtype.val eq))

theorem all_rows : (U M).attach.Nodup ∧ (∀ x : LocalRow M, x ∈ (U M).attach) ∧
    (U M).attach.length = (U M).length :=
  ⟨nd_attach ((nd_all m).sublist List.filter_sublist), List.mem_attach _, List.length_attach⟩

theorem all_cols : (H M).attach.Nodup ∧ (∀ i : GoodCol M, i ∈ (H M).attach) ∧
    (H M).attach.length = (H M).length :=
  ⟨nd_attach ((nd_all n).sublist List.filter_sublist), List.mem_attach _, List.length_attach⟩


/-- From a row-major two-agreement matrix to all data needed before
choosing the second matching. The original quantity s is the size of Label.
The construction also works for larger nonnegative offsets a. -/
theorem from_matrix {a d : Nat} (hn : 2 ≤ n) (qn : q = n+a) (mq : m = q+d)
    (A : Fin m → Fin n → Fin q)
    (cover : ∀ y : Fin n → Fin q, ∃ i : Fin m, ∃ j k : Fin n,
      j ≠ k ∧ A i j = y j ∧ A i k = y k) :
    ∃ M : Match m n q, ∃ full : Full M,
      let r := M.unmatched.length
      let s := r+a
      M.covers ∧ Best M ∧
      2 ≤ r ∧ s ≤ d ∧ q - (S M).length = s ∧ (U M).length = d+s ∧
      n ≤ (H M).length + r * (d-s) ∧
      (∀ i : GoodCol M, (bad M i.val).length ≤ d-s) ∧
      (blocks M full).NoRainbow r ∧
      (∀ i x, ∃ b, (blocks M full).mem i b x) ∧
      (∀ i b, ∃ x y, x ≠ y ∧ (blocks M full).mem i b x ∧ (blocks M full).mem i b y) := by
  obtain ⟨M, hits, full, best⟩ := match_exists (by omega) (by omega) A cover
  obtain ⟨two, _, labels, u, ds, h, bads⟩ := counts M hits full best qn mq
  exact ⟨M,full,hits,best,two,ds,labels,u,h,bads,
    (blocks M full).noRainbow_of_cover hits (exposure M full),
    exhaust M hits full (by omega), two_rows M hits full best⟩

end
end Reduction
end Diagonal.BlockSystem



/-! ## Second matching and its quantitative cost -/
namespace Diagonal.BlockSystem
namespace Reduction
noncomputable section
open Classical

variable {X C B : Type} (D : BlockSystem X C B)

def left (cols : List C) (book : C → Option B) :=
  cols.filter (fun i => !(book i).isSome)

def used (cols : List C) (book : C → Option B) :=
  cols.filter (fun i => (book i).isSome)

theorem split_book (cols : List C) (book : C → Option B) :
    (used cols book).length + (left cols book).length = cols.length :=
  Layout.Choice.split_length _ _

theorem exists_recording (small : C → B → Prop) (cols : List C)
    (all : ∀ i, i ∈ cols) : ∃ book, D.MaximalRecording small book := by
  let P := fun t => ∃ book, D.Recording small book ∧ (left cols book).length = t
  let empty : C → Option B := fun _ => none
  have start : P (left cols empty).length := ⟨empty, by simp [Recording, empty], rfl⟩
  obtain ⟨t,⟨book,valid,count⟩,least⟩ := min_nat start
  refine ⟨book,valid,?_⟩
  intro next good extendsBook
  have sub : (left cols next).Sublist (left cols book) := by
    apply Layout.Choice.mono_filter
    intro i hi
    cases h : book i with
    | none => simp
    | some b => simp [extendsBook i b h] at hi
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (by
    rw [count]
    exact least _ ⟨next,good,rfl⟩))
  funext i
  cases h : book i with
  | none =>
    have hi : i ∈ left cols book := by simp [left,all,h]
    rw [← eq] at hi
    cases e : next i with
    | none => rfl
    | some b => simp [left,e] at hi
  | some b => exact extendsBook i b h

/-- Count distinct binary signatures of weight at most cut by splitting
on one row. This is the cleared-denominator form of the generating-function
bound at x = u / v. It does not require the rows to have decidable equality. -/
private theorem weighted_card (u v : Nat) (uv : u ≤ v)
    (f : C → X → Bool) (rows : List X) (cut : Nat) (l : List C) (nd : l.Nodup)
    (small : ∀ i ∈ l, (rows.filter (f i)).length ≤ cut)
    (sep : ∀ i ∈ l, ∀ j ∈ l, (∀ x ∈ rows, f i x = f j x) → i = j) :
    l.length * u^cut * v^rows.length ≤ v^cut * (u+v)^rows.length := by
  induction rows generalizing l cut with
  | nil =>
    cases l with
    | nil => simp
    | cons i l =>
      have len : (i::l).length ≤ [i].length := by
        apply list_size nd
        intro j hj
        exact List.mem_singleton.mpr (sep j hj i (by simp) (by simp))
      have eq : (i::l).length = 1 := by simp at len; simp [len]
      rw [eq]
      simpa using Nat.pow_le_pow_left uv cut
  | cons x rows ih =>
    let on := fun i => f i x
    let yes := l.filter on
    let no := l.filter (fun i => !on i)
    have size : yes.length + no.length = l.length := Layout.Choice.split_length l on
    have yesMem {i} (h : i ∈ yes) : i ∈ l ∧ f i x = true := List.mem_filter.mp h
    have noMem {i} (h : i ∈ no) : i ∈ l ∧ f i x = false := by
      simpa [no,on] using h
    have boundNo : no.length * u^cut * v^rows.length ≤ v^cut * (u+v)^rows.length := by
      apply ih cut no (nd.sublist List.filter_sublist)
      · intro i hi
        simpa [(noMem hi).2] using small i (noMem hi).1
      · intro i hi j hj same
        apply sep i (noMem hi).1 j (noMem hj).1
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (noMem hi).2.trans (noMem hj).2.symm
        · exact same y hy'
    have add : yes.length * u^cut * v^(rows.length+1) ≤
        v^cut * (u+v)^rows.length * u := by
      cases cut with
      | zero =>
        have none : yes = [] := by
          cases h : yes with
          | nil => rfl
          | cons i l' =>
            have a := yesMem (i := i) (by simp [h])
            have := small i a.1
            simp [a.2] at this
        simp [none]
      | succ k =>
        have prev : yes.length * u^k * v^rows.length ≤ v^k * (u+v)^rows.length := by
          apply ih k yes (nd.sublist List.filter_sublist)
          · intro i hi
            simpa [(yesMem hi).2] using small i (yesMem hi).1
          · intro i hi j hj same
            apply sep i (yesMem hi).1 j (yesMem hj).1
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact (yesMem hi).2.trans (yesMem hj).2.symm
            · exact same y hy'
        rw [Nat.pow_succ u, Nat.pow_succ v rows.length, Nat.pow_succ v k]
        calc
          _ = (yes.length * u^k * v^rows.length) * (u*v) := by ac_rfl
          _ ≤ (v^k * (u+v)^rows.length) * (u*v) := Nat.mul_le_mul_right _ prev
          _ = _ := by ac_rfl
    rw [List.length_cons, ← size, Nat.add_mul, Nat.add_mul, Nat.pow_succ (u+v),
      ← Nat.mul_assoc, Nat.mul_add]
    apply Nat.add_le_add add
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right v boundNo


def part (rows : List X) (i : C) (b : B) :=
  rows.filter (fun x => decide (D.mem i b x))

def smallBlock (rows : List X) (cut : Nat) (i : C) (b : B) : Prop :=
  (part D rows i b).length ≤ cut

/-- Number of representatives, clearing denominators in the bound
|used| ≤ (u/v)^(-cut) (1+u/v)^m. -/
theorem used_bound {rows : List X} {cols : List C} (all : ∀ x, x ∈ rows)
    (nd : cols.Nodup) (defaultBlock : B) {cut : Nat} {book : C → Option B}
    (recording : D.Recording (smallBlock D rows cut) book)
    (u v : Nat) (uv : u ≤ v) :
    (used cols book).length * u^cut * v^rows.length ≤ v^cut * (u+v)^rows.length := by
  let name := fun i => (book i).getD defaultBlock
  have gets (i) (hi : i ∈ used cols book) : book i = some (name i) := by
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hi).2
    simp [name,h]
  apply weighted_card u v uv (fun i x => decide (D.mem i (name i) x)) rows cut
    (used cols book) (nd.sublist List.filter_sublist)
  · intro i hi
    exact recording.1 i _ (gets i hi)
  · intro i hi j hj same
    apply recording.2 _ _ _ _ (gets i hi) (gets j hj)
    intro x
    have e := same x (all x)
    simpa using e

/-- The union of the block lists contains no repeated row. -/
private theorem parts_nd {rows : List X} (nd : rows.Nodup) (i : C)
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

theorem parts_bound {rows : List X} (nd : rows.Nodup) (i : C)
    (l : List B) (nb : l.Nodup) : (l.flatMap (part D rows i)).length ≤ rows.length := by
  apply list_size (parts_nd D nd i l nb)
  intro x hx
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hx
  exact (List.mem_filter.mp hb).1

theorem part_two {rows : List X} (all : ∀ x, x ∈ rows) {i : C} {b : B}
    (two : ∃ x y, x ≠ y ∧ D.mem i b x ∧ D.mem i b y) : 2 ≤ (part D rows i b).length := by
  obtain ⟨x,y,ne,hx,hy⟩ := two
  have incl : ∀ z ∈ [x,y], z ∈ part D rows i b := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact List.mem_filter.mpr ⟨all _, decide_eq_true hx⟩
    · exact List.mem_filter.mpr ⟨all _, decide_eq_true hy⟩
  exact list_size (l := [x,y]) (by simp [ne]) incl

def smallNames (rows : List X) (names : List B) (i : C) (cut : Nat) :=
  names.filter (fun b => decide (smallBlock D rows cut i b))

def bigNames (rows : List X) (names : List B) (i : C) (cut : Nat) :=
  names.filter (fun b => !decide (smallBlock D rows cut i b))

theorem names_split (rows : List X) (names : List B) (i : C) (cut : Nat) :
    (smallNames D rows names i cut).length + (bigNames D rows names i cut).length =
      names.length := Layout.Choice.split_length _ _

/-- Each block larger than 2+k spends at least k+1 units of excess. -/
theorem excess_bound {rows : List X} (nd : rows.Nodup) (i : C)
    (two : ∀ b, 2 ≤ (part D rows i b).length)
    (names : List B) (nb : names.Nodup) (k : Nat) :
    2 * names.length + (k+1) * (bigNames D rows names i (2+k)).length ≤ rows.length := by
  apply Nat.le_trans _ (parts_bound D nd i names nb)
  clear nb
  induction names with
  | nil => simp [bigNames]
  | cons b l ih =>
    have min := two b
    unfold bigNames at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    by_cases hs : smallBlock D rows (2+k) i b
    · simp only [List.filter_cons,hs,decide_true,Bool.not_true, Bool.false_eq_true, if_false]
      omega
    · have big : 2+k < (part D rows i b).length := Nat.lt_of_not_ge hs
      simp only [List.filter_cons,hs,decide_false,Bool.not_false,if_true,List.length_cons,
        Nat.mul_succ]
      omega


/-- Layout of a diagonal column after the second matching. The number of
large blocks is at most two by excess and at least two by represented_le. -/
theorem diagonal_layout {p k : Nat} {book : C → Option B}
    (no : D.NoRainbow (p+2))
    (rows : List X) (all : ∀ x, x ∈ rows) (nd : rows.Nodup)
    (names : List B) (allB : ∀ b, b ∈ names) (nb : names.Nodup)
    (size : names.length = p+2) (limit : rows.length ≤ 2 * names.length + 3*k+2)
    (cover : ∀ i x, ∃ b, D.mem i b x)
    (two : ∀ i b, ∃ x y, x ≠ y ∧ D.mem i b x ∧ D.mem i b y)
    (maximal : D.MaximalRecording (smallBlock D rows (2+k)) book) :
    ∃ F : D.Layout p {i // book i = none}, F.book = book ∧
      (∀ i, F.col i = i.val) ∧
      (∀ i, F.reps i = smallNames D rows names i.val (2+k)) ∧
      (∀ i x, ¬ F.rest i x) := by
  let I := {i // book i = none}
  let sm := fun i : I => smallNames D rows names i.val (2+k)
  let bg := fun i : I => bigNames D rows names i.val (2+k)
  have ready (i : I) (b) (hb : b ∈ sm i) : D.represented book i.val b :=
    D.represented_of_small maximal i.property (of_decide_eq_true (List.mem_filter.mp hb).2)
  have counts (i : I) : (sm i).length = p ∧ (bg i).length = 2 := by
    have few := D.represented_le no i.property names nb (Nat.le_of_eq size.symm)
      (sm i) (nb.sublist List.filter_sublist) (ready i)
    have sum : (sm i).length + (bg i).length = names.length := names_split D _ _ _ _
    have bound : 2 * names.length + (k+1) * (bg i).length ≤ rows.length :=
      excess_bound D nd i.val (fun b => part_two D all (two i.val b)) names nb k
    by_cases large : 3 ≤ (bg i).length
    · have := Nat.mul_le_mul_left (k+1) large
      omega
    · omega
  have pairs : ∀ i : I, ∃ z : B × B, bg i = [z.1,z.2] := by
    intro i
    have h := (counts i).2
    cases hl : bg i with
    | nil => simp [hl] at h
    | cons a l =>
      cases l with
      | nil => simp [hl] at h
      | cons b l =>
        have eq : l = [] := by simpa [hl] using h
        exact ⟨(a,b), by rw [eq]⟩
  obtain ⟨pair, hp⟩ := Classical.axiomOfChoice pairs
  let pick := fun i t => if t = true then (pair i).2 else (pair i).1
  have named (i : I) (t : Bool) : pick i t ∈ bg i := by
    rw [hp]
    cases t <;> simp [pick]
  let F : D.Layout p I := {
    book := book
    col := Subtype.val
    inj := fun _ _ e => Subtype.ext e
    fresh := fun i => i.property
    pick := pick
    pickInj := by
      intro i a b e
      have unique : (bg i).Nodup := nb.sublist List.filter_sublist
      rw [hp] at unique
      have ne : (pair i).1 ≠ (pair i).2 := by simpa using unique
      cases a <;> cases b <;> simp [pick,ne,Ne.symm ne] at e ⊢
    reps := sm
    size := fun i => (counts i).1
    nd := fun _ => nb.sublist List.filter_sublist
    other := by
      intro i t h
      have yes := (List.mem_filter.mp h).2
      have no' := (List.mem_filter.mp (named i t)).2
      simp only [yes,Bool.not_true] at no'
      contradiction
    ready := ready }
  refine ⟨F,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro i x rest
  obtain ⟨b,hb⟩ := cover i.val x
  by_cases hs : smallBlock D rows (2+k) i.val b
  · exact rest.2 b (List.mem_filter.mpr ⟨allB b,decide_eq_true hs⟩) hb
  · have big : b ∈ bg i := by simp [bg,bigNames,allB,hs]
    rw [hp] at big
    simp only [List.mem_cons,List.not_mem_nil,or_false] at big
    rcases big with rfl | rfl
    · exact rest.1 false hb
    · exact rest.1 true hb


/-- End-to-end combinatorial reduction for the diagonal case n = q.
The second matching costs at most x^(-b) (1+x)^(d+r) representatives,
with the inequality stated for x = u/v after clearing denominators.
All other columns form the family for the two conclusions of (unions). -/
theorem diagonal {q m d : Nat} (hq : 2 ≤ q) (mq : m = q+d)
    (A : Fin m → Fin q → Fin q)
    (cover : ∀ y : Fin q → Fin q, ∃ i : Fin m, ∃ j k : Fin q,
      j ≠ k ∧ A i j = y j ∧ A i k = y k) :
    ∃ M : Match m q q, ∃ full : Full M, ∃ p : Nat,
      let r := p+2
      let cut := 2 + (d-r)/3
      let cols := (H M).attach
      let rows := (U M).attach
      let E := blocks M full
      ∃ book : GoodCol M → Option (Label M),
        ∃ F : E.Layout p {i // book i = none},
          M.unmatched.length = r ∧ r ≤ d ∧ rows.length = d+r ∧
          q ≤ (left cols book).length + (used cols book).length + r * (d-r) ∧
          E.MaximalRecording (smallBlock E rows cut) book ∧
          (∀ u v : Nat, u ≤ v →
            (used cols book).length * u^cut * v^(d+r) ≤ v^cut * (u+v)^(d+r)) ∧
          F.book = book ∧ (∀ i, F.col i = i.val) ∧
          (∀ i x, ¬F.rest i x) ∧ E.NoRainbow r ∧
          Function.Injective (Layout.Choice.carrier (F := F)) ∧
          (∀ a b : F.Choice, a.weight = b.weight →
            (∀ x, a.carrier x → b.carrier x) → a = b) := by
  obtain ⟨M,full,hits,best,two,le,labels,rowsLen,hsize,_,no,wholeRows,atLeastTwo⟩ :=
    from_matrix (a := 0) hq rfl mq A cover
  let p := M.unmatched.length - 2
  let r := p+2
  let k := (d-r)/3
  let cols := (H M).attach
  let rows := (U M).attach
  let E := blocks M full
  have rc : M.unmatched.length = p+2 := by unfold p; omega
  have card : rows.length = d+r := by
    have t : rows.length = (U M).length := (all_rows M).2.2
    unfold r
    omega
  have ndC : cols.Nodup := (all_cols M).1
  have ndR : rows.Nodup := (all_rows M).1
  have allC : ∀ i, i ∈ cols := (all_cols M).2.1
  have allR : ∀ x, x ∈ rows := (all_rows M).2.1
  let names := List.finRange (q - (S M).length)
  have nc : names.length = p+2 := by
    rw [List.length_finRange]
    omega
  obtain ⟨book,maximal⟩ := exists_recording E (smallBlock E rows (2+k)) cols allC
  have maxSize : rows.length ≤ 2 * names.length + 3*k+2 := by
    unfold k r at *
    omega
  rw [rc] at no
  obtain ⟨F,hbook,hcol,_,empty⟩ := diagonal_layout E no rows allR ndR names
    mem_all (nd_all _) nc maxSize wholeRows atLeastTwo maximal
  obtain ⟨distinct,antichain⟩ := E.unions hits (exposure M full) rc F
  refine ⟨M,full,p,book,F,rc,by omega,card,?_,maximal,?_,hbook,hcol,empty,no,
    distinct,antichain empty⟩
  · have split := split_book cols book
    have count : cols.length = (H M).length := (all_cols M).2.2
    simp only [Nat.add_zero,rc] at hsize
    change q ≤ (left cols book).length + (used cols book).length + (p+2) * (d-(p+2))
    omega
  · intro u v uv
    have lbl : 0 < q - (S M).length := by omega
    have bound := used_bound E allR ndC ⟨0,lbl⟩ maximal.1 u v uv
    rw [card] at bound
    exact bound

end
end Reduction
end Diagonal.BlockSystem
