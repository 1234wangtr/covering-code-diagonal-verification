import ToAlignment
import SignJensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Encoding the partitions by one sign for the two distinguished blocks
and an independent sign for each represented cell. -/
namespace Diagonal.BlockSystem.Layout
noncomputable section
open Classical Alignment
variable {X C B G : Type} {D : BlockSystem X C B} {p : ℕ} (F : D.Layout p G)
    (rows : Domain X)

def restricted (cols : List G) (nd : cols.Nodup) : D.Layout p (Fin cols.length) where
  book := F.book
  col i := F.col (cols.get i)
  inj := fun _ _ h => nd.get_inj_iff.mp (F.inj h)
  fresh i := F.fresh (cols.get i)
  pick i := F.pick (cols.get i)
  pickInj i := F.pickInj (cols.get i)
  reps i := F.reps (cols.get i)
  size i := F.size (cols.get i)
  nd i := F.nd (cols.get i)
  other i := F.other (cols.get i)
  ready i := F.ready (cols.get i)

abbrev Signs (k : ℕ) := Option (Fin k) → Bool

def chooseSigns (g : G) (s : Signs p) : F.Choice where
  idx := g
  side := s none
  sel b := decide (∃ j, F.label g j = b ∧ s (some j) = true)
  extra _ := False
  supported := by
    intro b h
    obtain ⟨j,rfl,_⟩ := of_decide_eq_true h
    exact F.label_in g j
  allowed := fun _ h => h.elim

theorem sel_label (g : G) (s : Signs p) (i : Fin p) :
    (F.chooseSigns g s).sel (F.label g i) = s (some i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [chooseSigns,decide_eq_true_eq]
  exact ⟨fun ⟨j,h,t⟩ => F.label_injective g h ▸ t,fun t => ⟨i,rfl,t⟩⟩

theorem label_onto {g : G} {b : B} (hb : b ∈ F.reps g) : ∃ i, F.label g i = b := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨Fin.cast (F.size g) j, by simp [label]⟩

theorem sign_weight (g : G) (s : Signs p) :
    (F.chooseSigns g s).weight =
      (Finset.univ.filter (fun i : Fin p => s (some i) = true)).card := by
  let L := (F.chooseSigns g s).chosen
  have nd : L.Nodup := (F.nd g).filter _
  have e : L.toFinset = (Finset.univ.filter (fun i : Fin p => s (some i) = true)).image
      (F.label g) := by
    ext b
    simp only [List.mem_toFinset, L, Choice.chosen, List.mem_filter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb,h⟩
      obtain ⟨i,rfl⟩ := F.label_onto (g := g) hb
      exact ⟨i,(F.sel_label g s i).symm.trans h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨F.label_in g i,(F.sel_label g s i).trans h⟩
  change L.length = _
  rw [← List.toFinset_card_of_nodup nd,e,Finset.card_image_of_injective _ (F.label_injective g)]

def encode (g : G) (s : Signs p) (x : X) := decide ((F.chooseSigns g s).carrier x)

theorem encode_true (g : G) (s : Signs p) (x : X) :
    F.encode g s x = true ↔ (F.chooseSigns g s).carrier x := by simp [encode]

theorem read_cell (g : G) (j : Fin p) (x : X) (h : (F.system rows).cell g j x)
    (s : Signs p) : F.encode g s x = s (some j) := by
  change D.mem (F.col g) (F.label g j) x at h
  apply Bool.eq_iff_iff.mpr
  rw [encode_true]
  constructor
  · rintro (hd | ⟨b,sel,hb⟩ | hf)
    · have eq : F.pick g (s none) = F.label g j := D.unique hd h
      exact (F.other g (s none) (eq.symm ▸ F.label_in g j)).elim
    · have eq := D.unique hb h
      subst b
      exact (F.sel_label g s j).symm.trans sel
    · exact False.elim hf
  · intro hs
    exact Or.inr (Or.inl ⟨F.label g j,(F.sel_label g s j).trans hs,h⟩)

theorem read_side (g : G) (t : Bool) (x : X) (h : D.mem (F.col g) (F.pick g t) x)
    (s : Signs p) : F.encode g s x = true ↔ s none = t := by
  rw [encode_true]
  constructor
  · rintro (hd | ⟨b,sel,hb⟩ | hf)
    · exact F.pickInj g (D.unique hd h)
    · have hm : b ∈ F.reps g := (F.chooseSigns g s).supported b sel
      exact (F.other g t (D.unique hb h ▸ hm)).elim
    · exact False.elim hf
  · rintro rfl
    exact Or.inl h

theorem outside (empty : ∀ i x, ¬ F.rest i x) (g : G) (x : X)
    (hn : ¬ (F.system rows).region g x) : ∃ t, D.mem (F.col g) (F.pick g t) x := by
  apply Classical.byContradiction
  intro h
  apply empty g x
  refine ⟨fun t ht => h ⟨t,ht⟩, ?_⟩
  intro b hb hx
  obtain ⟨i,rfl⟩ := F.label_onto hb
  exact hn ⟨i,hx⟩

theorem off (empty : ∀ i x, ¬ F.rest i x) (g : G) (x : X)
    (hn : ¬ (F.system rows).region g x) (s : Signs p) :
    F.encode g s x = s none ↔ F.encode g (fun _ => true) x = true := by
  obtain ⟨t,ht⟩ := F.outside rows empty g x hn
  have r := F.read_side g t x ht s
  rw [F.read_side g t x ht]
  cases t <;> cases u : s none <;> simp_all

theorem reads (empty : ∀ i x, ¬ F.rest i x) :
    SignGap.ReadsCells F.encode (F.system rows).cell := by
  refine ⟨F.read_cell rows,?_⟩
  intro g i x hn s
  by_cases hm : (F.system rows).region g x
  · obtain ⟨j,hj⟩ := hm
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [F.read_cell rows g j x hj, F.read_cell rows g j x hj]
    simp [SignGap.toggle,ne]
  obtain ⟨t,ht⟩ := F.outside rows empty g x hm
  apply Bool.eq_iff_iff.mpr
  rw [F.read_side g t x ht, F.read_side g t x ht]
  simp [SignGap.toggle]

theorem signs_inj :
    Function.Injective (fun u : G × Signs p => F.chooseSigns u.1 u.2) := by
  rintro ⟨g,s⟩ ⟨g',s'⟩ he
  change F.chooseSigns g s = F.chooseSigns g' s' at he
  have hg : g = g' := congrArg Choice.idx he
  subst g'
  have hs : s = s' := by
    funext j
    cases j with
    | none => exact congrArg Choice.side he
    | some i =>
      rw [← F.sel_label g s i, ← F.sel_label g s' i, he]
  rw [hs]

theorem encoded_inj (no : D.NoRainbow (p+2)) :
    Function.Injective (fun u : G × Signs p => F.encode u.1 u.2) := by
  intro u v h
  apply F.signs_inj
  apply Choice.distinct _ no
  intro x
  rw [← F.encode_true,← F.encode_true]
  exact iff_of_eq (congrArg (fun (f : X → Bool) => f x = true) h)

theorem encoded_ac (no : D.NoRainbow (p+2)) (empty : ∀ i x, ¬ F.rest i x)
    (u v : G × Signs p)
    (eq : (Finset.univ.filter (fun i : Fin p => u.2 (some i) = true)).card =
      (Finset.univ.filter (fun i : Fin p => v.2 (some i) = true)).card)
    (inc : ∀ x, F.encode u.1 u.2 x ≤ F.encode v.1 v.2 x) : u = v := by
  apply F.signs_inj
  apply Choice.antichain _ no empty
  · rw [sign_weight,sign_weight,eq]
  intro x
  rw [← F.encode_true,← F.encode_true]
  intro hx
  exact le_antisymm (by simp) (hx ▸ inc x)

end
end Diagonal.BlockSystem.Layout
#print axioms Diagonal.BlockSystem.Layout.encoded_ac
