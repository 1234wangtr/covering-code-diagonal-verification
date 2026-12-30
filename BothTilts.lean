import FirstTilt
import SignTilt
import Combine
import Selection

namespace Diagonal.Tilt
open Finset Alignment Classical
noncomputable section
variable {L X G : Type} [Fintype L] [Fintype X] [Fintype G]
    [DecidableEq L] [DecidableEq X] [Nonempty G]

/-- Both tilt estimates use the same selected points and the same
    residual. The second tilt freezes the selected supports as well. -/
theorem both (S : Alignment.System L X G) (enc : G → (Option L → Bool) → X → Bool)
    (read : SignGap.ReadsCells enc S.cell)
    (side : ∀ g x, ¬ S.region g x → ∀ τ, enc g τ x = τ none ↔ enc g (fun _ => true) x = true)
    (inj : Function.Injective (Function.uncurry enc))
    (C : G → L → X → Prop) (cells : SignGap.Aligned S.cell C)
    (f : X → ℝ) (w u : L → X → ℝ) (Λ : ℝ) (off : Finset L) (H : Finset X) (J : Finset L)
    (hf : ∀ x, f x = (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G)
    (hw : ∀ i x, w i x = SignGap.frequency C i x)
    (hl : 0 ≤ Λ)
    (hL : (∑ x, f x ^ 2) - Fintype.card L = Λ-2)
    (cubic : ∑ x, f x ^ 2 * (1 - f x) ≤ (off.card:ℝ) + 103*Λ)
    (sel : Selection.Result w off H Λ u J)
    (ρ : G × (Option L → Bool) → ℤ) (b : G → ℕ)
    (small : ∀ g τ, (ρ (g,τ)).natAbs ≤ b g)
    (ac : ∀ p q, ρ p = ρ q → (∀ i, enc p.1 p.2 i ≤ enc q.1 q.2 i) →
      (∀ i ∈ H, enc p.1 p.2 i = enc q.1 q.2 i) → p = q)
    (hb : av (fun g => (b g:ℝ)) ≤ (off.card:ℝ) + 68*Λ)
    (hm : 0 < Fintype.card X) :
    pressure (Fintype.card G) (Fintype.card (Option L → Bool)) (Fintype.card X) ≤ 1000 := by
  let free := univ \ (H ∪ J.biUnion (fun i => Selection.supp (u i)))
  have large : Fintype.card X ≤ 4*free.card := sel.outside
  have af (p q) (he : ρ p = ρ q) (le : ∀ i, enc p.1 p.2 i ≤ enc q.1 q.2 i)
      (eq : ∀ i, i ∉ free → enc p.1 p.2 i = enc q.1 q.2 i) : p = q :=
    ac p q he le (fun i hi => eq i (by simp [free,hi]))
  have hu : SignGap.Restricted J C u := by
    intro i _ x
    rw [← hw]
    rcases sel.top x with hz | ⟨j,_,hj⟩
    · exact Or.inl (hz i).2
    · rw [hj]; split <;> simp
  have sep : SignGap.SupportsApart J u := by
    intro i _ k _ ne x
    by_cases h : u i x = 0
    · exact Or.inl h
    right
    by_contra he
    exact Finset.disjoint_left.mp (sel.disjoint i k ne)
      (show x ∈ Selection.supp (u i) by simp [Selection.supp,h]) (by simp [Selection.supp,he])
  have smallU (i) (hi : i ∈ J) (x) : |u i x| ≤ 1/2 := by
    rw [abs_of_nonneg (sel.range i x).1]
    exact sel.coeff i hi x
  have dev : ∑ i ∈ J, |SignGap.variance u i - 1| ≤ 26*Λ :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun _ _ _ => abs_nonneg _)) sel.deviation
  have hfree (i) (hi : i ∈ J) (x) (hx : x ∈ free) : u i x = 0 := by
    by_contra ne
    exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_biUnion.mpr
      ⟨i,hi,by simp [Selection.supp,ne]⟩))
  have second := SignGap.second_pressure read cells J u hu sep smallU
    (fun i hi => (sel.norm i hi).1) (fun i hi => (sel.norm i hi).2)
    hl sel.number dev free hfree inj ρ b small af hm large
  refine combine (by positivity) cubic (by unfold av; positivity) hb ?_ second
  intro t ht hth
  have h := first_pressure S enc f read.inside side hf ht.le hth hl hL free inj ρ b small af hm large
  linarith only [h]

end
end Diagonal.Tilt
#print axioms Diagonal.Tilt.both
