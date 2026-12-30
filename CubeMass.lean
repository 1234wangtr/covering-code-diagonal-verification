import Boundary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Tilted cube laws. A subset of coordinates can be frozen arbitrarily;
    only the log odds on the free coordinates enter the estimate. -/
namespace Diagonal.Boundary
open Finset
noncomputable section
variable {X : Type} [DecidableEq X]

def toggle (i : X) (x : X → Bool) (j : X) := if j = i then !(x j) else x j

omit [DecidableEq X] in
private def fiberOrder (S : Finset X) : PartialOrder (X → Bool) where
  le x y := (∀ i, x i ≤ y i) ∧ ∀ i, i ∉ S → x i = y i
  lt x y := ((∀ i, x i ≤ y i) ∧ ∀ i, i ∉ S → x i = y i) ∧
    ¬((∀ i, y i ≤ x i) ∧ ∀ i, i ∉ S → y i = x i)
  le_refl x := ⟨fun _ => le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨fun i => (h.1 i).trans (g.1 i),
    fun i hi => (h.2 i hi).trans (g.2 i hi)⟩
  le_antisymm _ _ h g := funext fun i => le_antisymm (h.1 i) (g.1 i)

private theorem toggle_involutive (i : X) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [toggle,h]

variable [Fintype X]

/-- Weighted sum over a family on the sign cube. Equal residuals need
    form an antichain only inside each fiber of the frozen coordinates. -/
theorem cube_mass (S : Finset X) (Φ : (X → Bool) → ℝ) (a : X → ℝ)
    (bounds : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (odds : ∀ i ∈ S, ∀ x, x i = false → Φ (toggle i x) = Φ x + a i)
    (A : (X → Bool) → Prop) [DecidablePred A] (r : (X → Bool) → ℤ)
    (m : ℕ) (bounded : ∀ x, A x → (r x).natAbs < m)
    (ac : ∀ x y, A x → A y → r x = r y → (∀ i, x i ≤ y i) →
      (∀ i, i ∉ S → x i = y i) → x = y) :
    Real.exp (-1) * Real.sqrt (S.card : ℝ) *
      (∑ x, Real.exp (Φ x) * (if A x then penalty (r x).natAbs else 0)) ≤
      8 * ∑ x, Real.exp (Φ x) := by
  letI : PartialOrder (X → Bool) := fiberOrder S
  letI : LE (X → Bool) := (fiberOrder S).toLE
  letI : LT (X → Bool) := (fiberOrder S).toLT
  let Z := ∑ x, Real.exp (Φ x)
  have hz : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  let w := fun x => Real.exp (Φ x) / Z
  let f (i : S) := Function.Involutive.toPerm (toggle i.val) (toggle_involutive i.val)
  let g (i : S) (x : X → Bool) : ℝ := if x i.val then Real.exp (-a i.val) else -1
  have bal (i : S) (x : X → Bool) (hx : x i.val = false) :
      w (toggle i.val x) * g i (toggle i.val x) = -(w x * g i x) := by
    have hf : toggle i.val x i.val = true := by simp [toggle,hx]
    simp only [w,g,odds i i.property x hx, hf,hx, Bool.false_eq_true, if_false, if_true,
      Real.exp_add, Real.exp_neg]
    field_simp
  let law : Law (X → Bool) S (Real.exp (-1)) := {
    w := w
    nonneg := fun x => (div_pos (Real.exp_pos _) hz).le
    normalized := by unfold w; rw [← sum_div]; exact div_self hz.ne'
    flip := f
    score := g
    bound := by
      intro i x
      unfold g
      split
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (bounds i i.property).1
      · norm_num
    balance := by
      intro i x
      change w (toggle i.val x) * g i (toggle i.val x) = _
      cases h : x i.val with
      | false => exact bal i x h
      | true =>
        have t := bal i (toggle i.val x) (by simp [toggle,h])
        rw [toggle_involutive i.val x] at t
        rw [t, neg_neg]
    separate := by
      intro i j ne x
      change g j (toggle i.val x) = _
      have hn : j.val ≠ i.val := fun he => ne (Subtype.ext he.symm)
      simp [g,toggle,hn]
    order := by
      intro i x
      have same (j) (hj : j ∉ S) : toggle i.val x j = x j :=
        if_neg (show j ≠ i.val from fun e => hj (e.symm ▸ i.property))
      have diff : toggle i.val x ≠ x := by
        intro h
        have eq := congrFun h i.val
        cases he : x i.val <;> simp [toggle,he] at eq
      cases h : x i.val with
      | true =>
        left
        constructor
        · change toggle i.val x < x
          apply lt_of_le_of_ne _ diff
          refine ⟨?_,same⟩
          intro j
          by_cases e : j = i.val <;> simp [toggle,e,h]
        · simp only [g,h,if_true]
          exact Real.exp_le_exp.mpr (neg_le_neg (bounds i i.property).2)
      | false =>
        right
        constructor
        · change x < toggle i.val x
          apply lt_of_le_of_ne _ (Ne.symm diff)
          refine ⟨?_,fun j hj => (same j hj).symm⟩
          intro j
          by_cases e : j = i.val <;> simp [toggle,e,h]
        · simp only [g,h,Bool.false_eq_true,if_false, neg_le_neg_iff]
          exact Real.exp_le_one_iff.mpr (by norm_num) }
  have h := weighted_mass law (Real.exp_pos _) A r m bounded (by
    intro x y hx hy e lt
    have eq := ac x y hx hy e lt.1.1 lt.1.2
    subst y
    exact lt.2 lt.1)
  change Real.exp (-1) * Real.sqrt (Fintype.card S) *
    (∑ x, Real.exp (Φ x) / Z * (if A x then penalty (r x).natAbs else 0)) ≤ 8 at h
  simp only [Fintype.card_coe, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc] at h
  exact (div_le_iff₀ hz).mp h

end
end Diagonal.Boundary
#print axioms Diagonal.Boundary.cube_mass
