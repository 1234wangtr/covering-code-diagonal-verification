import Packing
import Shortened

/-! Explicit pointwise inequalities and a uniform additive error bound. -/
namespace Diagonal

noncomputable def diagonalLoss : ℝ :=
  loss (L (10^30 * (packingConstant+1) : ℕ) / 2)

noncomputable def shorterLoss : ℝ := loss (L (10^44:ℕ) / 4) / E

theorem K_lower (q : ℕ) (hq : 2 ≤ q) :
    target q - diagonalLoss ≤ (K q q : ℝ) - q :=
  K_diagonal_lower packing q hq

/-- One constant for all alphabets and all applicable shorter lengths. -/
theorem second_order :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
      |(K q q : ℝ) - q - target q| ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → n < q → target q / E - C ≤ (K q n : ℝ) - q := by
  let C := max 6 (max diagonalLoss shorterLoss)
  have c6 : 6 ≤ C := le_max_left _ _
  have c1 : diagonalLoss ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c2 : shorterLoss ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, by linarith only [c6], ?_⟩
  intro q hq
  constructor
  · rw [abs_le]
    constructor
    · linarith only [c1, K_lower q hq]
    · linarith only [c6, K_upper q hq]
  · intro n hn hlt
    exact (sub_le_sub_left c2 _).trans (K_shortened q n hn hlt)

end Diagonal
#print axioms Diagonal.second_order
