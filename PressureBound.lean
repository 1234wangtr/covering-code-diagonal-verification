import Master
import Mathlib.Algebra.Order.Floor.Semiring

namespace Diagonal.Tilt

/-- Convert the pressure bound to the integer count at row length d+p+2. -/
theorem pressure_bound {N p d : ℕ} (hN : 0 < N)
    (h : pressure N (2^(p+1)) (d+(p+2)) ≤ 1000) :
    N^2 * (d+1) ≤ ⌈4 * Real.exp 2000⌉₊ * 4^d := by
  have hm : 0 < ((d+(p+2) : ℕ) : ℝ) := by positivity
  have he : (N : ℝ)^2 * ((d+(p+2) : ℕ) : ℝ) ≤ 4 * Real.exp 2000 * 4^d := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hm.ne', Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    unfold pressure at h
    rw [Nat.cast_pow, Real.log_pow, Real.log_sqrt hm.le, Real.log_pow] at h
    push_cast at h ⊢
    linarith only [h]
  have hh : (N : ℝ)^2 * ((d:ℝ)+1) ≤ (⌈4 * Real.exp 2000⌉₊ : ℝ) * 4^d := by
    apply le_trans _ (he.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact_mod_cast (by omega : d+1 ≤ d+(p+2))
  exact_mod_cast hh

end Diagonal.Tilt
