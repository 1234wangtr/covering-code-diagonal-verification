import ShortMatch
import PairEncoding
import Asymptotics
import LayoutCount

namespace Diagonal

set_option exponentiation.threshold 600 in
set_option maxRecDepth 4096 in
/-- The reciprocal entropy constant is greater than 1.2326. -/
theorem strict_coefficient : (12326:ℝ) / 10000 < 1 / E := by
  have w : (2:ℝ)^569 < 3^359 := by exact_mod_cast (by decide : (2:ℕ)^569 < 3^359)
  have t := Real.log_lt_log (by positivity) w
  rw [Real.log_pow, Real.log_pow] at t
  push_cast at t
  have lt : 569 / 359 < L 3 := by
    apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
    linarith
  apply (lt_div_iff₀ entropy_bounds.1).2
  unfold E
  linarith

/-- Extending the rows preserves both agreement positions. -/
theorem extend_rows {q m n k : ℕ} (hn : n ≤ k) {A : Fin m → Fin n → Fin q}
    (h : TwoHits q n m A) (hq : 0 < q) :
    ∃ B, TwoHits q k m B := by
  let B (i : Fin m) (j : Fin k) := if h : j.val < n then A i ⟨j.val,h⟩ else ⟨0,hq⟩
  refine ⟨B, ?_⟩
  intro y
  obtain ⟨i,j,l,ne,hj,hl⟩ := h (y ∘ Fin.castLE hn)
  refine ⟨i, Fin.castLE hn j, Fin.castLE hn l, (Fin.castLE_injective hn).ne ne, ?_, ?_⟩
  · simpa only [B, Fin.coe_castLE, dif_pos j.isLt] using hj
  · simpa only [B, Fin.coe_castLE, dif_pos l.isLt] using hl

/-- Uniform explicit bound for all lengths from 2 to q−1. -/
theorem K_shortened
    (q n : ℕ) (hn : 2 ≤ n) (hlt : n < q) :
    target q / E - loss (L (10^44:ℕ) / 4) / E ≤ (K q n : ℝ) - q := by
  obtain ⟨d,he,A,hA⟩ := minimizer q n hn
  obtain ⟨B,hB⟩ := extend_rows (show n ≤ q-1 by omega) hA (by omega)
  have h := ShortMatch.shortened PairCount.encoding (@BlockSystem.survivor_count) PairCount.pair_bound
    (d := d) (by omega : 2 ≤ q-1) (by omega : q = q-1+1) rfl B hB
  rw [he, Nat.cast_add, add_sub_cancel_left]
  exact shortened_inversion (by omega) (by decide : 1 ≤ 10^44) h

end Diagonal

#print axioms Diagonal.strict_coefficient
#print axioms Diagonal.K_shortened
