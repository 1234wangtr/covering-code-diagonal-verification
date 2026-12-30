import Master

/-! Combining the two changes of measure with fixed numerical constants.
The loss from the residual is logarithmic in M and Λ. -/
namespace Diagonal.Tilt

theorem combine {P M Λ V B : ℝ}
    (hm : 0 ≤ M) (hv : V ≤ M + 103*Λ)
    (hb : 0 ≤ B) (hb' : B ≤ M + 68*Λ)
    (first : ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      P ≤ 1 + Real.log 16 + 2 * Real.log (1 + B) -
        (Λ*t^2/3 - 1/4 - 2*t^4*V))
    (second : P ≤ 1 + Real.log 16 + 2 * Real.log (1+B) -
        (M/10^10 - 1000*Λ)) : P ≤ 1000 := by
  have h1 := first (1/10^9) (by norm_num) (by norm_num)
  have h16 : Real.log 16 ≤ 15 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  have h10 : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  have logterm : Real.log (1+B) ≤ (1+M+68*Λ)/10^38 + 342 := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1+B)/10^38 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,h10,hb']
  norm_num at h1 second logterm
  linarith only [h1,second,hm,hv,h16,logterm]

end Diagonal.Tilt
#print axioms Diagonal.Tilt.combine
