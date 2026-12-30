import SignMGF

/-! Total second tilt. Disjoint support lets us add variance proxies
inside one bounded-differences estimate on the full sign cube. -/
namespace Diagonal.SignGap
noncomputable section
open Real Finset

variable {X J : Type} [Fintype X] [DecidableEq X]

def SupportsApart (I : Finset J) (u : J → X → ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, u i x = 0 ∨ u j x = 0

def total (I : Finset J) (u : J → X → ℝ) (ε : X → Bool) : ℝ :=
  ∑ i ∈ I, |∑ x, u i x * sign (ε x)|

def variance (u : J → X → ℝ) (i : J) : ℝ := ∑ x, u i x ^ 2

def cost (I : Finset J) (u : J → X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ I, |u i x|

theorem mean_sum (I : Finset J) (f : J → (X → Bool) → ℝ) :
    mean (fun ε => ∑ i ∈ I, f i ε) = ∑ i ∈ I, mean (f i) := by
  simp only [mean,div_eq_mul_inv]
  rw [Finset.sum_comm,Finset.sum_mul]

theorem mean_total (I : Finset J) (u : J → X → ℝ) :
    mean (total I u) = ∑ i ∈ I, mean (fun ε => |∑ x, u i x * sign (ε x)|) :=
  mean_sum I (fun i ε => |∑ x, u i x * sign (ε x)|)

theorem mean_total_gap (I : Finset J) (u : J → X → ℝ)
    (small : ∀ i ∈ I, ∀ x, |u i x| ≤ 1/2)
    (lo : ∀ i ∈ I, 9/10 ≤ variance u i) (hi : ∀ i ∈ I, variance u i ≤ 11/10) :
    mean (total I u) ≤ ∑ i ∈ I, (Real.sqrt (variance u i) - 1/4096) := by
  rw [mean_total]
  exact Finset.sum_le_sum (fun i h => sign_gap (u i) (small i h) (lo i h) (hi i h))

omit [Fintype X] [DecidableEq X] in
theorem cost_sq (I : Finset J) (u : J → X → ℝ) (sep : SupportsApart I u) (x : X) :
    cost I u x ^ 2 = ∑ i ∈ I, u i x ^ 2 := by
  unfold cost
  by_cases ex : ∃ i ∈ I, u i x ≠ 0
  · obtain ⟨i,hi,ne⟩ := ex
    have z (j) (hj : j ∈ I) (ji : j ≠ i) : u j x = 0 :=
      (sep j hj i hi ji x).resolve_right ne
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj ji => by simp [z j hj ji]),
      Finset.sum_eq_single_of_mem i hi (fun j hj ji => by simp [z j hj ji]),sq_abs]
  · have z (i) (hi : i ∈ I) : u i x = 0 := by
      by_contra ne
      exact ex ⟨i,hi,ne⟩
    rw [Finset.sum_eq_zero (fun i hi => by simp [z i hi]),
      Finset.sum_eq_zero (fun i hi => by simp [z i hi])]
    norm_num

omit [DecidableEq X] in
theorem cost_total (I : Finset J) (u : J → X → ℝ) (sep : SupportsApart I u) :
    (∑ x, cost I u x ^ 2) = ∑ i ∈ I, variance u i := by
  simp only [cost_sq I u sep,variance]
  rw [Finset.sum_comm]

theorem total_osc (I : Finset J) (u : J → X → ℝ) :
    Osc univ (total I u) (cost I u) := by
  intro x hx ε
  unfold total cost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ I).trans
  exact Finset.sum_le_sum (fun i _ => abs_dot_osc (u i) univ x hx ε)

/-- The single concentration estimate for the sum requires only
coordinate-wise disjointness. No product law for these summands is assumed. -/
theorem total_mgf (I : Finset J) (u : J → X → ℝ) (sep : SupportsApart I u) (θ : ℝ) :
    mean (fun ε => exp (θ * (total I u ε - mean (total I u)))) ≤
      exp (θ^2 * (∑ i ∈ I, variance u i) / 2) := by
  have dep : Depends univ (total I u) := fun _ _ eq =>
    congrArg (total I u) (funext (fun x => eq x (mem_univ _)))
  rw [← cost_total I u sep]
  exact bounded_mgf univ (total I u) (cost I u) θ dep (total_osc I u)

theorem log_total_mgf (I : Finset J) (u : J → X → ℝ) (sep : SupportsApart I u) (θ : ℝ) :
    Real.log (mean (fun ε => exp (θ * total I u ε))) ≤
      θ * mean (total I u) + θ^2 * (∑ i ∈ I, variance u i) / 2 :=
  log_mgf_of_centered (f := total I u) (total_mgf I u sep θ)

/-- Second-tilt bound including the linear gap for every selected index. -/
theorem log_total_gap (I : Finset J) (u : J → X → ℝ) (sep : SupportsApart I u)
    (small : ∀ i ∈ I, ∀ x, |u i x| ≤ 1/2)
    (lo : ∀ i ∈ I, 9/10 ≤ variance u i) (hi : ∀ i ∈ I, variance u i ≤ 11/10)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.log (mean (fun ε => exp (θ * total I u ε))) ≤
      θ * (∑ i ∈ I, (Real.sqrt (variance u i) - 1/4096)) +
      θ^2 * (∑ i ∈ I, variance u i) / 2 :=
  (log_total_mgf I u sep θ).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mean_total_gap I u small lo hi) hθ) le_rfl)

end
end Diagonal.SignGap
