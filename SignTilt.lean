import SignJensen
import Master

/-! The second tilt, with a fixed rational tilt parameter and explicit
finite constants in the gain over the global cube law. -/
namespace Diagonal.SignGap
noncomputable section
open Real Finset

variable {X J G L : Type} [Fintype X]

def secondPhi (I : Finset J) (u : J → X → ℝ) (ε : X → Bool) : ℝ :=
  (1/10000) * total I u ε

theorem second_toggle [DecidableEq X] (I : Finset J) (u : J → X → ℝ) (x : X)
    (free : ∀ i ∈ I, u i x = 0) (ε : X → Bool) :
    secondPhi I u (Boundary.toggle x ε) = secondPhi I u ε := by
  unfold secondPhi total
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg abs
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y = x
  · subst y
    simp [free i hi]
  · simp [Boundary.toggle,h]

/-- The log odds on the free coordinates vanish, as required for cube_mass. -/
theorem second_odds [DecidableEq X] (I : Finset J) (u : J → X → ℝ) (S : Finset X)
    (free : ∀ x ∈ S, ∀ i ∈ I, u i x = 0) :
    ∀ x ∈ S, ∀ ε, ε x = false →
      secondPhi I u (Boundary.toggle x ε) = secondPhi I u ε + 0 := by
  intro x hx ε _
  rw [second_toggle I u x (free x hx),add_zero]

private theorem sqrt_error {v : ℝ} (hv : 9/10 ≤ v) :
    Real.sqrt v ≤ v + |v-1| := by
  have sq := Real.sq_sqrt (show 0 ≤ v by linarith)
  linarith only [sq, sq_nonneg (Real.sqrt v - 1), neg_le_abs (v-1), abs_nonneg (v-1)]

private theorem tilt_arithmetic {n M Λ A B T R E : ℝ}
    (hn : 0 ≤ n) (hΛ : 0 ≤ Λ) (hm : M ≤ 2*n + 261*Λ)
    (dev : E ≤ 26*Λ) (sq : R ≤ T + E - n*(1/4096)) (v : T ≤ n*(11/10))
    (low : (1/10000)*T ≤ A)
    (high : B ≤ (1/10000)*R + (1/10000)^2*T/2) :
    M/10^10 - 1000*Λ ≤ A-B := by
  linarith only [hn,hΛ,hm,dev,sq,v,low,high]

/-- The gain follows from the two moment bounds and the total deviation
of the squared norms from one. -/
theorem second_gain (I : Finset J) (u : J → X → ℝ)
    (lo : ∀ i ∈ I, 9/10 ≤ variance u i) (hi : ∀ i ∈ I, variance u i ≤ 11/10)
    {M Λ A B : ℝ} (hΛ : 0 ≤ Λ) (hm : M ≤ 2*(I.card : ℝ) + 261*Λ)
    (dev : (∑ i ∈ I, |variance u i - 1|) ≤ 26*Λ)
    (low : (1/10000)*(∑ i ∈ I, variance u i) ≤ A)
    (high : B ≤ (1/10000)*(∑ i ∈ I, (Real.sqrt (variance u i) - 1/4096)) +
      (1/10000)^2*(∑ i ∈ I, variance u i)/2) :
    M/10^10 - 1000*Λ ≤ A-B := by
  have sq : (∑ i ∈ I, (Real.sqrt (variance u i) - 1/4096)) ≤
      ∑ i ∈ I, (variance u i + |variance u i - 1| - 1/4096) :=
    Finset.sum_le_sum (fun i hi => sub_le_sub_right (sqrt_error (lo i hi)) _)
  have v : (∑ i ∈ I, variance u i) ≤ ∑ _ ∈ I, (11/10 : ℝ) :=
    Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib (fun i => variance u i + |variance u i - 1|),
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at sq
  rw [Finset.sum_const,nsmul_eq_mul] at v
  exact tilt_arithmetic (by positivity) hΛ hm dev sq v low high

variable [DecidableEq X] [Fintype G] [Fintype L] [DecidableEq L]
  {enc : G → (Option L → Bool) → X → Bool} {member : G → L → X → Prop}
  {aligned : G → J → X → Prop}

/-- Partition log moment minus global log moment for the second tilt. -/
theorem second_tilt (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (I : Finset J) (u : J → X → ℝ) (hu : Restricted I aligned u)
    (sep : SupportsApart I u) (small : ∀ i ∈ I, ∀ x, |u i x| ≤ 1/2)
    (lo : ∀ i ∈ I, 9/10 ≤ variance u i) (hi : ∀ i ∈ I, variance u i ≤ 11/10)
    {M Λ : ℝ} (hΛ : 0 ≤ Λ) (hm : M ≤ 2*(I.card : ℝ) + 261*Λ)
    (dev : (∑ i ∈ I, |variance u i - 1|) ≤ 26*Λ) :
    M/10^10 - 1000*Λ ≤
      groupMean (fun g => Real.log (mean (fun τ => exp (secondPhi I u (enc g τ))))) -
      Real.log (mean (fun ε => exp (secondPhi I u ε))) :=
  second_gain I u lo hi hΛ hm dev
    (partition_total_log ok cells I u hu (by norm_num : (0 : ℝ) ≤ 1/10000))
    (log_total_gap I u sep small lo hi (by norm_num : (0 : ℝ) ≤ 1/10000))

/-- Apply the weighted antichain estimate on any sufficiently large set
of coordinates disjoint from the chosen supports. -/
theorem second_pressure [Nonempty G]
    (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (I : Finset J) (u : J → X → ℝ) (hu : Restricted I aligned u)
    (sep : SupportsApart I u) (small : ∀ i ∈ I, ∀ x, |u i x| ≤ 1/2)
    (lo : ∀ i ∈ I, 9/10 ≤ variance u i) (hi : ∀ i ∈ I, variance u i ≤ 11/10)
    {M Λ : ℝ} (hΛ : 0 ≤ Λ) (hm : M ≤ 2*(I.card : ℝ) + 261*Λ)
    (dev : (∑ i ∈ I, |variance u i - 1|) ≤ 26*Λ)
    (S : Finset X) (free : ∀ i ∈ I, ∀ x ∈ S, u i x = 0)
    (inj : Function.Injective (Function.uncurry enc))
    (ρ : G × (Option L → Bool) → ℤ) (b : G → ℕ)
    (bound : ∀ g τ, (ρ (g,τ)).natAbs ≤ b g)
    (ac : ∀ p q, ρ p = ρ q →
      (∀ x, enc p.1 p.2 x ≤ enc q.1 q.2 x) →
      (∀ x, x ∉ S → enc p.1 p.2 x = enc q.1 q.2 x) → p = q)
    (pos : 0 < Fintype.card X) (large : Fintype.card X ≤ 4*S.card) :
    Tilt.pressure (Fintype.card G) (Fintype.card (Option L → Bool)) (Fintype.card X) ≤
      1 + Real.log 16 + 2 * Real.log (1 + Tilt.av (fun g => (b g : ℝ))) -
        (M/10^10 - 1000*Λ) := by
  have odds := second_odds I u S (fun x hx i hi => free i hi x hx)
  have upper := Tilt.master S (secondPhi I u) (fun _ => 0) (by simp) odds
    (Function.uncurry enc) inj ρ b bound ac pos large
  have gap : M/10^10 - 1000*Λ ≤
      Tilt.av (fun g => Real.log (Tilt.av (fun τ => exp (secondPhi I u (enc g τ))))) -
      Real.log (Tilt.av (fun ε => exp (secondPhi I u ε))) :=
    second_tilt ok cells I u hu sep small lo hi hΛ hm dev
  simp only [Function.uncurry] at upper
  linarith only [upper,gap]

end
end Diagonal.SignGap
