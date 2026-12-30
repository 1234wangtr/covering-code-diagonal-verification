import SignGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Diagonal.LogCosh
open Real Set
noncomputable section

/-- The scalar cumulant of a symmetric sign. -/
def h (x : ℝ) := Real.log (Real.cosh x)
def beta (t : ℝ) := t * Real.tanh t - h t

theorem h_nonneg (x : ℝ) : 0 ≤ h x := Real.log_nonneg (Real.one_le_cosh x)

theorem h_deriv (x : ℝ) : HasDerivAt h (Real.tanh x) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

theorem tanh_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hx := (Real.cosh_pos x).ne'
  have eq : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have e : 1 - Real.tanh x ^ 2 =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [e, eq]
  exact (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hx

private theorem mvt {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x, HasDerivAt f (f' x) x) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f b - f a = (b-a) * f' c := by
  rcases hab.eq_or_lt with eq | lt
  · subst b
    exact ⟨a, le_rfl, le_rfl, by simp⟩
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨c, hmem, he⟩ := exists_hasDerivAt_eq_slope f f' lt hc.continuousOn (fun x _ => hd x)
  exact ⟨c, hmem.1.le, hmem.2.le, by rw [mul_comm]; exact ((eq_div_iff (sub_pos.mpr lt).ne').mp he).symm⟩

theorem tanh_delta {a b : ℝ} (h : a ≤ b) :
    0 ≤ Real.tanh b - Real.tanh a ∧ Real.tanh b - Real.tanh a ≤ b-a := by
  obtain ⟨c, _, _, hc⟩ := mvt h tanh_deriv
  have he : 0 ≤ 1 - Real.tanh c ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, sub_nonneg]
    apply (div_le_iff₀ (pow_pos (Real.cosh_pos c) 2)).mpr
    linarith [Real.cosh_sq_sub_sinh_sq c]
  rw [hc]
  exact ⟨mul_nonneg (sub_nonneg.mpr h) he,
    mul_le_of_le_one_right (sub_nonneg.mpr h) (by linarith [sq_nonneg (Real.tanh c)])⟩

theorem tanh_range {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x ∧ Real.tanh x ≤ x := by
  simpa only [Real.tanh_zero, sub_zero] using tanh_delta hx

/-- Global supporting line, including arguments to the left of the contact point. -/
theorem support (t z : ℝ) : h t + Real.tanh t * (z-t) ≤ h z := by
  rcases le_total t z with ht | ht
  · obtain ⟨c, hc, _, e⟩ := mvt ht h_deriv
    have hpos := mul_nonneg (sub_nonneg.mpr ht) (tanh_delta hc).1
    nlinarith
  · obtain ⟨c, _, hc, e⟩ := mvt ht h_deriv
    have hpos := mul_nonneg (sub_nonneg.mpr ht) (tanh_delta hc).1
    nlinarith

private theorem beta_deriv (x : ℝ) :
    HasDerivAt beta (x * (1 - Real.tanh x ^ 2)) x := by
  have hd := ((hasDerivAt_id' x).mul (tanh_deriv x)).sub (h_deriv x)
  simpa only [one_mul, add_sub_cancel_left] using hd

private theorem beta_quad (a x : ℝ) :
    HasDerivAt (fun z => beta z - a * z^2)
      (x * (1 - Real.tanh x ^ 2) - a * (2*x)) x := by
  have hd := (beta_deriv x).sub (((hasDerivAt_id' x).pow 2).const_mul a)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hd

theorem beta_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t^2 / 3 ≤ beta t ∧ beta t ≤ t^2 / 2 ∧ t^2 / 2 ≤ 1/8 := by
  have h0 : beta 0 = 0 := by simp [beta, h]
  constructor
  · obtain ⟨c, hc, hc', he⟩ := mvt ht (beta_quad (1/3))
    obtain ⟨h1, h2⟩ := tanh_range hc
    have h3 : 0 ≤ 1 - Real.tanh c ^ 2 - 2/3 := by
      nlinarith [mul_nonneg h1 (show 0 ≤ 1/2 - Real.tanh c by linarith)]
    have h4 := mul_nonneg ht (mul_nonneg hc h3)
    rw [h0] at he
    nlinarith
  · obtain ⟨c, hc, _, he⟩ := mvt ht (beta_quad (1/2))
    have h4 := mul_nonneg ht (mul_nonneg hc (sq_nonneg (Real.tanh c)))
    rw [h0] at he
    constructor <;> nlinarith

private def gap (u t : ℝ) := h (t*u) - u^2 * h t
private def gap' (u t : ℝ) := Real.tanh (t*u) * u - u^2 * Real.tanh t

private theorem gap_deriv (u t : ℝ) : HasDerivAt (gap u) (gap' u t) t := by
  have hu : HasDerivAt (fun x : ℝ => x*u) u t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const u
  exact ((h_deriv (t*u)).comp t hu).sub ((h_deriv t).const_mul (u^2))

private theorem gap_deriv' (u t : ℝ) :
    HasDerivAt (gap' u) (u^2 * (Real.tanh t ^ 2 - Real.tanh (t*u) ^ 2)) t := by
  have hu : HasDerivAt (fun x : ℝ => x*u) u t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const u
  have hd := (((tanh_deriv (t*u)).comp t hu).mul_const u).sub
    ((tanh_deriv t).const_mul (u^2))
  rw [show u^2 * (Real.tanh t ^ 2 - Real.tanh (t*u) ^ 2) =
      (1 - Real.tanh (t*u) ^ 2) * u * u - u^2 * (1 - Real.tanh t ^ 2) by ring]
  exact hd

private theorem slope_gap {u c t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ t) :
    0 ≤ Real.tanh c ^ 2 - Real.tanh (c*u) ^ 2 ∧
    Real.tanh c ^ 2 - Real.tanh (c*u) ^ 2 ≤ 2 * t^2 * (1-u) := by
  have hcu := mul_le_of_le_one_right hc hu'
  obtain ⟨h1,h2⟩ := tanh_delta hcu
  obtain ⟨h3,h4⟩ := tanh_range (mul_nonneg hc hu)
  obtain ⟨h5,h6⟩ := tanh_range hc
  rw [sq_sub_sq]
  have sum : Real.tanh c + Real.tanh (c*u) ≤ 2*t := by linarith
  have diff : Real.tanh c - Real.tanh (c*u) ≤ t * (1-u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hu')]
  constructor
  · exact mul_nonneg (add_nonneg h5 h3) h1
  · have hm := mul_le_mul sum diff h1 (by linarith)
    nlinarith

/-- The quadratic approximation agrees exactly for both endpoint weights.
Two mean value steps preserve the additional factor 1-u. -/
theorem error_bound {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |h (t*u) - u^2 * h t| ≤ 2 * t^4 * u^2 * (1-u) := by
  obtain ⟨c, hc, hc', he⟩ := mvt ht (gap_deriv u)
  obtain ⟨d, hd, hd', he'⟩ := mvt hc (gap_deriv' u)
  have hg : gap u 0 = 0 := by simp [gap, h]
  have hg' : gap' u 0 = 0 := by simp [gap']
  rw [hg, sub_zero, sub_zero] at he
  rw [hg', sub_zero, sub_zero] at he'
  obtain ⟨hn, hb⟩ := slope_gap hu hu' hd (le_trans hd' hc')
  have hsq := sq_nonneg u
  change |gap u t| ≤ _
  rw [he, he', abs_of_nonneg (mul_nonneg ht (mul_nonneg hc (mul_nonneg hsq hn)))]
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul hc' (mul_le_mul_of_nonneg_left hb hsq) (mul_nonneg hsq hn) ht) ht
  exact le_trans bound (le_of_eq (by ring))

open Diagonal.SignGap

/-- Uniform sign average, proved by pairing vectors across one flipped bit. -/
theorem exp_sum {Z : Type} [Fintype Z] [DecidableEq Z] (u : Z → ℝ) (s : Finset Z) :
    mean (fun ε => Real.exp (dot u s ε)) = Real.exp (∑ i ∈ s, h (u i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [dot, Finset.sum_empty, mean_const]
  | @insert x s hx ih =>
    have eq (t : ℝ) :
        Real.exp (t + u x) + Real.exp (t - u x) = 2 * (Real.cosh (u x) * Real.exp t) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    rw [mean_insert u hx Real.exp (fun t => Real.cosh (u x) * Real.exp t) eq,
      mean_mul, ih, Finset.sum_insert hx, Real.exp_add, h, Real.exp_log (Real.cosh_pos _)]

/-- Logarithm of the moment generating function for the full sign cube. -/
theorem log_mean_exp {Z : Type} [Fintype Z] [DecidableEq Z] (u : Z → ℝ) :
    Real.log (mean (fun ε : Z → Bool =>
      Real.exp (∑ i, u i * sign (ε i)))) = ∑ i, h (u i) := by
  change Real.log (mean (fun ε => Real.exp (dot u Finset.univ ε))) = _
  rw [exp_sum, Real.log_exp]

/-- The upper estimate for the fair-sign log moment generating function. -/
theorem fair_sum {X : Type*} (xs : Finset X) (f : X → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑ x ∈ xs, h (t * f x)) ≤ (∑ x ∈ xs, f x ^ 2) * h t +
      2 * t^4 * (∑ x ∈ xs, f x ^ 2 * (1 - f x)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have e := (abs_le.mp (error_bound ht (hf x hx).1 (hf x hx).2)).2
  linarith only [e]

/-- Supporting lines summed over the cells of a single partition. -/
theorem cell_sum {C : Type*} (cs : Finset C) (a : C → ℝ) (t : ℝ) :
    (cs.card : ℝ) * h t + t * Real.tanh t * ((∑ c ∈ cs, a c) - cs.card) ≤
      ∑ c ∈ cs, h (t*a c) := by
  have hl := Finset.sum_le_sum (s := cs) (fun c _ => support t (t*a c))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hl
  linarith only [hl]

theorem beta_gain {t L : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hl : 0 ≤ L) :
    L*t^2 / 3 - 1/4 ≤ (L-2) * beta t := by
  obtain ⟨lo, hi, hi'⟩ := beta_bounds ht ht'
  linarith only [mul_le_mul_of_nonneg_left lo hl, hi, hi']

/-- The analytic part of the first tilt for any finite law on partitions.
Here a g c is f(C), and the moment identity supplies T. -/
theorem first_tilt {X G C : Type*} (xs : Finset X) (gs : Finset G) (cs : Finset C)
    (f : X → ℝ) (w : G → ℝ) (a : G → C → ℝ) {t L : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hl : 0 ≤ L)
    (hf : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ 1)
    (hw : ∀ g ∈ gs, 0 ≤ w g) (hw1 : ∑ g ∈ gs, w g = 1)
    (hT : ∑ g ∈ gs, w g * (∑ c ∈ cs, a g c) = ∑ x ∈ xs, f x ^ 2)
    (hL : (∑ x ∈ xs, f x ^ 2) - cs.card = L-2) :
    L * t^2 / 3 - 1/4 - 2 * t^4 * (∑ x ∈ xs, f x ^ 2 * (1 - f x)) ≤
      (∑ g ∈ gs, w g * (∑ c ∈ cs, h (t * a g c))) - (∑ x ∈ xs, h (t * f x)) := by
  have lo := Finset.sum_le_sum (s := gs)
    (fun g hg => mul_le_mul_of_nonneg_left (cell_sum cs (a g) t) (hw g hg))
  have e : (∑ g ∈ gs, w g * ((cs.card : ℝ) * h t +
      t * Real.tanh t * ((∑ c ∈ cs, a g c) - cs.card))) =
      (cs.card : ℝ) * h t + t * Real.tanh t * ((∑ x ∈ xs, f x ^ 2) - cs.card) := by
    simp_rw [mul_add, mul_left_comm (w _) (t * Real.tanh t), mul_sub (w _)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hT, one_mul, one_mul]
  rw [e] at lo
  have gain := beta_gain ht ht' hl
  rw [← hL, beta] at gain
  linarith only [lo, gain, fair_sum xs f hf ht]


/-- The additional sign at none has coefficient t(f(A)-f(B)).
The other signs are attached to the individual cells. -/
def folded {C : Type} (t v : ℝ) (a : C → ℝ) : Option C → ℝ
  | none => t*v
  | some c => t * a c

def logMGF {X : Type} [Fintype X] [DecidableEq X] (u : X → ℝ) : ℝ :=
  Real.log (mean (fun ε : X → Bool => Real.exp (∑ x, u x * sign (ε x))))

theorem logMGF_folded {C : Type} [Fintype C] [DecidableEq C] (t v : ℝ) (a : C → ℝ) :
    logMGF (folded t v a) = h (t*v) + ∑ c, h (t*a c) := by
  unfold logMGF
  rw [log_mean_exp, Fintype.sum_option]
  rfl

/-- The log-MGF gain between a mixture of folded sign systems and
independent signs on the point set, before the antichain estimate. -/
theorem first_tilt_signs {X C G : Type} [Fintype X] [DecidableEq X]
    [Fintype C] [DecidableEq C] (gs : Finset G) (f : X → ℝ) (w : G → ℝ)
    (a : G → C → ℝ) (v : G → ℝ) {t L : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hl : 0 ≤ L) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hw : ∀ g ∈ gs, 0 ≤ w g) (hw1 : ∑ g ∈ gs, w g = 1)
    (hT : ∑ g ∈ gs, w g * (∑ c, a g c) = ∑ x, f x ^ 2)
    (hL : (∑ x, f x ^ 2) - Fintype.card C = L-2) :
    L * t^2 / 3 - 1/4 - 2 * t^4 * (∑ x, f x ^ 2 * (1 - f x)) ≤
      (∑ g ∈ gs, w g * logMGF (folded t (v g) (a g))) - logMGF (fun x => t * f x) := by
  have hl' := first_tilt Finset.univ gs Finset.univ f w a ht ht' hl
    (fun x _ => hf x) hw hw1 hT (by simpa using hL)
  refine le_trans hl' (sub_le_sub ?_ ?_)
  · apply Finset.sum_le_sum
    intro g hg
    rw [logMGF_folded]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h_nonneg _)) (hw g hg)
  · exact le_of_eq (log_mean_exp (fun x => t * f x))

end
end Diagonal.LogCosh
