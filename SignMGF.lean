import SignGap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bounded differences on the finite cube of independent fair signs.
Each coordinate is eliminated by averaging over its two possible values.
This preserves the mean and the bounds on changes in the other coordinates. -/
namespace Diagonal.SignGap
noncomputable section
open Real Finset

private theorem grow_from_zero (f d : ℝ → ℝ) (h : ∀ x, HasDerivAt f (d x) x)
    (pos : ∀ x, 0 ≤ x → 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) :
    f 0 ≤ f x := by
  have smooth : Differentiable ℝ f := fun t => (h t).differentiableAt
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) smooth.continuous.continuousOn
    smooth.differentiableOn (by
      intro t ht
      rw [(h t).deriv]
      exact pos t (interior_subset ht))
  exact m (Set.left_mem_Ici) (Set.mem_Ici.mpr hx) hx

private theorem sinh_bound {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x := by
  have h (t : ℝ) : HasDerivAt (fun y => y * cosh y - sinh y) (t * sinh t) t := by
    have a := ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
    convert a using 1
    ring
  simpa using grow_from_zero _ _ h
    (fun t ht => mul_nonneg ht (sinh_nonneg_iff.mpr ht)) hx

private theorem cosh_bound_pos {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x^2/2) := by
  have h (t : ℝ) : HasDerivAt (fun y => -(cosh y * exp (-(y^2/2))))
      ((t * cosh t - sinh t) * exp (-(t^2/2))) t := by
    have a := ((hasDerivAt_cosh t).mul ((((hasDerivAt_id' t).pow 2).div_const 2).neg.exp)).neg
    convert a using 1
    norm_num
    ring
  have b := grow_from_zero _ _ h
    (fun t ht => mul_nonneg (sinh_bound ht) (exp_pos _).le) hx
  have c : cosh x * (exp (x^2/2))⁻¹ ≤ 1 := by simpa [Real.exp_neg] using b
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at c
  exact c

theorem cosh_bound (x : ℝ) : cosh x ≤ exp (x^2/2) := by
  rcases le_total 0 x with h | h
  · exact cosh_bound_pos h
  · simpa only [cosh_neg,neg_sq] using cosh_bound_pos (neg_nonneg.mpr h)

/-- The two possible conditional values differ by at most 2c. -/
theorem pair_mgf (a b θ c : ℝ) (osc : |a-b| ≤ 2*c) :
    (exp (θ*a) + exp (θ*b))/2 ≤
      exp (θ^2*c^2/2) * exp (θ*((a+b)/2)) := by
  let t := θ * (a-b)/2
  let m := θ * ((a+b)/2)
  have h : t^2 ≤ θ^2 * c^2 := by
    have bnd := pow_le_pow_left₀ (abs_nonneg _) osc 2
    rw [sq_abs] at bnd
    have v := mul_le_mul_of_nonneg_left bnd (sq_nonneg θ)
    unfold t
    linarith only [v]
  have ha : θ*a = t + m := by unfold t m; ring
  have hb : θ*b = -t + m := by unfold t m; ring
  calc
    _ = cosh t * exp m := by
      rw [ha,hb,Real.exp_add,Real.exp_add,Real.cosh_eq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((cosh_bound t).trans (Real.exp_le_exp.mpr (by linarith only [h]))) (exp_pos _).le

variable {X : Type} [Fintype X] [DecidableEq X]

def toggle (x : X) (ε : X → Bool) (y : X) :=
  if y = x then !(ε y) else ε y

def average (x : X) (f : (X → Bool) → ℝ) (ε : X → Bool) : ℝ :=
  (f ε + f (toggle x ε))/2

def Depends (s : Finset X) (f : (X → Bool) → ℝ) : Prop :=
  ∀ ε δ, (∀ i ∈ s, ε i = δ i) → f ε = f δ

def Osc (s : Finset X) (f : (X → Bool) → ℝ) (c : X → ℝ) : Prop :=
  ∀ x ∈ s, ∀ ε, |f ε - f (toggle x ε)| ≤ 2 * c x

theorem mean_average (x : X) (f : (X → Bool) → ℝ) :
    mean (average x f) = mean f := by
  have h : mean (fun ε => f (toggle x ε)) = mean f := mean_flip x f
  have eq : average x f = fun ε => (1/2) * (f ε + f (toggle x ε)) := by
    funext ε
    unfold average
    ring
  rw [eq,mean_mul,mean_add,h]
  ring

omit [Fintype X] in
theorem average_dep {x : X} {s : Finset X} {f : (X → Bool) → ℝ}
    (dep : Depends (insert x s) f) : Depends s (average x f) := by
  intro ε δ eq
  unfold average
  by_cases same : ε x = δ x
  · have a : f ε = f δ := dep _ _ (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact same
      · exact eq _ h)
    have b : f (toggle x ε) = f (toggle x δ) := dep _ _ (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · simp [toggle,same]
      · simp [toggle,eq _ h])
    rw [a,b]
  · have inv : ε x = !(δ x) := by
      cases e : ε x <;> cases d : δ x <;> simp [e,d] at same ⊢
    have a : f ε = f (toggle x δ) := dep _ _ (by
      intro y hy
      by_cases h : y = x
      · subst y; simp [toggle,inv]
      · simp [toggle,h,eq _ ((Finset.mem_insert.mp hy).resolve_left h)])
    have b : f (toggle x ε) = f δ := dep _ _ (by
      intro y hy
      by_cases h : y = x
      · subst y; simp [toggle,inv]
      · simp [toggle,h,eq _ ((Finset.mem_insert.mp hy).resolve_left h)])
    rw [a,b,add_comm]

omit [Fintype X] in
theorem average_osc {x : X} {s : Finset X} {f : (X → Bool) → ℝ} {c : X → ℝ}
    (osc : Osc (insert x s) f c) : Osc s (average x f) c := by
  intro y hy ε
  have swap : toggle x (toggle y ε) = toggle y (toggle x ε) := by
    funext i
    by_cases a : i = x
    · subst x; by_cases b : i = y <;> simp [toggle,b]
    · by_cases b : i = y
      · subst y; simp [toggle,a]
      · simp [toggle,a,b]
  have a := abs_sub_le_iff.mp (osc y (mem_insert_of_mem hy) ε)
  have b := abs_sub_le_iff.mp (osc y (mem_insert_of_mem hy) (toggle x ε))
  unfold average
  rw [swap,abs_sub_le_iff]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

/-- A single elimination step for the centered exponential moment. -/
theorem step_mgf (x : X) (f : (X → Bool) → ℝ) (θ c : ℝ)
    (osc : ∀ ε, |f ε - f (toggle x ε)| ≤ 2*c) :
    mean (fun ε => exp (θ * (f ε - mean f))) ≤
      exp (θ^2*c^2/2) *
        mean (fun ε => exp (θ * (average x f ε - mean (average x f)))) := by
  rw [mean_average x f,← mean_mul,← mean_average x (fun ε => exp (θ * (f ε - mean f)))]
  apply mean_mono
  intro ε
  have h : |(f ε - mean f) - (f (toggle x ε) - mean f)| ≤ 2*c := by
    rw [sub_sub_sub_cancel_right]
    exact osc ε
  have eq : average x f ε - mean f =
      ((f ε - mean f) + (f (toggle x ε) - mean f))/2 := by
    unfold average
    ring
  rw [eq]
  exact pair_mgf _ _ θ c h

/-- Bounded differences on the uniform sign cube, with coordinate oscillation
at most twice c x. No restriction on the real parameter θ is needed. -/
theorem bounded_mgf (s : Finset X) (f : (X → Bool) → ℝ) (c : X → ℝ) (θ : ℝ)
    (dep : Depends s f) (osc : Osc s f c) :
    mean (fun ε => exp (θ * (f ε - mean f))) ≤
      exp (θ^2 * (∑ i ∈ s, c i ^ 2) / 2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let δ : X → Bool := fun _ => false
    have eq : f = fun _ => f δ := funext (fun ε => dep ε δ (by simp))
    rw [eq,mean_const,mean_const]
    simp
  | @insert x s hx ih =>
    have e := ih (average x f) (average_dep dep) (average_osc osc)
    apply (step_mgf x f θ (c x) (osc x (mem_insert_self _ _))).trans
    apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
    rw [← Real.exp_add, Finset.sum_insert hx]
    apply le_of_eq
    congr 1
    ring

omit [Fintype X] in
theorem abs_dot_osc (u : X → ℝ) (s : Finset X) :
    Osc s (fun ε => |dot u s ε|) (fun x => |u x|) := by
  intro x hx ε
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  have same : dot u (s.erase x) ε = dot u (s.erase x) (toggle x ε) := by
    apply Finset.sum_congr rfl
    intro y hy
    have ne := (Finset.mem_erase.mp hy).1
    simp [toggle,ne]
  have eq (δ) : dot u s δ = u x * sign (δ x) + dot u (s.erase x) δ :=
    (Finset.add_sum_erase s (fun i => u i * sign (δ i)) hx).symm
  rw [eq ε,eq (toggle x ε),same,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  have h : |sign (ε x) - sign (toggle x ε x)| = 2 := by
    cases e : ε x <;> norm_num [toggle,e,sign]
  rw [h,mul_comm]

theorem abs_dot_mgf_on (u : X → ℝ) (s : Finset X) (θ : ℝ) :
    mean (fun ε => exp (θ * (|dot u s ε| - mean (fun δ => |dot u s δ|)))) ≤
      exp (θ^2 * (∑ x ∈ s, u x ^ 2) / 2) := by
  have dep : Depends s (fun ε => |dot u s ε|) := by
    intro ε δ eq
    apply congrArg abs
    apply Finset.sum_congr rfl
    intro x hx
    rw [eq x hx]
  simpa only [sq_abs] using bounded_mgf s _ _ θ dep (abs_dot_osc u s)

/-- Centered moment generating function of the absolute signed sum. -/
theorem abs_dot_mgf (u : X → ℝ) (θ : ℝ) :
    mean (fun ε => exp (θ * (|∑ x, u x * sign (ε x)| -
      mean (fun δ => |∑ x, u x * sign (δ x)|)))) ≤
      exp (θ^2 * (∑ x, u x ^ 2) / 2) :=
  abs_dot_mgf_on u univ θ

/-- Uncentered and logarithmic versions used when summing tilts. -/
theorem log_mgf_of_centered {f : (X → Bool) → ℝ} {θ v : ℝ}
    (mgf : mean (fun ε => exp (θ * (f ε - mean f))) ≤ exp (θ^2 * v / 2)) :
    Real.log (mean (fun ε => exp (θ*f ε))) ≤ θ * mean f + θ^2 * v / 2 := by
  have hp : 0 < mean (fun ε => exp (θ*f ε)) := by
    unfold mean
    exact div_pos (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have eq : (fun ε => exp (θ*f ε)) =
      fun ε => exp (θ*mean f) * exp (θ*(f ε - mean f)) := by
    funext ε
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.log_le_iff_le_exp hp,eq,mean_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left mgf (exp_pos _).le

theorem log_abs_dot_mgf (u : X → ℝ) (θ : ℝ) :
    Real.log (mean (fun ε => exp (θ * |∑ x, u x * sign (ε x)|))) ≤
      θ * mean (fun ε => |∑ x, u x * sign (ε x)|) + θ^2 * (∑ x, u x ^ 2) / 2 :=
  log_mgf_of_centered (f := fun ε => |∑ x, u x * sign (ε x)|) (abs_dot_mgf u θ)

/-- Combine the nontrivial first-moment gap with concentration. -/
theorem log_abs_dot_gap (u : X → ℝ) (small : ∀ x, |u x| ≤ 1/2)
    (lo : 9/10 ≤ ∑ x, u x ^ 2) (hi : (∑ x, u x ^ 2) ≤ 11/10)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.log (mean (fun ε => exp (θ * |∑ x, u x * sign (ε x)|))) ≤
      θ * (Real.sqrt (∑ x, u x ^ 2) - 1/4096) + θ^2 * (∑ x, u x ^ 2) / 2 :=
  (log_abs_dot_mgf u θ).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sign_gap u small lo hi) hθ) le_rfl)

end
end Diagonal.SignGap
