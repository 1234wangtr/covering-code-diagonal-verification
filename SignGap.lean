import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Uniform sign averages for the second tilt of the weighted packing argument.
The random signs are coordinates of the finite cube X → Bool. All moments
and the absolute gap are proved directly from this finite model. -/

namespace Diagonal.SignGap
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def mean (f : (X → Bool) → ℝ) : ℝ :=
  (∑ ε, f ε) / Fintype.card (X → Bool)

def sign (b : Bool) : ℝ := if b then 1 else -1

def dot (u : X → ℝ) (s : Finset X) (ε : X → Bool) : ℝ :=
  ∑ x ∈ s, u x * sign (ε x)

theorem mean_add (f g : (X → Bool) → ℝ) :
    mean (fun ε => f ε + g ε) = mean f + mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

theorem mean_sub (f g : (X → Bool) → ℝ) :
    mean (fun ε => f ε - g ε) = mean f - mean g := by
  simp only [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_mul (c : ℝ) (f : (X → Bool) → ℝ) :
    mean (fun ε => c * f ε) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum,mul_div_assoc]

theorem mean_const (c : ℝ) :
    mean (fun _ : X → Bool => c) = c := by
  have pos : 0 < (Fintype.card (X → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ pos.ne']

theorem mean_mono {f g : (X → Bool) → ℝ} (h : ∀ ε, f ε ≤ g ε) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ε _ => h ε)) (by positivity)

private def flip (x : X) (ε : X → Bool) (y : X) : Bool :=
  if y = x then !(ε y) else ε y

omit [Fintype X] in
private theorem flip_twice (x : X) : Function.Involutive (flip x) := by
  intro ε
  funext y
  by_cases h : y = x <;> simp [flip,h]

theorem mean_flip (x : X) (f : (X → Bool) → ℝ) :
    mean (fun ε => f (flip x ε)) = mean f := by
  unfold mean
  rw [Fintype.sum_equiv (Function.Involutive.toPerm (flip x) (flip_twice x))
    (fun ε => f (flip x ε)) f (by intro ε; rfl)]

/-- Pair sign vectors related by a flip in a coordinate outside s. -/
theorem mean_insert (u : X → ℝ) {x : X} {s : Finset X} (hx : x ∉ s)
    (g : ℝ → ℝ) (f : ℝ → ℝ)
    (h : ∀ t, g (t + u x) + g (t - u x) = 2 * f t) :
    mean (fun ε => g (dot u (insert x s) ε)) = mean (fun ε => f (dot u s ε)) := by
  let A := fun ε => g (dot u (insert x s) ε)
  let B := fun ε => f (dot u s ε)
  have step : (fun ε => A (flip x ε) + A ε) = fun ε => 2 * B ε := by
    funext ε
    have same : dot u s (flip x ε) = dot u s ε := by
      apply Finset.sum_congr rfl
      intro y hy
      have ne : y ≠ x := by intro eq; exact hx (eq ▸ hy)
      simp [flip,ne]
    have aux (δ : X → Bool) : dot u (insert x s) δ = u x * sign (δ x) + dot u s δ :=
      Finset.sum_insert hx
    dsimp only [A,B]
    rw [aux,aux,same]
    cases eq : ε x
    · simpa [flip,eq,sign,add_comm,sub_eq_add_neg] using h (dot u s ε)
    · simpa [flip,eq,sign,add_comm,sub_eq_add_neg] using h (dot u s ε)
  have e := congrArg mean step
  rw [mean_add,mean_flip,mean_mul] at e
  change mean A = mean B
  linarith

def moment (u : X → ℝ) (s : Finset X) (k : ℕ) :=
  mean (fun ε => dot u s ε ^ k)

theorem second_insert (u : X → ℝ) {x : X} {s : Finset X} (hx : x ∉ s) :
    moment u (insert x s) 2 = moment u s 2 + u x ^ 2 := by
  unfold moment
  rw [mean_insert u hx (fun t => t^2) (fun t => t^2 + u x ^ 2) (by intro t; ring)]
  rw [mean_add,mean_const]

theorem fourth_insert (u : X → ℝ) {x : X} {s : Finset X} (hx : x ∉ s) :
    moment u (insert x s) 4 = moment u s 4 + (6 * u x ^ 2) * moment u s 2 + u x ^ 4 := by
  unfold moment
  rw [mean_insert u hx (fun t => t^4)
    (fun t => t^4 + (6 * u x ^ 2) * t^2 + u x ^ 4) (by intro t; ring)]
  rw [mean_add,mean_add,mean_mul,mean_const]

theorem sixth_insert (u : X → ℝ) {x : X} {s : Finset X} (hx : x ∉ s) :
    moment u (insert x s) 6 = moment u s 6 + (15 * u x ^ 2) * moment u s 4 +
      (15 * u x ^ 4) * moment u s 2 + u x ^ 6 := by
  unfold moment
  rw [mean_insert u hx (fun t => t^6)
    (fun t => t^6 + (15 * u x ^ 2) * t^4 + (15 * u x ^ 4) * t^2 + u x ^ 6)
    (by intro t; ring)]
  rw [mean_add,mean_add,mean_add,mean_mul,mean_mul,mean_const]

/-- Exact second and fourth moments, and the Gaussian upper bound at order six. -/
theorem moments (u : X → ℝ) (s : Finset X) :
    let v := ∑ x ∈ s, u x ^ 2
    moment u s 2 = v ∧ moment u s 4 = 3 * v^2 - 2 * ∑ x ∈ s, u x ^ 4 ∧
      moment u s 6 ≤ 15 * v^3 := by
  induction s using Finset.induction_on with
  | empty => simp [moment,dot,mean_const]
  | @insert x s hx ih =>
    dsimp only at ih ⊢
    obtain ⟨e2,e4,e6⟩ := ih
    rw [second_insert u hx,fourth_insert u hx,sixth_insert u hx,e2,e4,
      Finset.sum_insert hx,Finset.sum_insert hx]
    refine ⟨by ring,by ring,?_⟩
    have nn : 0 ≤ ∑ i ∈ s, u i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
    have nv : 0 ≤ ∑ i ∈ s, u i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith only [e6,mul_nonneg (sq_nonneg (u x)) nn,
      mul_nonneg (show 0 ≤ u x ^ 4 by positivity) nv,show 0 ≤ u x ^ 6 by positivity]

private theorem sixth_sum (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (x+r)^6 ≤ 64 * (x^6 + r^6) := by
  rcases le_total x r with h | h
  · have p := pow_le_pow_left₀ (add_nonneg hx hr) (show x+r ≤ 2*r by linarith) 6
    linarith only [p,show 0 ≤ x^6 by positivity]
  · have p := pow_le_pow_left₀ (add_nonneg hx hr) (show x+r ≤ 2*x by linarith) 6
    linarith only [p,show 0 ≤ r^6 by positivity]

/-- A pointwise form of the quadratic inequality used in the gap proof.
The last two terms can be controlled by sixth moments. -/
theorem gap_pointwise (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    64 * (x^2 - r^2)^2 ≤ 65536 * (x-r)^2 + x^6 + r^6 := by
  have h : (x-r)^2 ≤ (x+r)^2 := by linarith only [mul_nonneg hx hr]
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ (x+r)^4 by positivity)
  have b := sq_nonneg ((x-r) * (2048-(x+r)^2))
  linarith only [a,b,sixth_sum x r hx hr]

private theorem gap_expanded (z r : ℝ) (hr : 0 ≤ r) :
    64 * (z^4 - (2*r^2)*z^2 + r^4) ≤
      65536 * (z^2 - (2*r)*|z| + r^2) + z^6 + r^6 := by
  have h := gap_pointwise |z| r (abs_nonneg _) hr
  have h6 : |z|^6 = z^6 := by
    rw [show 6 = 2*3 by decide,pow_mul,sq_abs,pow_mul]
  rw [sq_abs,h6,sub_sq |z| r,sq_abs] at h
  linarith only [h]

theorem gap_moments (u : X → ℝ) (s : Finset X) (r : ℝ) (hr : 0 ≤ r) :
    64 * (moment u s 4 - (2*r^2)*moment u s 2 + r^4) ≤
      65536 * (moment u s 2 - (2*r)*mean (fun ε => |dot u s ε|) + r^2) +
      moment u s 6 + r^6 := by
  have h := mean_mono (fun ε => gap_expanded (dot u s ε) r hr)
  rw [mean_mul,mean_add,mean_sub,mean_mul,mean_const,mean_add,mean_add,mean_mul,
    mean_add,mean_sub,mean_mul,mean_const,mean_const] at h
  exact h

/-- A lower bound for the variance of the squared sum. -/
theorem fourth_gap (u : X → ℝ) (s : Finset X)
    (small : ∀ x ∈ s, |u x| ≤ 1/2) (lo : 9/10 ≤ ∑ x ∈ s, u x ^ 2) :
    1 ≤ moment u s 4 - (∑ x ∈ s, u x ^ 2)^2 := by
  have e : (∑ x ∈ s, u x ^ 4) ≤ (1/4) * ∑ x ∈ s, u x ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have b := pow_le_pow_left₀ (abs_nonneg (u x)) (small x hx) 2
    rw [sq_abs] at b
    have h := mul_le_mul_of_nonneg_right b (sq_nonneg (u x))
    linarith only [h]
  rw [(moments u s).2.1]
  linarith only [e,lo,sq_nonneg ((∑ x ∈ s, u x ^ 2) - 9/10)]

private theorem gap_arithmetic {v r m a b : ℝ} (lo : 9/10 ≤ v) (hi : v ≤ 11/10)
    (r0 : 0 ≤ r) (r2 : r^2 = v) (e4 : 1 ≤ a - v^2) (e6 : b ≤ 15*v^3)
    (gap : 64 * (a - (2*r^2)*v + r^4) ≤
      65536 * (v - (2*r)*m + r^2) + b + r^6) :
    m ≤ r - 1/4096 := by
  have r4 : r^4 = v^2 := by rw [← r2]; ring
  have r6 : r^6 = v^3 := by rw [← r2]; ring
  have hi3 : v^3 ≤ (11/10)^3 := pow_le_pow_left₀ (by linarith) hi 3
  have rhi : r ≤ 11/10 := by nlinarith only [r2,hi,sq_nonneg (r-11/10)]
  rw [r4,r6,r2] at gap
  by_contra! h
  have prod := mul_le_mul_of_nonneg_left h.le r0
  linarith only [gap,r2,e4,e6,hi3,rhi,prod]

theorem sign_gap_on (u : X → ℝ) (s : Finset X)
    (small : ∀ x ∈ s, |u x| ≤ 1/2)
    (lo : 9/10 ≤ ∑ x ∈ s, u x ^ 2) (hi : (∑ x ∈ s, u x ^ 2) ≤ 11/10) :
    mean (fun ε => |dot u s ε|) ≤ Real.sqrt (∑ x ∈ s, u x ^ 2) - 1/4096 := by
  let v := ∑ x ∈ s, u x ^ 2
  have nv : 0 ≤ v := by unfold v; linarith only [lo]
  obtain ⟨e2,_,e6⟩ := moments u s
  have gap := gap_moments u s (Real.sqrt v) (Real.sqrt_nonneg _)
  rw [e2] at gap
  exact gap_arithmetic lo hi (Real.sqrt_nonneg _) (Real.sq_sqrt nv)
    (fourth_gap u s small lo) e6 gap

/-- Uniform sign-gap estimate, with an absolute constant independent of
the number of coordinates and of the real weights. -/
theorem sign_gap (u : X → ℝ) (small : ∀ x, |u x| ≤ 1/2)
    (lo : 9/10 ≤ ∑ x, u x ^ 2) (hi : (∑ x, u x ^ 2) ≤ 11/10) :
    mean (fun ε => |∑ x, u x * sign (ε x)|) ≤ Real.sqrt (∑ x, u x ^ 2) - 1/4096 :=
  sign_gap_on u univ (fun x _ => small x) lo hi

end
end Diagonal.SignGap
