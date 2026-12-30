import CubeMass
import SignGap
import Mathlib.Data.Fintype.Prod

namespace Diagonal.Tilt
open Finset Boundary
noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def av (f : I → ℝ) := (∑ i, f i) / (Fintype.card I : ℝ)

theorem av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]

theorem av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]

theorem av_scale (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

variable [Nonempty I] [Nonempty J]

theorem av_const (v : ℝ) : av (fun _ : I => v) = v := by
  have h : 0 < (Fintype.card I : ℝ) := by positivity
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ v h.ne'

theorem av_pos {f : I → ℝ} (h : ∀ i, 0 < f i) : 0 < av f :=
  div_pos (sum_pos (fun i _ => h i) univ_nonempty) (by positivity)

theorem log_av {f : I → ℝ} (h : ∀ i, 0 < f i) :
    av (fun i => Real.log (f i)) ≤ Real.log (av f) := by
  have hv := av_pos h
  have ht (i : I) : Real.log (f i) - Real.log (av f) ≤ (av f)⁻¹ * f i - 1 := by
    rw [← Real.log_div (h i).ne' hv.ne', mul_comm, ← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos (h i) hv)
  have le := av_mono ht
  rw [av_sub, av_const, av_sub, av_scale, inv_mul_cancel₀ hv.ne', av_const] at le
  linarith

variable [DecidableEq X]

/-- Sum over all encoded pairs, leaving the Gibbs measure unnormalized. -/
theorem sum_weight (S : Finset X) (Φ : (X → Bool) → ℝ) (a : X → ℝ)
    (bounds : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (odds : ∀ i ∈ S, ∀ x, x i = false → Φ (toggle i x) = Φ x + a i)
    (enc : I × J → X → Bool) (inj : Function.Injective enc)
    (ρ : I × J → ℤ) (b : I → ℕ)
    (small : ∀ i j, (ρ (i,j)).natAbs ≤ b i)
    (ac : ∀ p q, ρ p = ρ q → (∀ i, enc p i ≤ enc q i) →
      (∀ i, i ∉ S → enc p i = enc q i) → p = q) :
    Real.exp (-1) * Real.sqrt (S.card : ℝ) *
      (∑ i, ∑ j, Real.exp (Φ (enc (i,j))) / ((b i:ℝ) + 1)^2) ≤
      8 * ∑ x, Real.exp (Φ x) := by
  classical
  let A (x) := x ∈ Set.range enc
  let R (x) := ρ (Function.invFun enc x)
  have er (p) : R (enc p) = ρ p := by simp [R,Function.leftInverse_invFun inj p]
  have h := cube_mass S Φ a bounds odds A R (univ.sup b + 1) (by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [er]
    exact Nat.lt_succ_of_le ((small i j).trans (le_sup (f := b) (mem_univ i)))) (by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ e le eq
    rw [er,er] at e
    exact congrArg enc (ac p q e le eq))
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let f (x) := Real.exp (Φ x) * (if A x then penalty (R x).natAbs else 0)
  have ni (x) : 0 ≤ f x := by unfold f penalty; split <;> positivity
  calc
    _ ≤ ∑ p : I × J, f (enc p) := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have he : A (enc (i,j)) := ⟨(i,j),rfl⟩
      simp only [f, if_pos he, er, penalty, mul_one_div]
      have hb : (((ρ (i,j)).natAbs:ℝ)+1)^2 ≤ ((b i:ℝ)+1)^2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (small i j) 1) 2
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hb
    _ ≤ ∑ x, f x := by
      rw [← sum_image (f := f) (s := univ) (g := enc) inj.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => ni x)

/-- Natural log of the dimension-corrected density of the code family. -/
def pressure (n k m : ℕ) :=
  Real.log n + Real.log k + Real.log (Real.sqrt m) - Real.log ((2:ℝ)^m)

theorem master (S : Finset X) (Φ : (X → Bool) → ℝ) (a : X → ℝ)
    (bounds : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (odds : ∀ i ∈ S, ∀ x, x i = false → Φ (toggle i x) = Φ x + a i)
    (enc : I × J → X → Bool) (inj : Function.Injective enc)
    (ρ : I × J → ℤ) (b : I → ℕ)
    (small : ∀ i j, (ρ (i,j)).natAbs ≤ b i)
    (ac : ∀ p q, ρ p = ρ q → (∀ i, enc p i ≤ enc q i) →
      (∀ i, i ∉ S → enc p i = enc q i) → p = q)
    (hm : 0 < Fintype.card X) (large : Fintype.card X ≤ 4*S.card) :
    pressure (Fintype.card I) (Fintype.card J) (Fintype.card X) ≤
    1 + Real.log 16 + 2 * Real.log (1 + av (fun i => (b i:ℝ))) +
    Real.log (av (fun x => Real.exp (Φ x))) -
    av (fun i => Real.log (av (fun j => Real.exp (Φ (enc (i,j)))))) := by
  let g (i : I) := av (fun j => Real.exp (Φ (enc (i,j))))
  let t (i : I) := (b i:ℝ) + 1
  let r (i : I) := g i / (t i)^2
  have gp (i) : 0 < g i := av_pos (fun _ => Real.exp_pos _)
  have tp (i) : 0 < t i := by unfold t; positivity
  have rp (i) : 0 < r i := div_pos (gp i) (pow_pos (tp i) 2)
  have jens : av (fun i => Real.log (g i)) - 2 * Real.log (1 + av (fun i => (b i:ℝ))) ≤
      Real.log (av r) := by
    have h := log_av rp
    simp only [r, Real.log_div (gp _).ne' (pow_pos (tp _) 2).ne', Real.log_pow,
      Nat.cast_ofNat, av_sub, av_scale] at h
    have k := log_av tp
    have ht : av t = 1 + av (fun i => (b i:ℝ)) := by
      unfold t
      rw [av_add,av_const,add_comm]
    rw [ht] at k
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)) _) h
  have j0 : 0 < (Fintype.card J : ℝ) := by positivity
  have i0 : 0 < (Fintype.card I : ℝ) := by positivity
  have m0 : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hm
  have equal : (Fintype.card I : ℝ) * Fintype.card J * av r =
      ∑ i, ∑ j, Real.exp (Φ (enc (i,j))) / ((b i:ℝ) + 1)^2 := by
    unfold av
    rw [mul_comm (Fintype.card I : ℝ),mul_assoc,mul_div_cancel₀ _ i0.ne',mul_sum]
    apply sum_congr rfl
    intro i _
    unfold r g t av
    rw [← sum_div, ← mul_div_assoc, mul_div_cancel₀ _ j0.ne']
  have h1 := sum_weight S Φ a bounds odds enc inj ρ b small ac
  rw [← equal] at h1
  have h2 : Real.sqrt (Fintype.card X) ≤ 2 * Real.sqrt S.card := by
    have hu := Real.sqrt_le_sqrt (by exact_mod_cast large :
      (Fintype.card X:ℝ) ≤ 4*S.card)
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hu
    exact hu
  let z := av (fun x => Real.exp (Φ x))
  have zp : 0 < z := av_pos (fun _ => Real.exp_pos _)
  have zm : z * (2:ℝ)^(Fintype.card X) = ∑ x, Real.exp (Φ x) := by
    unfold z av
    simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact div_mul_cancel₀ _ (by positivity)
  have mp : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.2 m0
  have vp := av_pos rp
  have cmp : Real.exp (-1) * Real.sqrt (Fintype.card X) *
       ((Fintype.card I:ℝ)* Fintype.card J * av r) ≤
       16 * (z * (2:ℝ)^(Fintype.card X)) := by
    rw [zm]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (Real.exp_pos (-1)).le) (by positivity : 0 ≤ (Fintype.card I:ℝ)* Fintype.card J * av r)).trans
    linarith only [h1]
  have logs := Real.log_le_log (by positivity) cmp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) mp.ne',
    Real.log_exp, Real.log_mul (by positivity) vp.ne', Real.log_mul i0.ne' j0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul zp.ne' (by positivity)] at logs
  unfold pressure
  change _ ≤ _ + Real.log z - av (fun i => Real.log (g i))
  linarith only [logs,jens]

end
end Diagonal.Tilt
#print axioms Diagonal.Tilt.master
