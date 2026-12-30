import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
A weighted antichain bound by summing boundary contributions.
On a free coordinate with probability p of a positive sign, use the
centered bit (1−p or −p). Flipping that bit reverses the *weighted*
score and preserves the scores on the other free coordinates.
-/

namespace Diagonal.Boundary
open Finset
variable {Ω I : Type} [Fintype Ω] [Fintype I] [PartialOrder Ω]

structure Law (Ω I : Type) [Fintype Ω] [PartialOrder Ω] (c : ℝ) where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  normalized : ∑ x, w x = 1
  flip : I → Equiv.Perm Ω
  score : I → Ω → ℝ
  bound : ∀ i x, |score i x| ≤ 1
  balance : ∀ i x, w (flip i x) * score i (flip i x) = -(w x * score i x)
  separate : ∀ i j, i ≠ j → ∀ x, score j (flip i x) = score j x
  order : ∀ i x, (flip i x < x ∧ c ≤ score i x) ∨ (x < flip i x ∧ score i x ≤ -c)

variable {c : ℝ} (D : Law Ω I c)

noncomputable def total (x : Ω) := ∑ i, D.score i x

omit [Fintype I] in
private theorem shift (i : I) (g : Ω → ℝ) :
    ∑ x, D.w x * D.score i x * g (D.flip i x) =
    -(∑ x, D.w x * D.score i x * g x) := by
  conv_rhs => rw [← Equiv.sum_comp (D.flip i) (fun x => D.w x * D.score i x * g x)]
  simp only [D.balance, neg_mul, Finset.sum_neg_distrib, neg_neg]

omit [Fintype I] in
private theorem ortho {i j : I} (ne : i ≠ j) :
    ∑ x, D.w x * D.score i x * D.score j x = 0 := by
  have h := shift D i (D.score j)
  simp only [D.separate i j ne] at h
  linarith

private theorem variance : ∑ x, D.w x * total D x ^ 2 ≤ (Fintype.card I : ℝ) := by
  classical
  have one (i : I) : ∑ x, D.w x * D.score i x * total D x ≤ 1 := by
    simp only [total, mul_sum]
    rw [sum_comm, sum_eq_single i]
    · rw [← D.normalized]
      apply sum_le_sum
      intro x _
      rw [mul_assoc]
      exact mul_le_of_le_one_right (D.nonneg x)
        (by nlinarith [(abs_le.mp (D.bound i x)).1, (abs_le.mp (D.bound i x)).2])
    · intro j _ ne
      exact ortho D (Ne.symm ne)
    · simp
  calc
    _ = ∑ i, ∑ x, D.w x * D.score i x * total D x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, ← mul_sum, pow_two, ← mul_assoc]
      rfl
    _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum (fun i _ => one i)
    _ = _ := by simp

private noncomputable def level (A : Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact if ∃ y, A y ∧ y < x then 1 else if ∃ y, A y ∧ x < y then -1 else 0

private theorem level_mono (A : Ω → Prop) {x y : Ω} (h : x < y) : level A x ≤ level A y := by
  classical
  by_cases a : ∃ z, A z ∧ z < x
  · obtain ⟨z,hz,hx⟩ := a
    simp [level, show ∃ w, A w ∧ w < x from ⟨z,hz,hx⟩,
      show ∃ w, A w ∧ w < y from ⟨z,hz,hx.trans h⟩]
  by_cases b : ∃ z, A z ∧ y < z
  · obtain ⟨z,hz,hy⟩ := b
    simp only [level, if_neg a, if_pos (show ∃ w, A w ∧ x < w from ⟨z,hz,h.trans hy⟩)]
    split_ifs <;> norm_num
  simp only [level, if_neg a, if_neg b]
  split_ifs <;> norm_num

private theorem level_zero {A : Ω → Prop} (ac : ∀ x y, A x → A y → x < y → False)
    {x : Ω} (hx : A x) : level A x = 0 := by
  have u : ¬∃ y, A y ∧ y < x := fun ⟨y,hy,h⟩ => ac y x hy hx h
  have v : ¬∃ y, A y ∧ x < y := fun ⟨y,hy,h⟩ => ac x y hx hy h
  simp [level,u,v]

omit [Fintype I] in
private theorem edge (hc : 0 ≤ c) (A : Ω → Prop) [DecidablePred A]
    (ac : ∀ x y, A x → A y → x < y → False) (i : I) (x : Ω) :
    c * (if A x then 1 else 0) ≤
      D.score i x * (level A x - level A (D.flip i x)) := by
  by_cases hx : A x
  · rw [if_pos hx, mul_one, level_zero ac hx]
    rcases D.order i x with ⟨hlt,h⟩ | ⟨hlt,h⟩
    · have u : ¬∃ y, A y ∧ y < D.flip i x :=
        fun ⟨y,hy,t⟩ => ac y x hy hx (t.trans hlt)
      have v : ∃ y, A y ∧ D.flip i x < y := ⟨x,hx,hlt⟩
      simpa [level,u,v] using h
    · have u : ∃ y, A y ∧ y < D.flip i x := ⟨x,hx,hlt⟩
      simp only [level, if_pos u]
      linarith
  rw [if_neg hx, mul_zero]
  rcases D.order i x with ⟨hlt,h⟩ | ⟨hlt,h⟩
  · exact mul_nonneg (hc.trans h) (sub_nonneg.mpr (level_mono A hlt))
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (level_mono A hlt))

/-- Any antichain has normalized mass at most 2/(c√n) on n free signs. -/
theorem mass (hc : 0 < c) (A : Ω → Prop) [DecidablePred A]
    (ac : ∀ x y, A x → A y → x < y → False) :
    c * Real.sqrt (Fintype.card I) * (∑ x, D.w x * (if A x then 1 else 0)) ≤ 2 := by
  let s := Real.sqrt (Fintype.card I)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = (Fintype.card I : ℝ) := Real.sq_sqrt (by positivity)
  by_cases h0 : s = 0
  · change c*s*_ ≤ _
    simp [h0]
  let m := ∑ x, D.w x * (if A x then (1:ℝ) else 0)
  have step (i : I) : c*m ≤ 2 * ∑ x, D.w x * D.score i x * level A x := by
    have h := sum_le_sum (s := univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (edge D hc.le A ac i x) (D.nonneg x))
    simp only [← mul_assoc, mul_sub, sum_sub_distrib, shift] at h
    unfold m
    rw [mul_sum]
    simp_rw [← mul_assoc, mul_comm c (D.w _)]
    linarith
  have comb := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at comb
  simp_rw [← sum_mul, ← mul_sum] at comb
  have est (x : Ω) : 2 * s * (D.w x * total D x * level A x) ≤
      D.w x * total D x ^ 2 + D.w x * s^2 := by
    have low : (level A x)^2 ≤ 1 := by unfold level; split_ifs <;> norm_num
    have m1 : 2 * s * total D x * level A x ≤ total D x ^ 2 + s^2 := by
      nlinarith [sq_nonneg (total D x-s*level A x),
        mul_le_mul_of_nonneg_left low (sq_nonneg s)]
    nlinarith only [mul_le_mul_of_nonneg_left m1 (D.nonneg x)]
  have u := sum_le_sum (s := univ) (fun x _ => est x)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, D.normalized, one_mul] at u
  have v := variance D
  change c*s*m ≤ 2
  change _ ≤ 2 * ∑ x, D.w x * total D x * level A x at comb
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  rw [← hsq] at comb v
  linarith only [u, v, mul_le_mul_of_nonneg_left comb hs]


noncomputable def penalty (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)^2

theorem penalty_total (m : ℕ) : ∑ k ∈ range m, penalty k ≤ 2 := by
  have h : ∑ k ∈ range m, penalty k ≤ 2 - 2 / ((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have e : penalty m ≤ 2 / ((m:ℝ)+1) - 2 / ((m:ℝ)+1+1) := by
        unfold penalty
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      push_cast
      linarith
  exact h.trans (sub_le_self _ (by positivity))

/-- Sum the conditional antichain estimates for an integer residual.
    The two signs of the residual have the same penalty. -/
theorem weighted_mass (hc : 0 < c) (A : Ω → Prop) [DecidablePred A]
    (r : Ω → ℤ) (m : ℕ) (bounded : ∀ x, A x → (r x).natAbs < m)
    (ac : ∀ x y, A x → A y → r x = r y → x < y → False) :
    c * Real.sqrt (Fintype.card I) *
      (∑ x, D.w x * (if A x then penalty (r x).natAbs else 0)) ≤ 8 := by
  classical
  let v (k : ℕ) (b : Bool) (x : Ω) :=
    A x ∧ (r x).natAbs = k ∧ decide (0 ≤ r x) = b
  let m0 := c * Real.sqrt (Fintype.card I)
  have h (k : ℕ) (b : Bool) :
      m0 * (∑ x, D.w x * (if v k b x then 1 else 0)) ≤ 2 := by
    apply mass D hc
    intro x y hx hy lt
    have e : r x = r y := by
      have eq := hx.2.2.trans hy.2.2.symm
      have sz := hx.2.1.trans hy.2.1.symm
      simp only [decide_eq_decide] at eq
      omega
    exact ac x y hx.1 hy.1 e lt
  have ht (x : Ω) : (if A x then penalty (r x).natAbs else 0) =
      ∑ k ∈ range m, penalty k *
        ((if v k true x then 1 else 0) + (if v k false x then 1 else 0)) := by
    by_cases hx : A x
    · rw [sum_eq_single_of_mem (r x).natAbs (mem_range.mpr (bounded x hx))]
      · by_cases hs : 0 ≤ r x <;> simp [v,hx,hs]
      · intro k _ ne
        simp [v, Ne.symm ne]
    · simp [v,hx]
  change m0 * _ ≤ _
  simp_rw [ht, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ range m, penalty k * 4 := by
      apply sum_le_sum
      intro k _
      have hh := add_le_add (h k true) (h k false)
      have hp : 0 ≤ penalty k := by unfold penalty; positivity
      have hd := mul_le_mul_of_nonneg_left hh hp
      simp only [mul_sum, ← sum_add_distrib] at hd
      convert hd using 1
      · apply sum_congr rfl
        intro x _
        ring
      · ring
    _ ≤ 8 := by rw [← sum_mul]; linarith [penalty_total m]

end Diagonal.Boundary

#print axioms Diagonal.Boundary.weighted_mass
