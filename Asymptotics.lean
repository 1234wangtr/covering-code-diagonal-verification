import ArrayUpper
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit bounds in place of asymptotic notation. -/
namespace Diagonal

noncomputable def L (x : ℝ) := Real.log x / Real.log 2
noncomputable def target (q : ℕ) := L q + L (L q) / 2
noncomputable def E : ℝ := 2 - 3 / 4 * L 3

private theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem L_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    L x ≤ L y := div_le_div_of_nonneg_right (Real.log_le_log hx h) log_pos.le

private theorem L_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    L x ≤ L y ↔ x ≤ y := by
  unfold L
  rw [div_le_div_iff_of_pos_right log_pos, Real.log_le_log_iff hx hy]

private theorem L_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    L (x * y) = L x + L y := by
  unfold L
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem L_pow (x : ℝ) (n : ℕ) : L (x ^ n) = n * L x := by
  unfold L
  rw [Real.log_pow, mul_div_assoc]

private theorem L_two : L 2 = 1 := div_self log_pos.ne'

private theorem L_four : L 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, L_pow, L_two]
  norm_num

private theorem L_16 : L 16 = 4 := by
  rw [show (16:ℝ) = 2^4 by norm_num, L_pow, L_two]
  norm_num

private theorem L_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ L x :=
  div_nonneg (Real.log_nonneg hx) log_pos.le

private theorem L_le {x : ℝ} (hx : 1 ≤ x) : L x ≤ 2 * x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have h2 : 1/2 ≤ Real.log 2 := by linarith
  apply (div_le_iff₀ log_pos).2
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]

private theorem one_le_L {q : ℕ} (hq : 2 ≤ q) : 1 ≤ L q :=
  L_two ▸ L_mono (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hq : (2:ℝ) ≤ q)

theorem entropy_bounds : 0 < E ∧ E ≤ 2 := by
  unfold E
  have h : L 3 ≤ 2 := (L_mono (by norm_num) (by norm_num : (3:ℝ) ≤ 4)).trans_eq L_four
  have hn := L_nonneg (by norm_num : (1:ℝ) ≤ 3)
  constructor <;> linarith

/-- A code with at most q + log₂ q + (log₂ log₂ q)/2 + 6 rows, for every q ≥ 2. -/
theorem diagonal_upper (q : ℕ) (hq : 2 ≤ q) :
    ∃ d : ℕ, (d : ℝ) ≤ target q + 6 ∧ ∃ C, TwoHits q q (q+d) C := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h := one_le_L hq
  have ht : 0 ≤ target q := by
    unfold target
    linarith [L_nonneg h]
  let d := ⌈target q + 5⌉₊
  have hd : target q + 5 ≤ (d:ℝ) := Nat.le_ceil _
  have hd' : (d:ℝ) < target q + 5 + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨d, by linarith, array_upper_uniform q d hq ?_⟩
  have hu : (d:ℝ) + 1 ≤ 16 * L q := by
    unfold target at hd'
    linarith [L_le h]
  have hdlog := L_mono (by positivity) hu
  rw [L_mul (by norm_num) (by linarith), L_16] at hdlog
  have bound : 16 * ((d:ℝ)+1) * (q:ℝ)^2 ≤ (4:ℝ)^d := by
    apply (L_iff (by positivity) (by positivity)).1
    rw [L_mul (by positivity) (by positivity), L_mul (by positivity) (by positivity),
      L_16, L_pow, L_pow, L_four]
    unfold target at hd
    push_cast
    linarith
  exact_mod_cast bound

def Covers {q n m : ℕ} (C : Fin m → Fin n → Fin q) : Prop :=
  ∀ y : Fin n → Fin q, ∃ i : Fin m,
    (Finset.univ.filter fun j => C i j ≠ y j).card ≤ n - 2

theorem covers_iff {q n m : ℕ} (hn : 2 ≤ n) (C : Fin m → Fin n → Fin q) :
    Covers C ↔ TwoHits q n m C := by
  have hit (i : Fin m) (y : Fin n → Fin q) :
      (Finset.univ.filter fun j => C i j ≠ y j).card ≤ n - 2 ↔
        ∃ j k, j ≠ k ∧ C i j = y j ∧ C i k = y k := by
    have e := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.univ) (fun j => C i j = y j)
    rw [Finset.card_univ, Fintype.card_fin] at e
    simp only [ne_eq]
    rw [show (Finset.univ.filter fun j => ¬ C i j = y j).card ≤ n - 2 ↔
        1 < (Finset.univ.filter fun j => C i j = y j).card by omega,
      Finset.one_lt_card_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun j => exists_congr fun k =>
      ⟨fun ⟨a,b,c⟩ => ⟨c,a,b⟩, fun ⟨a,b,c⟩ => ⟨b,c,a⟩⟩
  exact forall_congr' fun y => exists_congr fun i => hit i y

/-- Minimum possible number of rows at distance bound n−2. -/
noncomputable def K (q n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : Fin m → Fin n → Fin q, Covers C}

theorem row_bound {q n m : ℕ} {C : Fin m → Fin n → Fin q}
    (h : TwoHits q n m C) : q ≤ m := by
  by_contra! hm
  have missing (j : Fin n) : ∃ z : Fin q, ∀ i : Fin m, C i j ≠ z := by
    by_contra! hsur
    have c := Fintype.card_le_of_surjective (fun i => C i j) hsur
    simp only [Fintype.card_fin] at c
    omega
  choose y hy using missing
  obtain ⟨i, j, k, _, e, _⟩ := h y
  exact hy j i e

theorem K_upper (q : ℕ) (hq : 2 ≤ q) : (K q q : ℝ) - q ≤ target q + 6 := by
  obtain ⟨d, hd, C, hC⟩ := diagonal_upper q hq
  have h : K q q ≤ q + d :=
    Nat.sInf_le (s := {m : ℕ | ∃ A : Fin m → Fin q → Fin q, Covers A})
      ⟨C, (covers_iff hq C).2 hC⟩
  have h' : (K q q : ℝ) ≤ q + (d:ℝ) := by exact_mod_cast h
  linarith

theorem minimizer (q n : ℕ) (hn : 2 ≤ n) :
    ∃ d, K q n = q+d ∧ ∃ C, TwoHits q n (q+d) C := by
  let e := Fintype.equivFin (Fin n → Fin q)
  have h : {m : ℕ | ∃ C : Fin m → Fin n → Fin q, Covers C}.Nonempty := by
    refine ⟨_, e.symm, ?_⟩
    intro y
    exact ⟨e y, by simp⟩
  obtain ⟨C, hc⟩ : ∃ C : Fin (K q n) → Fin n → Fin q, Covers C := Nat.sInf_mem h
  have hits := (covers_iff hn C).1 hc
  have eq := Nat.add_sub_of_le (row_bound hits)
  refine ⟨K q n - q, eq.symm, ?_⟩
  rw [eq]
  exact ⟨C,hits⟩

/-- A common inversion lemma for both counting arguments. The loss is
    independent of q and d. -/
noncomputable def loss (c : ℝ) := c + L (c + 2) / 2

private theorem invert {q d : ℕ} {a c : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ c)
    (ha : a ≤ 2) (count : L q + L ((d:ℝ) + 1) / 2 ≤ a * d + c) :
    target q - loss c ≤ a * d := by
  have hq' := one_le_L hq
  have hd : 0 ≤ (d:ℝ) := by positivity
  have hn := L_nonneg (show (1:ℝ) ≤ d + (1:ℝ) by linarith)
  have hu : L q ≤ (c + 2) * (d + (1:ℝ)) := by nlinarith
  have hl := L_mono (by linarith) hu
  rw [L_mul (by linarith) (by linarith)] at hl
  unfold target loss
  linarith

/-- Invert the finite diagonal counting inequality, retaining the second term. -/
theorem diagonal_inversion {q d C : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ C)
    (count : q^2 * (d+1) ≤ C * 4^d) :
    target q - loss (L C / 2) ≤ (d:ℝ) := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have cp : (0:ℝ) < C := by linarith
  have qp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h : (q:ℝ)^2 * ((d:ℝ)+1) ≤ (C:ℝ) * 4^d := by exact_mod_cast count
  have hl := L_mono (by positivity) h
  rw [L_mul (by positivity) (by positivity), L_mul cp (by positivity),
    L_pow, L_pow, L_four] at hl
  push_cast at hl
  rw [← one_mul (d:ℝ)]
  exact invert hq (div_nonneg (L_nonneg hc') (by norm_num)) (by norm_num) (by linarith)

/-- Invert the forbidden-pair bound at length q−1. -/
theorem shortened_inversion {q d C : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ C)
    (count : q^4 * (d+1)^2 * 3^(3*d) ≤ C * 2^(8*d)) :
    target q / E - loss (L C / 4) / E ≤ (d:ℝ) := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have cp : (0:ℝ) < C := by linarith
  have qp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h : (q:ℝ)^4 * ((d:ℝ)+1)^2 * 3^(3*d) ≤ (C:ℝ) * 2^(8*d) := by
    exact_mod_cast count
  have hl := L_mono (by positivity) h
  rw [L_mul (by positivity) (by positivity), L_mul (by positivity) (by positivity),
    L_mul cp (by positivity), L_pow, L_pow, L_pow, L_pow, L_two] at hl
  push_cast at hl
  rw [← sub_div, div_le_iff₀ entropy_bounds.1, mul_comm (d:ℝ)]
  apply invert hq (div_nonneg (L_nonneg hc') (by norm_num)) entropy_bounds.2
  unfold E
  linarith

end Diagonal

#print axioms Diagonal.K_upper
#print axioms Diagonal.diagonal_inversion
#print axioms Diagonal.shortened_inversion
