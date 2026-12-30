import Alignment
import Master
import LogCosh

/-! First tilt for encodings of a disjoint family of cells. -/
namespace Diagonal.Tilt
open Finset Alignment Boundary SignGap LogCosh Classical
noncomputable section

variable {L X G : Type}

/-- The potential on the original cube. -/
def linear [Fintype X] (t : ℝ) (f : X → ℝ) (x : X → Bool) :=
  ∑ i, (t * f i) * sign (x i)

theorem linear_odds [Fintype X] [DecidableEq X] (t : ℝ) (f : X → ℝ)
    (i : X) (x : X → Bool) (hx : x i = false) :
    linear t f (toggle i x) = linear t f x + 2 * t * f i := by
  unfold linear
  calc
    _ = ∑ j, ((t * f j) * sign (x j) + if j = i then 2 * t * f i else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [toggle, hx, Bool.not_false, sign, Bool.false_eq_true,
          if_false, if_true]
        ring
      · simp [toggle, h]
    _ = _ := by simp [sum_add_distrib]

variable (S : Alignment.System L X G) (enc : G → (Option L → Bool) → X → Bool)

/-- The sign of any point outside the cells is fixed up to the
distinguished sign at none. -/
private theorem off_sign
    (off : ∀ g x, ¬ S.region g x → ∀ τ, enc g τ x = τ none ↔ enc g (fun _ => true) x = true)
    (g : G) (x : X) (hx : ¬ S.region g x) (τ : Option L → Bool) :
    sign (enc g τ x) = sign (enc g (fun _ => true) x) * sign (τ none) := by
  have h := off g x hx τ
  cases a : enc g τ x <;> cases b : enc g (fun _ => true) x <;> cases c : τ none <;>
    simp [sign, a, b, c] at h ⊢

variable [Fintype X]

def cellMass (f : X → ℝ) (g : G) (l : L) :=
  ∑ x, if S.cell g l x then f x else 0

def offMass (f : X → ℝ) (g : G) :=
  ∑ x, if S.region g x then 0 else f x * sign (enc g (fun _ => true) x)

variable [Fintype L]

theorem linear_folded (f : X → ℝ) (t : ℝ)
    (inside : ∀ g l x, S.cell g l x → ∀ τ, enc g τ x = τ (some l))
    (off : ∀ g x, ¬ S.region g x → ∀ τ, enc g τ x = τ none ↔ enc g (fun _ => true) x = true)
    (g : G) (τ : Option L → Bool) :
    linear t f (enc g τ) =
      ∑ i : Option L, folded t (offMass S enc f g) (cellMass S f g) i * sign (τ i) := by
  rw [Fintype.sum_option]
  simp only [folded, offMass, cellMass, mul_sum, sum_mul]
  conv => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : S.region g x
  · obtain ⟨l, hl⟩ := hx
    have hr : S.region g x := ⟨l, hl⟩
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · simp only [if_pos hr, if_pos hl, inside g l x hl τ, mul_zero, zero_mul, zero_add]
    · intro k _ ne
      have hk : ¬ S.cell g k x := fun h => ne (S.disj h hl)
      simp [hk]
  · have hk (i : L) : ¬ S.cell g i x := fun h => hx ⟨i,h⟩
    simp only [if_neg hx, hk, if_false, mul_zero, zero_mul, sum_const_zero, add_zero,
      off_sign S enc off g x hx τ]
    ring

private theorem active_mass (f : X → ℝ) (g : G) :
    ∑ l, cellMass S f g l = ∑ x, (if S.region g x then (1:ℝ) else 0) * f x := by
  unfold cellMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : S.region g x
  · obtain ⟨l, hl⟩ := hx
    have hr : S.region g x := ⟨l, hl⟩
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · simp [hr, hl]
    · intro k _ ne
      have hk : ¬ S.cell g k x := fun h => ne (S.disj h hl)
      simp [hk]
  · have hk (i : L) : ¬ S.cell g i x := fun h => hx ⟨i,h⟩
    simp [hx, hk]

variable [Fintype G]

/-- Summing the cell masses and averaging over the partitions gives T. -/
theorem linear_moment (f : X → ℝ)
    (hf : ∀ x, f x = (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G) :
    av (fun g => ∑ l, cellMass S f g l) = ∑ x, f x ^ 2 := by
  simp_rw [av, active_mass S f]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, sq]
  calc
    _ = ((∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G) * f x := by ring
    _ = _ := by rw [← hf x]

private theorem weights (z : G → ℝ) :
    ∑ g, (1 / (Fintype.card G : ℝ)) * z g = av z := by
  rw [← mul_sum, av]
  ring

variable [Nonempty G]

omit [Fintype X] [Fintype L] in
theorem marginal_bounds (f : X → ℝ)
    (hf : ∀ x, f x = (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G)
    (x : X) : 0 ≤ f x ∧ f x ≤ 1 := by
  rw [hf x]
  let p (g : G) : ℝ := if S.region g x then 1 else 0
  have lo : av (fun _ : G => (0:ℝ)) ≤ av p := av_mono (by intro g; unfold p; split <;> norm_num)
  have hi : av p ≤ av (fun _ : G => (1:ℝ)) := av_mono (by intro g; unfold p; split <;> norm_num)
  rw [av_const] at lo hi
  exact ⟨lo, hi⟩

variable [DecidableEq L] [DecidableEq X]

/-- Lower bound on the log-moment gain for the actual encoded sign vectors. -/
theorem first_gain (f : X → ℝ) {t Λ : ℝ}
    (inside : ∀ g l x, S.cell g l x → ∀ τ, enc g τ x = τ (some l))
    (off : ∀ g x, ¬ S.region g x → ∀ τ, enc g τ x = τ none ↔ enc g (fun _ => true) x = true)
    (hf : ∀ x, f x = (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hl : 0 ≤ Λ)
    (hL : (∑ x, f x ^ 2) - Fintype.card L = Λ-2) :
    Λ * t^2 / 3 - 1/4 - 2 * t^4 * (∑ x, f x ^ 2 * (1 - f x)) ≤
      av (fun g => Real.log (av (fun τ => Real.exp (linear t f (enc g τ))))) -
      Real.log (av (fun x => Real.exp (linear t f x))) := by
  have hw : ∑ _g : G, 1 / (Fintype.card G : ℝ) = 1 := by
    simpa only [mul_one, av_const] using weights (fun _ : G => (1:ℝ))
  have hT : ∑ g, 1 / (Fintype.card G : ℝ) * (∑ l, cellMass S f g l) = ∑ x, f x^2 := by
    rw [weights, linear_moment S f hf]
  have hg := first_tilt_signs univ f (fun _ : G => 1 / (Fintype.card G : ℝ))
    (cellMass S f) (offMass S enc f) ht ht' hl (marginal_bounds S f hf)
    (fun _ _ => by positivity) hw hT hL
  rw [weights] at hg
  simp_rw [linear_folded S enc f t inside off]
  exact hg

/-- First-tilt pressure estimate, obtained by applying the cube bound to
the same potential and encoding as in first_gain. -/
theorem first_pressure (f : X → ℝ) {t Λ : ℝ}
    (inside : ∀ g l x, S.cell g l x → ∀ τ, enc g τ x = τ (some l))
    (off : ∀ g x, ¬ S.region g x → ∀ τ, enc g τ x = τ none ↔ enc g (fun _ => true) x = true)
    (hf : ∀ x, f x = (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hl : 0 ≤ Λ)
    (hL : (∑ x, f x ^ 2) - Fintype.card L = Λ-2)
    (free : Finset X) (inj : Function.Injective (Function.uncurry enc))
    (ρ : G × (Option L → Bool) → ℤ) (b : G → ℕ)
    (small : ∀ g τ, (ρ (g,τ)).natAbs ≤ b g)
    (ac : ∀ p q, ρ p = ρ q → (∀ i, enc p.1 p.2 i ≤ enc q.1 q.2 i) →
      (∀ i, i ∉ free → enc p.1 p.2 i = enc q.1 q.2 i) → p = q)
    (hm : 0 < Fintype.card X) (large : Fintype.card X ≤ 4 * free.card) :
    pressure (Fintype.card G) (Fintype.card (Option L → Bool)) (Fintype.card X) +
      Λ * t^2 / 3 ≤ 1 + Real.log 16 + 2 * Real.log (1 + av (fun g => (b g:ℝ))) +
      1/4 + 2 * t^4 * (∑ x, f x ^ 2 * (1 - f x)) := by
  have bounds (i : X) (_hi : i ∈ free) : 0 ≤ 2 * t * f i ∧ 2 * t * f i ≤ 1 := by
    obtain ⟨hn, hu⟩ := marginal_bounds S f hf i
    exact ⟨by positivity, by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]⟩
  have h := master free (linear t f) (fun i => 2 * t * f i) bounds
    (fun i _ => linear_odds t f i) (Function.uncurry enc) inj ρ b small ac hm large
  have hg := first_gain S enc f inside off hf ht ht' hl hL
  simp only [Function.uncurry_apply_pair] at h
  linarith only [h, hg]

end
end Diagonal.Tilt
