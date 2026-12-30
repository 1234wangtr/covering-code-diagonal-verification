import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The selection of disjoint, small supports before the second tilt. -/
namespace Diagonal.Alignment.Selection
noncomputable section
open Finset
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def energy (u : X → ℝ) := ∑ x, (u x)^2
def supp (u : X → ℝ) := univ.filter (fun x => u x ≠ 0)

def MaximalAt (w u : I → X → ℝ) (x : X) : Prop :=
  (∀ i, w i x = 0 ∧ u i x = 0) ∨
  ∃ j, (∀ i, w i x ≤ w j x) ∧ ∀ i, u i x = if i = j then w i x else 0

omit [Fintype X] [DecidableEq X] in
theorem exists_trim (w : I → X → ℝ) : ∃ u, ∀ x, MaximalAt w u x := by
  by_cases he : Nonempty I
  · haveI := he
    have choose (x : X) : ∃ j, ∀ i, w i x ≤ w j x := by
      obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => w i x) univ_nonempty
      exact ⟨j,fun i => hj i (mem_univ _)⟩
    obtain ⟨j,hj⟩ := Classical.axiomOfChoice choose
    exact ⟨fun i x => if i = j x then w i x else 0,
      fun x => .inr ⟨j x,hj x,fun _ => rfl⟩⟩
  · exact ⟨w, fun _ => .inl fun i => False.elim (he ⟨i⟩)⟩

omit [Fintype X] [DecidableEq X] in
theorem trim_energy {w u : I → X → ℝ} {x : X} {p : ℝ}
    (hx : MaximalAt w u x) (hw : ∀ i, 0 ≤ w i x) (hp : ∑ i, w i x ≤ p) :
    2*(∑ i, (w i x)^2) ≤ p^2 + ∑ i, (u i x)^2 := by
  rcases hx with h|⟨j,hm,hj⟩
  · simp only [fun i => (h i).1,fun i => (h i).2]
    simp [sq_nonneg]
  have hu : (∑ i, (u i x)^2) = (w j x)^2 := by
    simp [hj,ite_pow]
  have bound : (∑ i, (w i x)^2) ≤ p * w j x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (hw j))
    rw [sum_mul]
    exact sum_le_sum (fun i _ => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hm i) (hw i))
  rw [hu]
  nlinarith [sq_nonneg (p-w j x)]

omit [Fintype I] in
/-- Choose the lightest half (rounded down) by minimizing total weight
    over all subsets of the desired size. -/
theorem small_half (A : Finset I) (cost : I → ℕ) :
    ∃ J : Finset I, J ⊆ A ∧ J.card = A.card/2 ∧
      2*(∑ i ∈ J, cost i) ≤ ∑ i ∈ A, cost i := by
  let n := A.card / 2
  have non : (A.powersetCard n).Nonempty := by
    rw [powersetCard_nonempty]
    unfold n; omega
  obtain ⟨J,hj,hmin⟩ := (A.powersetCard n).exists_min_image
    (fun L => ∑ i ∈ L, cost i) non
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hj
  have hrest : ((A \ J).powersetCard n).Nonempty := by
    rw [powersetCard_nonempty, card_sdiff_of_subset sub,sz]
    unfold n; omega
  obtain ⟨K,hk⟩ := hrest
  have hsub := (mem_powersetCard.mp hk).1
  have hm := hmin K (mem_powersetCard.mpr ⟨hsub.trans sdiff_subset,(mem_powersetCard.mp hk).2⟩)
  have he := sum_le_sum_of_subset_of_nonneg (f := cost) hsub (fun _ _ _ => Nat.zero_le _)
  have ht := sum_sdiff (f := cost) sub
  exact ⟨J,sub,sz,by omega⟩

structure Result (w : I → X → ℝ) (off : Finset I) (H : Finset X) (Λ : ℝ)
    (u : I → X → ℝ) (J : Finset I) : Prop where
  top : ∀ x, MaximalAt w u x
  range : ∀ i x, 0 ≤ u i x ∧ u i x ≤ w i x
  dot : ∀ i, (∑ x, u i x * w i x) = energy (u i)
  disjoint : ∀ i k : I, i ≠ k → Disjoint (supp (u i)) (supp (u k))
  lost : (∑ i, (energy (w i) - energy (u i))) ≤ 9*Λ
  deviation : (∑ i, |energy (u i) - 1|) ≤ 26*Λ
  subset : J ⊆ off
  coeff : ∀ i ∈ J, ∀ x, u i x ≤ 1/2
  norm : ∀ i ∈ J, 9/10 ≤ energy (u i) ∧ energy (u i) ≤ 11/10
  avoid : ∀ i ∈ off, Disjoint (supp (u i)) H
  number : (off.card : ℝ) ≤ 2*J.card + 261*Λ
  small : 2*(J.biUnion (fun i => supp (u i))).card ≤ Fintype.card X - H.card
  outside : Fintype.card X ≤ 4*(univ \ (H ∪ J.biUnion (fun i => supp (u i)))).card

theorem select {w : I → X → ℝ} {f : X → ℝ} {off : Finset I} {H : Finset X} {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hw : ∀ i x, 0 ≤ w i x)
    (hp : ∀ x, (∑ i, w i x) ≤ f x)
    (hl : energy f ≤ (∑ i, energy (w i)) + 9*Λ)
    (hd : (∑ i, |energy (w i) - 1|) ≤ 17*Λ)
    (ho : ∀ i ∈ off, ∀ x, w i x ≤ 1/2)
    (hh : ∀ x ∈ H, ∃ i, 1/2 < w i x)
    (hm : 2*H.card ≤ Fintype.card X) :
    ∃ u J, Result w off H Λ u J := by
  obtain ⟨u,ht⟩ := exists_trim w
  have range (i : I) (x : X) : 0 ≤ u i x ∧ u i x ≤ w i x := by
    rcases ht x with h|⟨j,_,hj⟩
    · simp [(h i).1,(h i).2]
    · rw [hj]; split <;> simp [hw]
  have dot (i : I) : (∑ x, u i x * w i x) = energy (u i) := by
    apply sum_congr rfl
    intro x _
    rcases ht x with h|⟨j,_,hj⟩
    · simp [(h i).2]
    · rw [hj]; split <;> simp [pow_two]
  have dis (i k : I) (hne : i ≠ k) : Disjoint (supp (u i)) (supp (u k)) := by
    rw [disjoint_left]
    intro x a b
    have ha := (mem_filter.mp a).2
    have hb := (mem_filter.mp b).2
    rcases ht x with h|⟨j,_,hj⟩
    · exact ha (h i).2
    have eq : i = j := by by_contra n; exact ha (by simp [hj,n])
    exact hb (by simp [hj,← eq,hne.symm])
  have avoid (i : I) (hi : i ∈ off) : Disjoint (supp (u i)) H := by
    rw [disjoint_left]
    intro x hx hX
    obtain ⟨l,hstrong⟩ := hh x hX
    have hne := (mem_filter.mp hx).2
    rcases ht x with h|⟨j,hj,hj'⟩
    · exact hne (h i).2
    have eq : i = j := by by_contra n; exact hne (by simp [hj',n])
    exact (not_lt_of_ge ((hj l).trans (eq ▸ ho i hi x))) hstrong
  have lost : (∑ i, (energy (w i) - energy (u i))) ≤ 9*Λ := by
    have ht' := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
      trim_energy (ht x) (fun i => hw i x) (hp x))
    rw [← mul_sum, sum_add_distrib, sum_comm, sum_comm (s := (univ : Finset X))
      (f := fun x i => (u i x)^2)] at ht'
    rw [sum_sub_distrib]
    unfold energy at *
    linarith
  have dev : (∑ i, |energy (u i) - 1|) ≤ 26*Λ := by
    have step (i) : |energy (u i) - 1| ≤
        |energy (w i) - 1| + (energy (w i) - energy (u i)) := by
      have he : energy (u i) ≤ energy (w i) :=
        sum_le_sum (fun x _ => pow_le_pow_left₀ (range i x).1 (range i x).2 _)
      rw [abs_le]
      constructor <;> linarith [le_abs_self (energy (w i) - 1),
        neg_le_abs (energy (w i) - 1)]
    have he := sum_le_sum (s := univ) (fun i _ => step i)
    rw [sum_add_distrib] at he
    linarith

  let A := off.filter (fun i => 9/10 ≤ energy (u i) ∧ energy (u i) ≤ 11/10)
  have sub : A ⊆ off := filter_subset _ _
  have gone : ((off \ A).card : ℝ) ≤ 260*Λ := by
    have bad (i) (hi : i ∈ off \ A) : (1 : ℝ) ≤ 10*|energy (u i)-1| := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have hnot : ¬ (9/10 ≤ energy (u i) ∧ energy (u i) ≤ 11/10) :=
        fun h => b (mem_filter.mpr ⟨a,h⟩)
      by_contra! hlt
      have hlow := neg_le_abs (energy (u i)-1)
      have htop := le_abs_self (energy (u i)-1)
      exact hnot ⟨by linarith,by linarith⟩
    have hb := sum_le_sum bad
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hb
    have htot := sum_le_sum_of_subset_of_nonneg
      (f := fun i => |energy (u i)-1|) (subset_univ (off \ A))
      (fun i _ _ => abs_nonneg _)
    linarith
  let P := fun i => supp (u i)
  obtain ⟨J,hj,hc,hwgt⟩ := small_half A (fun i => (P i).card)
  have hsize : (off.card : ℝ) ≤ 2*J.card + 261*Λ := by
    have e : off.card = (off \ A).card + A.card := by
      rw [card_sdiff_of_subset sub, Nat.sub_add_cancel (card_le_card sub)]
    have he : (off.card : ℝ) ≤ (off \ A).card + 2*(J.card : ℝ)+1 := by
      exact_mod_cast (show off.card ≤ (off \ A).card + 2*J.card+1 by omega)
    linarith
  have ht' : A.biUnion P ⊆ univ \ H := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp (avoid i (sub hi)) hx h⟩
  have sumA := card_biUnion (s := A) (t := P) (fun i _ k _ h => dis i k h)
  have htally := card_le_card ht'
  rw [sumA,card_sdiff_of_subset (subset_univ H),card_univ] at htally
  have hsmall : 2*(J.biUnion P).card ≤ Fintype.card X-H.card :=
    (Nat.mul_le_mul_left 2 card_biUnion_le).trans (hwgt.trans htally)
  refine ⟨u,J,ht,range,dot,dis,lost,dev,hj.trans sub,
    (fun i hi x => (range i x).2.trans (ho i (sub (hj hi)) x)),
    (fun i hi => (mem_filter.mp (hj hi)).2), avoid,hsize,hsmall,?_⟩
  change Fintype.card X ≤ 4 * (univ \ (H ∪ J.biUnion P)).card
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_union_le H (J.biUnion P)
  omega

end
end Diagonal.Alignment.Selection
