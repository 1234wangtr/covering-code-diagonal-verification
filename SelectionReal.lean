import Centers
import Selection

/-! Normalization of the alignment and center estimates. -/
namespace Diagonal.Alignment
noncomputable section
open Finset Classical Selection

namespace Domain
variable {A : Type} [Fintype A]

def full (A : Type) [Fintype A] : Domain A :=
  ⟨univ.toList, univ.nodup_toList, fun _ => mem_toList.mpr (mem_univ _)⟩

theorem card_eq (D : Domain A) : D.xs.length = Fintype.card A := by
  have he : D.xs.toFinset = univ := by ext x; simp [D.all]
  rw [← List.toFinset_card_of_nodup D.nd, he, card_univ]

theorem total_eq_sum (D : Domain A) (f : A → ℕ) : D.total f = ∑ a, f a := by
  have he : D.xs.toFinset = univ := by ext x; simp [D.all]
  rw [total, ← List.sum_toFinset f D.nd,he]

theorem num_eq_filter (D : Domain A) (P : A → Prop) [DecidablePred P] :
    D.num P = (univ.filter P).card := by
  rw [num,total_eq_sum]
  have h (x) : ind (P x) = if P x then 1 else 0 := by by_cases h : P x <;> simp [h,ind]
  simp only [h,sum_boole,Nat.cast_id]

theorem num_cast (D : Domain A) (P : A → Prop) [DecidablePred P] :
    (D.num P : ℝ) = ∑ a, if P a then (1:ℝ) else 0 := by
  rw [sum_boole,D.num_eq_filter]
end Domain

structure RealData {I X G : Type} (S : System I X G) where
  U : Domain G
  f0 : G
  pick : I → X
  u : I → X → ℝ
  J : Finset I

namespace RealData
set_option linter.unusedSectionVars false
variable {I X G : Type} {S : System I X G}
    [Fintype I] [Fintype X] [Fintype G] [Nonempty G]
    [DecidableEq I] [DecidableEq X] (P : RealData S)

def av (v : G → ℝ) := (∑ g, v g) / (Fintype.card G : ℝ)
def ordinary (_ : RealData S) (g : G) (j : I) : Finset X := univ.filter (S.cell g j)
def region (_ : RealData S) (g : G) : Finset X := univ.filter (S.region g)
def C (g : G) (i : I) : Finset X := univ.filter (S.aligned P.f0 g i)
def H : Finset X := univ.filter (S.center P.U P.f0 P.pick)
def off : Finset I := univ.filter (fun i => ¬S.high P.U P.f0 P.pick i)
def M := P.off.card
def f (x : X) : ℝ := (S.marginal P.U x : ℝ) / Fintype.card G
def w (i : I) (x : X) : ℝ := (S.freq P.U P.f0 i x : ℝ) / Fintype.card G
def v (i : I) : ℝ := energy (P.u i)
def Λ : ℝ := (S.lambdaNum P.U : ℝ) / (Fintype.card G : ℝ)^2
def missing (g : G) := S.missing P.U P.f0 P.pick g
def b (g : G) := P.M + 2*P.missing g
def j (τ : I → Bool) := (univ.filter (fun i => τ i = true)).card
def trace (word : X → Bool) : ℤ :=
  2*((P.H.filter (fun x => word x = true)).card : ℤ) - P.H.card
def R (_ : G) (τ : I → Bool) (word : X → Bool) : ℤ :=
  2*(j τ : ℤ) - Fintype.card I - P.trace word

theorem f_eq (x : X) : P.f x =
    (∑ g, if S.region g x then (1:ℝ) else 0) / Fintype.card G := by
  unfold f System.marginal
  rw [Domain.num_cast]

theorem w_eq (i : I) (x : X) : P.w i x =
    av (fun g => if x ∈ P.C g i then (1:ℝ) else 0) := by
  unfold w System.freq av
  rw [Domain.num_cast]
  simp [C]

theorem aligned_cases (g : G) (i : I) :
    P.C g i = ∅ ∨ ∃ j, P.C g i = P.ordinary g j ∧ (P.ordinary g j).Nonempty := by
  by_cases h : (P.C g i).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨j,hj,c⟩ := (mem_filter.mp hx).2
    refine .inr ⟨j,?_,x,mem_filter.mpr ⟨mem_univ _,c⟩⟩
    ext y
    simp only [C,ordinary,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨k,hk,t⟩
      obtain ⟨u,a,b⟩ := hj.1
      obtain ⟨v,d,e⟩ := hk.1
      have he : u = v := S.pts.unique (P := fun z => S.cell P.f0 i z ∧ S.region g z)
        (Nat.le_of_eq hj.2.1) ⟨a,j,b⟩ ⟨d,k,e⟩
      subst v
      have eq := S.disj b e
      subst k
      exact t
    · exact fun t => ⟨j,hj,t⟩
  · exact .inl (not_nonempty_iff_eq_empty.mp h)

theorem C_disjoint (g : G) {i k : I} (hne : i ≠ k) : Disjoint (P.C g i) (P.C g k) := by
  rw [disjoint_left]
  exact fun _ a b => hne (S.aligned_unique (mem_filter.mp a).2 (mem_filter.mp b).2)

theorem M_eq : P.M = S.unassigned P.U P.f0 P.pick := by
  rw [M,off,System.unassigned,Domain.num_eq_filter]
theorem H_card : P.H.card = S.pts.num (S.center P.U P.f0 P.pick) := by
  rw [H,Domain.num_eq_filter]

theorem card_sum : P.H.card + P.M = Fintype.card I := by
  rw [P.H_card,P.M_eq,S.center_count,S.ids.card_eq]

theorem residual_bound (g : G) (τ : I → Bool) (word : X → Bool)
    (hw : ∀ i x, S.cell g i x → (τ i = true ↔ word x = true)) :
    (P.R g τ word).natAbs ≤ P.b g := by
  have h := S.uncanceled P.U P.f0 P.pick g (fun i => τ i = true)
    (fun x => word x = true) hw
  rw [System.residual,System.traceSigns,S.ids.card_eq,Domain.num_eq_filter,
      Domain.num_eq_filter,Domain.num_eq_filter] at h
  rw [R,j,trace,H,filter_filter,b,P.M_eq,missing]
  exact h

theorem residual_level {g g' : G} {τ τ' : I → Bool} {word word' : X → Bool}
    (hr : P.R g τ word = P.R g' τ' word')
    (ht : ∀ x ∈ P.H, word x = word' x) :
    (univ.filter (fun i => τ i = true)).card =
      (univ.filter (fun i => τ' i = true)).card := by
  have e : P.trace word = P.trace word' := by
    have he : P.H.filter (fun x => word x = true) =
        P.H.filter (fun x => word' x = true) :=
      filter_congr (fun x hx => by rw [ht x hx])
    rw [trace,trace,he]
  rw [R,R,e] at hr
  unfold j at hr
  omega

private theorem sum_div_const {A : Type} (s : Finset A) (f : A → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem f_bounds (x : X) : 0 ≤ P.f x ∧ P.f x ≤ 1 := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  unfold f
  refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_⟩
  rw [one_mul]
  have hh := P.U.num_bound (fun g => S.region g x)
  rw [P.U.card_eq] at hh
  exact_mod_cast hh

theorem w_nonneg (i : I) (x : X) : 0 ≤ P.w i x := by unfold w; positivity

theorem w_mass (x : X) : (∑ i, P.w i x) ≤ P.f x := by
  have h := S.point_mass P.U P.f0 x
  rw [Domain.total_eq_sum] at h
  unfold w f
  rw [sum_div_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem off_small (hm : S.maximizing P.U P.f0 P.pick)
    (i : I) (hi : i ∈ P.off) (x : X) : P.w i x ≤ 1/2 := by
  have ht := S.unassigned_point P.U P.f0 P.pick hm (mem_filter.mp hi).2 x
  rw [P.U.card_eq] at ht
  rw [w,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast ht

theorem H_large (x : X) (hx : x ∈ P.H) : ∃ i, 1/2 < P.w i x := by
  obtain ⟨i,hi,he⟩ := (mem_filter.mp hx).2
  refine ⟨i,?_⟩
  unfold System.high at hi
  rw [P.U.card_eq,he] at hi
  rw [w,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast hi

theorem energy_f :
    energy P.f = (S.totalSquares P.U : ℝ) / (Fintype.card G : ℝ)^2 := by
  unfold energy f System.totalSquares System.marginal
  rw [Domain.total_eq_sum]
  simp only [div_pow,sum_div_const,Nat.cast_sum,Nat.cast_pow]

theorem energy_w (i : I) :
    energy (P.w i) =
      (S.pts.total (fun x => (S.freq P.U P.f0 i x)^2) : ℝ)/(Fintype.card G : ℝ)^2 := by
  unfold energy w
  rw [Domain.total_eq_sum]
  simp only [div_pow,sum_div_const,Nat.cast_sum,Nat.cast_pow]

theorem energy_w_sum :
    (∑ i, energy (P.w i)) = (S.alignedSquares P.U P.f0 : ℝ) / (Fintype.card G : ℝ)^2 := by
  unfold System.alignedSquares
  rw [Domain.total_eq_sum]
  simp only [energy_w,sum_div_const,Nat.cast_sum,System.freq]

theorem lambda_ge_one : 1 ≤ P.Λ := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  rw [Λ,le_div_iff₀ (by positivity),one_mul,System.lambdaNum,P.U.card_eq]
  push_cast
  exact le_add_of_nonneg_right (by positivity)

theorem lambda_identity (no : S.NoPacking) :
    P.Λ + Fintype.card I = energy P.f + 2 := by
  have h := S.lambda_eq no P.U
  rw [P.U.card_eq,S.ids.card_eq] at h
  have hr : (S.lambdaNum P.U : ℝ) + (Fintype.card G : ℝ)^2*Fintype.card I =
      (S.totalSquares P.U : ℝ) + 2*(Fintype.card G : ℝ)^2 := by exact_mod_cast h
  have hN : 0 < (Fintype.card G : ℝ)^2 := by positivity
  rw [Λ,energy_f]
  apply (mul_right_cancel₀ hN.ne')
  rw [add_mul,add_mul,div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hN.ne']
  linarith

theorem trace_loss (hd : S.totalSquares P.U ≤
    S.alignedSquares P.U P.f0 + 9*S.lambdaNum P.U) :
    energy P.f ≤ (∑ i, energy (P.w i)) + 9*P.Λ := by
  rw [energy_f,energy_w_sum,Λ,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hd

private theorem sum_hit (i : I) :
    System.pairSum P.U (fun g h => S.hits P.f0 g h i) =
      S.pts.total (fun x => (S.freq P.U P.f0 i x)^2) := by
  unfold System.hits Domain.num
  rw [System.pair_total]
  exact congrArg S.pts.total (funext (fun x =>
    System.pair_indicator P.U (fun g => S.aligned P.f0 g i x)))

private theorem raw_delta (i : I) :
    let e := S.pts.total (fun x => (S.freq P.U P.f0 i x)^2)
    let d := S.delta P.U P.f0 i
    e ≤ (Fintype.card G)^2 + d ∧ (Fintype.card G)^2 ≤ e+d := by
  let h := fun g t => S.hits P.f0 g t i
  let δ := fun g t => h g t - 1 + (1 - h g t)
  have hp := System.pair_mono P.U (a := h) (b := fun g t => 1 + δ g t)
    (fun g t => by dsimp only [δ]; omega)
  have hn := System.pair_mono P.U (a := fun _ _ => 1) (b := fun g t => h g t + δ g t)
    (fun g t => by dsimp only [δ]; omega)
  rw [System.pair_add,System.pair_const,P.U.card_eq,Nat.mul_one] at hp hn
  rw [← P.sum_hit]
  exact ⟨hp,hn⟩

theorem normalized_delta (i : I) :
    |energy (P.w i) - 1| ≤ (S.delta P.U P.f0 i : ℝ)/(Fintype.card G : ℝ)^2 := by
  have hN : 0 < (Fintype.card G : ℝ)^2 := by positivity
  have he := P.raw_delta i
  let e := S.pts.total (fun x => (S.freq P.U P.f0 i x)^2)
  let d := S.delta P.U P.f0 i
  have hp : (e:ℝ) ≤ (Fintype.card G : ℝ)^2 + d := by exact_mod_cast he.1
  have hn : (Fintype.card G : ℝ)^2 ≤ (e:ℝ) + d := by exact_mod_cast he.2
  rw [energy_w,abs_le,← neg_div]
  change -(d:ℝ)/_ ≤ (e:ℝ)/_ - 1 ∧ (e:ℝ)/_ - 1 ≤ (d:ℝ)/_
  constructor
  · apply le_of_mul_le_mul_right _ hN
    rw [sub_mul,div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hN.ne']
    linarith
  · apply le_of_mul_le_mul_right _ hN
    rw [sub_mul,div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hN.ne']
    linarith

theorem freq_deviation (hd : System.pairSum P.U (S.defect P.f0) ≤ 17*S.lambdaNum P.U) :
    (∑ i, |energy (P.w i)-1|) ≤ 17*P.Λ := by
  have he : S.ids.total (S.delta P.U P.f0) ≤ 17*S.lambdaNum P.U := by
    unfold System.defect at hd
    rw [System.pair_total] at hd
    exact hd
  rw [Domain.total_eq_sum] at he
  refine le_trans (sum_le_sum (fun i _ => P.normalized_delta i)) ?_
  rw [sum_div_const,Λ,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast he

theorem mean_b (hb : P.U.xs.length * P.U.total P.missing ≤ 34*S.lambdaNum P.U) :
    av (fun g => (P.b g:ℝ)) ≤ P.M + 68*P.Λ := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  have hN : 0 < (Fintype.card G : ℝ)^2 := by positivity
  rw [P.U.card_eq,P.U.total_eq_sum] at hb
  have hc : (Fintype.card G : ℝ) * (∑ g, (P.missing g:ℝ)) ≤
      34*(S.lambdaNum P.U : ℝ) := by exact_mod_cast hb
  simp only [av,b,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,Λ]
  apply le_of_mul_le_mul_right _ hN
  rw [pow_two,← mul_assoc,div_mul_cancel₀ _ hn.ne',add_mul, add_mul, mul_assoc 68,
      div_mul_cancel₀ _ (mul_pos hn hn).ne']
  linarith

theorem cubic_eq :
    (∑ x, (P.f x)^2 * (1-P.f x)) =
      (S.cubicLoss P.U:ℝ)/(Fintype.card G:ℝ)^3 := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  unfold System.cubicLoss
  rw [Domain.total_eq_sum,Nat.cast_sum,← sum_div_const]
  apply sum_congr rfl
  intro x _
  have hs : S.marginal P.U x ≤ P.U.xs.length := P.U.num_bound _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hs,P.U.card_eq,f,div_pow,
    div_mul_eq_mul_div]
  have e : 1 - (S.marginal P.U x:ℝ)/(Fintype.card G:ℝ) =
      ((Fintype.card G:ℝ) - (S.marginal P.U x:ℝ))/(Fintype.card G:ℝ) := by
    rw [sub_div,div_self hn.ne']
  rw [e,← mul_div_assoc,div_div]
  ring

theorem cubic (hc : S.cubicLoss P.U ≤ P.U.xs.length *
    (P.U.xs.length^2 * S.unassigned P.U P.f0 P.pick + 103*S.lambdaNum P.U)) :
    (∑ x, (P.f x)^2 * (1-P.f x)) ≤ P.M + 103*P.Λ := by
  rw [P.cubic_eq,P.M_eq,Λ]
  rw [P.U.card_eq] at hc
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  have h : (S.cubicLoss P.U:ℝ) ≤ (Fintype.card G:ℝ) *
      ((Fintype.card G:ℝ)^2 * S.unassigned P.U P.f0 P.pick +
        103*(S.lambdaNum P.U:ℝ)) := by exact_mod_cast hc
  rw [div_le_iff₀ (by positivity),pow_succ _ 2,← mul_assoc,add_mul,
    mul_assoc 103,div_mul_cancel₀ _ (pow_pos hn _).ne']
  linarith

theorem outside_eq :
    (∑ x ∈ univ \ P.H, (P.f x)^2) =
    (S.outsideSquares P.U P.f0 P.pick:ℝ)/(Fintype.card G:ℝ)^2 := by
  unfold System.outsideSquares
  rw [Domain.total_eq_sum,Nat.cast_sum,← sum_div_const]
  have he : univ \ P.H = univ.filter (fun x => ¬ S.center P.U P.f0 P.pick x) := by
    ext; simp [H]
  rw [he,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : S.center P.U P.f0 P.pick x <;> simp [h,ind,f,div_pow]

theorem outside (ho : S.outsideSquares P.U P.f0 P.pick + 2*P.U.xs.length^2 ≤
    P.U.xs.length^2 * S.unassigned P.U P.f0 P.pick + 69*S.lambdaNum P.U) :
    (∑ x ∈ univ \ P.H, (P.f x)^2) + 2 ≤ P.M + 69*P.Λ := by
  rw [P.outside_eq,P.M_eq,Λ]
  rw [P.U.card_eq] at ho
  have h : (S.outsideSquares P.U P.f0 P.pick:ℝ) + 2*(Fintype.card G : ℝ)^2 ≤
      (Fintype.card G : ℝ)^2 * S.unassigned P.U P.f0 P.pick +
      69*(S.lambdaNum P.U:ℝ) := by exact_mod_cast ho
  have hn : 0 < (Fintype.card G:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul,add_mul,div_mul_cancel₀ _ hn.ne',mul_assoc 69,div_mul_cancel₀ _ hn.ne']
  linarith

structure Ready : Prop where
  maxPick : S.maximizing P.U P.f0 P.pick
  lower : 1 ≤ P.Λ
  identity : P.Λ + Fintype.card I = energy P.f + 2
  mean : av (fun g => (P.b g:ℝ)) ≤ P.M + 68*P.Λ
  cubic : (∑ x, (P.f x)^2 * (1-P.f x)) ≤ P.M + 103*P.Λ
  outside : (∑ x ∈ univ \ P.H, (P.f x)^2) + 2 ≤ P.M + 69*P.Λ
  loss : energy P.f ≤ (∑ i, energy (P.w i)) + 9*P.Λ
  deviation : (∑ i, |energy (P.w i)-1|) ≤ 17*P.Λ
  selected : Selection.Result P.w P.off P.H P.Λ P.u P.J

theorem exists_ready [Nonempty X] (S : System I X G) (no : S.NoPacking)
    (hsize : 2*Fintype.card I ≤ Fintype.card X) :
    ∃ P : RealData S, P.Ready := by
  let U := Domain.full G
  obtain ⟨a,_,hd,_,_,hl⟩ := S.deficits no U (Classical.arbitrary G)
  obtain ⟨pick,hp⟩ := S.choose_centers U a (Classical.arbitrary X)
  obtain ⟨hb,ho,hc⟩ := S.centers U a pick no hd
  let P : RealData S := ⟨U,a,pick,fun _ _ => 0,∅⟩
  have hm : 2*P.H.card ≤ Fintype.card X := by have := P.card_sum; omega
  have h₁ := P.trace_loss hl
  have h₂ := P.freq_deviation hd
  obtain ⟨u,J,hJ⟩ := Selection.select P.lambda_ge_one P.w_nonneg P.w_mass h₁ h₂
    (P.off_small hp) P.H_large hm
  exact ⟨⟨U,a,pick,u,J⟩,hp,P.lambda_ge_one,P.lambda_identity no,
    P.mean_b hb,P.cubic hc,P.outside ho,h₁,h₂,hJ⟩

end RealData
end
end Diagonal.Alignment
