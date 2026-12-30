import Alignment

/-! High-frequency centers. Counts replace probabilities throughout.
    N is the size of U, the enumeration of partitions. -/
namespace Diagonal.Alignment
noncomputable section
open Classical

variable {A B : Type}

namespace Domain
variable (T : Domain A)

theorem left (k : Nat) (f : A → Nat) :
    T.total (fun x => k*f x) = k*T.total f := by
  unfold total
  induction T.xs with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem right (k : Nat) (f : A → Nat) :
    T.total (fun x => f x*k) = T.total f*k := by
  simp only [Nat.mul_comm _ k, T.left]

theorem num_bound (P : A → Prop) : T.num P ≤ T.xs.length := by
  have h := T.mono (f := fun i => ind (P i)) (g := fun _ => 1)
    (by intro i; simp only [ind]; split <;> omega)
  rw [T.constant, Nat.mul_one] at h
  exact h

theorem complement (P : A → Prop) :
    T.num P + T.num (fun i => ¬P i) = T.xs.length := by
  have ht (i) : ind (P i) + ind (¬P i) = 1 := by by_cases hi : P i <;> simp [ind, hi]
  have h := congrArg T.total (funext ht)
  rw [T.add, T.constant, Nat.mul_one] at h
  exact h

theorem num_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : T.num P ≤ T.num Q := by
  apply T.mono
  intro i
  by_cases hi : P i
  · simp [ind,hi,h _ hi]
  · simp [ind,hi]

theorem disjoint_bound {P Q : A → Prop} (h : ∀ a, P a → Q a → False) :
    T.num P + T.num Q ≤ T.xs.length := by
  have h1 : T.num Q ≤ T.num (fun a => ¬ P a) := T.num_mono (fun a hq hp => h a hp hq)
  have h2 := T.complement P
  omega
end Domain

namespace System
variable {I X G : Type}

private def same (P Q : G → Prop) (g h : G) :=
  ind (P g ↔ P h) * ind (Q g ∧ Q h)
private def diff (P Q : G → Prop) (g h : G) :=
  ind (¬(P g ↔ P h)) * ind (Q g ∧ Q h)

private theorem rect (U : Domain G) (A B : G → Prop) :
    pairSum U (fun g h => ind (A g ∧ B h)) = U.num A * U.num B := by
  have hm (g h) : ind (A g ∧ B h) = ind (A g)*ind (B h) := by
    by_cases a : A g <;> simp [ind,a]
  simp only [pairSum,hm,Domain.num,Domain.left,Domain.right]

private theorem signs (U : Domain G) (P Q : G → Prop) :
    let a := U.num (fun g => P g ∧ Q g)
    let b := U.num (fun g => ¬P g ∧ Q g)
    pairSum U (same P Q) = a^2+b^2 ∧ pairSum U (diff P Q) = a*b+b*a := by
  let R := fun g => P g ∧ Q g
  let T := fun g => ¬P g ∧ Q g
  have h1 (g h : G) :
      same P Q g h = ind (R g ∧ R h) + ind (T g ∧ T h) := by
    by_cases a : P g <;> by_cases b : P h <;> simp [R,T,same,ind,a,b]
  have h2 (g h : G) :
      diff P Q g h = ind (R g ∧ T h) + ind (T g ∧ R h) := by
    by_cases a : P g <;> by_cases b : P h <;> simp [R,T,diff,ind,a,b]
  constructor
  · rw [show same P Q = _ from funext (fun g => funext (h1 g)), pair_add,
        pair_indicator, pair_indicator]
  · rw [show diff P Q = _ from funext (fun g => funext (h2 g)), pair_add,
        rect U R T, rect U T R]

private theorem squares (a b : Nat) : a*b+b*a ≤ a^2+b^2 := by
  rw [Nat.pow_two, Nat.pow_two]
  rcases Nat.le_total a b with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    omega

variable (S : System I X G) (U : Domain G)

def freq (f : G) (i : I) (x : X) := U.num (fun g => S.aligned f g i x)
def delta (f : G) (i : I) :=
  pairSum U fun g h => (S.hits f g h i - 1) + (1 - S.hits f g h i)

/-- Split the signed sum into same-sign and opposite-sign pairs.
    Every coordinate contributes a nonnegative square, and at x
    there are exactly a² positive contributions and no negative ones. -/
theorem center_gap (f : G) (i : I) (x : X) :
    let a := S.freq U f i x
    let b := U.xs.length - a
    a*b + b*a ≤ S.delta U f i + b^2 := by
  let Q := fun (y : X) g => S.aligned f g i y
  let P := Q x
  let a := U.num P
  let b := U.num (fun g => ¬P g)
  let pos := fun y => pairSum U (same P (Q y))
  let neg := fun y => pairSum U (diff P (Q y))
  have hn (y : X) : neg y + a^2 * ind (y=x) ≤ pos y := by
    have h := signs U P (Q y)
    unfold neg pos
    by_cases hy : y=x
    · subst y
      change pairSum U (diff P P) + (U.num P)^2 * ind (x=x) ≤ pairSum U (same P P)
      obtain ⟨hs,hd⟩ := signs U P P
      have hz : U.num (fun g => ¬P g ∧ P g) = 0 := U.zero (by simp)
      rw [hd,hs,hz]
      simp [ind]
    · rw [h.1,h.2,show ind (y=x) = 0 by simp [ind,hy], Nat.mul_zero,Nat.add_zero]
      exact squares _ _
  have hsum := S.pts.mono hn
  rw [S.pts.add, S.pts.left] at hsum
  have he : S.pts.total (fun y => ind (y=x)) = 1 :=
    Nat.le_antisymm (S.pts.uniq (P := fun y => y=x) (fun _ _ q r => q.trans r.symm))
      (S.pts.witness (P := fun y => y=x) (x := x) rfl)
  rw [he,Nat.mul_one] at hsum
  let plus := fun g h => ind (P g ↔ P h)
  let minus := fun g h => ind (¬(P g ↔ P h))
  have hp : pairSum U plus = a^2+b^2 ∧ pairSum U minus = a*b+b*a := by
    have q := signs U P (fun _ => True)
    unfold same diff at q
    simpa only [and_true,ind,if_true,Nat.mul_one,plus,minus,a,b] using q
  let z := fun g h => S.hits f g h i
  have hz := pair_mono U
    (a := fun g h => minus g h + plus g h * z g h)
    (b := fun g h => (z g h - 1 + (1 - z g h)) + plus g h + minus g h * z g h) (by
      intro g h
      by_cases e : P g ↔ P h <;> simp [minus,plus,ind,e] <;> omega)
  have eqpos : pairSum U (fun g h => plus g h * z g h) = S.pts.total pos := by
    unfold z hits Domain.num
    simp only [← S.pts.left]
    exact pair_total U S.pts (fun g h y => same P (Q y) g h)
  have eqneg : pairSum U (fun g h => minus g h * z g h) = S.pts.total neg := by
    unfold z hits Domain.num
    simp only [← S.pts.left]
    exact pair_total U S.pts (fun g h y => diff P (Q y) g h)
  rw [pair_add, pair_add U (fun g h => (z g h - 1 + (1 - z g h)) + plus g h),
      pair_add, eqpos, eqneg, hp.1, hp.2] at hz
  have hb : U.xs.length - a = b := by
    have := U.complement P
    unfold a b; omega
  change a * (U.xs.length-a) + (U.xs.length-a) * a ≤
    pairSum U (fun g h => z g h - 1 + (1 - z g h)) + (U.xs.length-a)^2
  rw [hb]
  omega

theorem high_cost (f : G) (i : I) (x : X)
    (hi : U.xs.length < 2*S.freq U f i x) :
    U.xs.length * (U.xs.length - S.freq U f i x) ≤ 2*S.delta U f i := by
  let a := S.freq U f i x
  let b := U.xs.length - a
  have h : a*b + b*a ≤ S.delta U f i + b^2 := S.center_gap U f i x
  have hl : a ≤ U.xs.length := U.num_bound _
  have he : U.xs.length = a+b := by unfold b; omega
  have hb : b ≤ a := by omega
  have hh := Nat.mul_le_mul_right b hb
  change U.xs.length * b ≤ _
  rw [he,Nat.add_mul]
  rw [Nat.mul_comm b a,Nat.pow_two] at h
  omega

def maximizing (f : G) (pick : I → X) : Prop :=
  ∀ i x, S.freq U f i x ≤ S.freq U f i (pick i)

theorem choose_centers (f : G) (x0 : X) : ∃ pick, S.maximizing U f pick := by
  have aux (i : I) (L : List X) : ∃ x, ∀ y ∈ L, S.freq U f i y ≤ S.freq U f i x := by
    induction L with
    | nil => exact ⟨x0,by simp⟩
    | cons a l ih =>
      obtain ⟨x,hx⟩ := ih
      rcases Nat.le_total (S.freq U f i a) (S.freq U f i x) with h|h
      · exact ⟨x,List.forall_mem_cons.mpr ⟨h,hx⟩⟩
      · exact ⟨a,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun y hy => Nat.le_trans (hx y hy) h⟩⟩
  obtain ⟨pick,hp⟩ := Classical.axiomOfChoice (fun i => aux i S.pts.xs)
  exact ⟨pick,fun i y => hp i y (S.pts.all y)⟩

variable (f : G) (pick : I → X)
def high (i : I) := U.xs.length < 2*S.freq U f i (pick i)
def center (x : X) := ∃ i, S.high U f pick i ∧ pick i = x
def missing (g : G) := S.ids.num (fun i => S.high U f pick i ∧ ¬ S.aligned f g i (pick i))
def unassigned := S.ids.num (fun i => ¬ S.high U f pick i)
def marginal (x : X) := U.num (fun g => S.region g x)

theorem unassigned_point (hmax : S.maximizing U f pick) {i : I}
    (hi : ¬ S.high U f pick i) (x : X) : 2*S.freq U f i x ≤ U.xs.length := by
  unfold high at hi
  have := hmax i x
  omega

theorem distinct {i j : I} (hi : S.high U f pick i) (hj : S.high U f pick j)
    (he : pick i = pick j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have ht : S.freq U f i (pick i) + S.freq U f j (pick i) ≤ U.xs.length :=
    U.disjoint_bound (fun _ a b => ne (S.aligned_unique a b))
  unfold high at hi hj
  rw [← he] at hj
  omega

/-- Transfer a sum over the image of the high-frequency labels back to
    the labels. Weights may be arbitrary natural numbers. -/
theorem center_transfer (w : X → Nat) :
    S.pts.total (fun x => ind (S.center U f pick x) * w x) =
    S.ids.total (fun i => ind (S.high U f pick i) * w (pick i)) := by
  let R := fun i x => S.high U f pick i ∧ pick i = x
  have row (i) : S.pts.total (fun x => ind (R i x) * w x) =
      ind (S.high U f pick i) * w (pick i) := by
    have he (x) : ind (R i x) * w x = ind (x = pick i) *
        (ind (S.high U f pick i) * w (pick i)) := by
      by_cases h : x = pick i
      · subst x; simp [ind,R]
      · simp [ind,R,h,Ne.symm h]
    rw [funext he, S.pts.right]
    have ht : S.pts.total (fun x => ind (x=pick i)) = 1 :=
      Nat.le_antisymm (S.pts.uniq (P := fun x => x=pick i) (fun _ _ a b => a.trans b.symm))
        (S.pts.witness (P := fun x => x=pick i) (x := pick i) rfl)
    rw [ht,Nat.one_mul]
  have col (x) : S.ids.total (fun i => ind (R i x) * w x) =
      ind (S.center U f pick x) * w x := by
    rw [S.ids.right]
    have he : S.ids.num (fun i => R i x) = ind (S.center U f pick x) := by
      by_cases h : S.center U f pick x
      · rw [show ind (S.center U f pick x) = 1 by simp [ind,h]]
        obtain ⟨i,hi⟩ := h
        exact Nat.le_antisymm (S.ids.uniq (fun _ _ a b =>
          S.distinct U f pick a.1 b.1 (a.2.trans b.2.symm))) (S.ids.witness (x := i) hi)
      · rw [S.ids.zero (fun i hi => h ⟨i,hi⟩)]; simp [ind,h]
    exact congrArg (fun t => t*w x) he
  have hx := S.ids.swap S.pts (fun i x => ind (R i x) * w x)
  rw [funext row, funext col] at hx
  exact hx.symm

theorem center_count :
    S.pts.num (S.center U f pick) + S.unassigned U f pick = S.ids.xs.length := by
  have hh := S.center_transfer U f pick (fun _ => 1)
  simp only [Nat.mul_one] at hh
  unfold Domain.num
  rw [hh]
  exact S.ids.complement _

theorem missing_sum :
    U.total (S.missing U f pick) =
    S.ids.total (fun i => ind (S.high U f pick i) * (U.xs.length - S.freq U f i (pick i))) := by
  unfold missing Domain.num
  rw [U.swap S.ids (fun g i => ind (S.high U f pick i ∧ ¬ S.aligned f g i (pick i)))]
  apply congrArg S.ids.total
  funext i
  by_cases h : S.high U f pick i
  · simp only [h, true_and, show ind True = 1 by simp [ind], Nat.one_mul]
    have ht := U.complement (fun g => S.aligned f g i (pick i))
    simp only [Domain.num] at ht
    simp only [freq, Domain.num]
    omega
  · simp only [h,false_and]
    rw [U.constant]; simp [ind]

theorem missing_cost :
    U.xs.length * U.total (S.missing U f pick) ≤ 2*pairSum U (S.defect f) := by
  rw [S.missing_sum]
  unfold defect
  rw [pair_total]
  rw [← S.ids.left, ← S.ids.left]
  apply S.ids.mono
  intro i
  by_cases hi : S.high U f pick i
  · rw [show ind (S.high U f pick i) = 1 by simp [ind,hi],Nat.one_mul]
    exact S.high_cost U f i (pick i) hi
  · simp [ind,hi]

theorem outside_loss :
    S.pts.total (fun x => ind (S.center U f pick x) *
      (U.xs.length-S.marginal U x)) ≤ U.total (S.missing U f pick) := by
  rw [S.center_transfer U f pick (fun x => U.xs.length-S.marginal U x), S.missing_sum]
  apply S.ids.mono
  intro i
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_left
  apply U.num_mono
  rintro g ⟨j,_,a⟩
  exact ⟨j,a⟩

def outsideSquares :=
  S.pts.total (fun x => ind (¬ S.center U f pick x) * (S.marginal U x)^2)

def cubicLoss :=
  S.pts.total (fun x => (S.marginal U x)^2 * (U.xs.length - S.marginal U x))

private theorem difference_sq {n a : Nat} (ha : a ≤ n) :
    n^2 ≤ a^2 + 2*n*(n-a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  have he : (a+t)^2 + t^2 = a^2 + 2*(a+t)*t := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm t a]
    omega
  omega

theorem outside_sq_le :
    S.outsideSquares U f pick + U.xs.length^2 * S.pts.num (S.center U f pick) ≤
    S.totalSquares U + 2 * (U.xs.length * U.total (S.missing U f pick)) := by
  let n := U.xs.length
  let a := S.marginal U
  let H := S.center U f pick
  have he := S.pts.mono
    (f := fun x => ind (¬H x) * (a x)^2 + n^2 * ind (H x))
    (g := fun x => (a x)^2 + (2*n)*(ind (H x)*(n-a x))) (by
      intro x
      by_cases hx : H x
      · simp only [ind,hx,not_true_eq_false,if_true,if_false,Nat.zero_mul,
                   Nat.zero_add,Nat.mul_one,Nat.one_mul]
        exact difference_sq (U.num_bound _)
      · simp [ind,hx])
  rw [S.pts.add, S.pts.left (n^2), S.pts.add, S.pts.left (2*n)] at he
  rw [← Nat.mul_assoc 2]
  exact Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left _ (S.outside_loss U f pick)) _)

theorem cubic_le :
    S.cubicLoss U ≤ U.xs.length *
      (S.outsideSquares U f pick + U.xs.length * U.total (S.missing U f pick)) := by
  let n := U.xs.length
  let a := S.marginal U
  let H := S.center U f pick
  have he := S.pts.mono
    (f := fun x => (a x)^2 * (n-a x))
    (g := fun x => n*(ind (¬ H x)*(a x)^2) + n^2*(ind (H x)*(n-a x))) (by
      intro x
      by_cases hx : H x
      · simp only [ind,hx,not_true_eq_false,if_true,if_false,Nat.zero_mul,
                   Nat.zero_add,Nat.mul_zero,Nat.one_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (U.num_bound _) _)
      · simp only [ind,hx,not_false_eq_true,if_true,if_false,Nat.zero_mul,
                   Nat.add_zero,Nat.mul_zero,Nat.one_mul]
        rw [Nat.mul_comm n]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [S.pts.add,S.pts.left n,S.pts.left (n^2)] at he
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_two]
  exact Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left _ (S.outside_loss U f pick)) _)

/-- Estimates (centers). The denominator is N² for the first two
    inequalities and N³ for the cubic loss. -/
theorem centers (no : S.NoPacking)
    (hd : pairSum U (S.defect f) ≤ 17*S.lambdaNum U) :
    U.xs.length * U.total (S.missing U f pick) ≤ 34*S.lambdaNum U ∧
    S.outsideSquares U f pick + 2*U.xs.length^2 ≤
      U.xs.length^2 * S.unassigned U f pick + 69*S.lambdaNum U ∧
    S.cubicLoss U ≤ U.xs.length *
      (U.xs.length^2 * S.unassigned U f pick + 103*S.lambdaNum U) := by
  have h1 := S.missing_cost U f pick
  have h2 := S.outside_sq_le U f pick
  have hh := S.lambda_eq no U
  rw [← S.center_count U f pick, Nat.mul_add] at hh
  refine ⟨by omega,by omega,Nat.le_trans (S.cubic_le U f pick) ?_⟩
  apply Nat.mul_le_mul_left
  omega

/-- Every point appears in at most one aligned cell per partition. -/
theorem point_mass (x : X) :
    S.ids.total (fun i => S.freq U f i x) ≤ S.marginal U x := by
  unfold freq marginal Domain.num
  rw [S.ids.swap U (fun i g => ind (S.aligned f g i x))]
  apply U.mono
  intro g
  change S.ids.num (fun i => S.aligned f g i x) ≤ ind (S.region g x)
  by_cases hx : S.region g x
  · rw [show ind (S.region g x) = 1 by simp [ind,hx]]
    exact S.ids.uniq (fun _ _ a b => S.aligned_unique a b)
  · rw [S.ids.zero (by rintro _ ⟨j,_,c⟩; exact hx ⟨j,c⟩)]
    exact Nat.zero_le _

/-- At a chosen point its assigned label is the unique heaviest label. -/
theorem strict_heaviest {i j : I} (hi : S.high U f pick i) (hne : i ≠ j) :
    S.freq U f j (pick i) < S.freq U f i (pick i) := by
  have h : S.freq U f i (pick i) + S.freq U f j (pick i) ≤ U.xs.length :=
    U.disjoint_bound (fun _ a b => hne (S.aligned_unique a b))
  unfold high at hi
  omega

/-- When the pointwise maximizer is an unassigned label, that point
    lies outside H. This fact is used again in the second tilt. -/
theorem unassigned_avoids {i : I} {x : X}
    (hi : ¬ S.high U f pick i)
    (hw : ∀ j, S.freq U f j x ≤ S.freq U f i x) :
    ¬ S.center U f pick x := by
  rintro ⟨j,hj,rfl⟩
  have ne : j ≠ i := fun he => hi (he ▸ hj)
  exact Nat.not_le_of_lt (S.strict_heaviest U f pick hj ne) (hw j)

/-- In a union, membership at every point of an ordinary cell agrees
    with the choice of that cell. No restriction is needed elsewhere. -/
def consistent (g : G) (chosen : I → Prop) (word : X → Prop) :=
  ∀ i x, S.cell g i x → (chosen i ↔ word x)

private theorem trace_upper (g : G) (chosen : I → Prop) (word : X → Prop)
    (hw : S.consistent g chosen word) :
    S.pts.num (fun x => S.center U f pick x ∧ word x) ≤
      S.ids.num chosen + S.missing U f pick g := by
  let ok := fun x j => chosen j ∧ ∃ i, S.high U f pick i ∧ pick i = x ∧
      S.link f g i j ∧ S.cell g j x
  let gap := fun x i => S.high U f pick i ∧ pick i = x ∧ ¬S.aligned f g i (pick i)
  have good : S.pts.num (fun x => ∃ j, ok x j) ≤ S.ids.num chosen := by
    apply S.pts.charge S.ids _ ok (fun j => ind (chosen j)) (fun _ h => h)
    intro j
    by_cases hj : chosen j
    · rw [show ind (chosen j) = 1 by simp [ind,hj]]
      apply S.pts.uniq
      rintro x y ⟨_,i,_,a,li,c⟩ ⟨_,k,_,b,lk,_⟩
      have he : i = k := S.aligned_unique (f := f) (g := g)
        (x := x) ⟨j,li,c⟩ ⟨j,lk,c⟩
      subst k
      exact a.symm.trans b
    · rw [S.pts.zero (fun _ h => hj h.1)]
      exact Nat.zero_le _
  have miss : S.pts.num (fun x => ∃ i, gap x i) ≤ S.missing U f pick g := by
    apply S.pts.charge S.ids _ gap
      (fun i => ind (S.high U f pick i ∧ ¬S.aligned f g i (pick i))) (fun _ h => h)
    intro i
    by_cases hi : S.high U f pick i ∧ ¬S.aligned f g i (pick i)
    · rw [show ind (S.high U f pick i ∧ ¬S.aligned f g i (pick i)) = 1 by simp [ind,hi]]
      exact S.pts.uniq (fun _ _ a b => a.2.1.symm.trans b.2.1)
    · rw [S.pts.zero (fun _ h => hi ⟨h.1,h.2.2⟩)]
      exact Nat.zero_le _
  refine Nat.le_trans ?_ (Nat.add_le_add good miss)
  unfold Domain.num
  rw [← S.pts.add]
  apply S.pts.mono
  intro x
  by_cases h : S.center U f pick x ∧ word x
  · obtain ⟨i,hi,hx⟩ := h.1
    by_cases hh : S.aligned f g i (pick i)
    · obtain ⟨j,hl,hc⟩ := hh
      rw [hx] at hc
      have e : ∃ j, ok x j := ⟨j,(hw j x hc).mpr h.2,i,hi,hx,hl,hc⟩
      simp [ind,e,h]
    · have e : ∃ i, gap x i := ⟨i,hi,hx,hh⟩
      simp [ind,e,h]
  · simp [ind,h]

/-- The trace sign-sum on H, written as twice the number of positive
    coordinates minus the entire size of H. -/
def traceSigns (word : X → Prop) : Int :=
  2*(S.pts.num (fun x => S.center U f pick x ∧ word x) : Int)
    - (S.pts.num (S.center U f pick) : Int)

/-- The residual sign sum R(X) in (uncanceled). -/
def residual (chosen : I → Prop) (word : X → Prop) : Int :=
  2*(S.ids.num chosen : Int) - (S.ids.xs.length : Int) - S.traceSigns U f pick word

theorem uncanceled (g : G) (chosen : I → Prop) (word : X → Prop)
    (hw : S.consistent g chosen word) :
    (S.residual U f pick chosen word).natAbs ≤
      S.unassigned U f pick + 2*S.missing U f pick g := by
  have hp := S.trace_upper U f pick g chosen word hw
  have hn := S.trace_upper U f pick g (fun i => ¬chosen i) (fun x => ¬word x)
    (fun i x c => not_congr (hw i x c))
  have hi := S.ids.complement chosen
  have hh := S.center_count U f pick
  have hc : S.pts.num (fun x => S.center U f pick x ∧ word x) +
      S.pts.num (fun x => S.center U f pick x ∧ ¬word x) =
      S.pts.num (S.center U f pick) := by
    unfold Domain.num
    rw [← S.pts.add]
    apply congrArg S.pts.total
    funext x
    by_cases h : word x <;> simp [ind,h]
  dsimp only at hn
  rcases Int.natAbs_eq (S.residual U f pick chosen word) with hr|hr <;>
    unfold residual traceSigns at hr ⊢ <;> omega

/-- A joint choice of anchor and centers. -/
theorem centers_exists (no : S.NoPacking) (g0 : G) (x0 : X) :
    ∃ (f : G) (pick : I → X), S.maximizing U f pick ∧
      pairSum U (S.defect f) ≤ 17*S.lambdaNum U ∧
      U.xs.length * U.total (S.missing U f pick) ≤ 34*S.lambdaNum U ∧
      S.outsideSquares U f pick + 2*U.xs.length^2 ≤
        U.xs.length^2 * S.unassigned U f pick + 69*S.lambdaNum U ∧
      S.cubicLoss U ≤ U.xs.length *
        (U.xs.length^2 * S.unassigned U f pick + 103*S.lambdaNum U) := by
  obtain ⟨f,_,hd,_⟩ := S.deficits no U g0
  obtain ⟨pick,hp⟩ := S.choose_centers U f x0
  exact ⟨f,pick,hp,hd,S.centers U f pick no hd⟩

end System
end
end Diagonal.Alignment
