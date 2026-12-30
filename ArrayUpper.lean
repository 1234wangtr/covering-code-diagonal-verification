import Std

namespace Diagonal

def TwoHits (q n m : Nat) (C : Fin m → Fin n → Fin q) : Prop :=
  ∀ y : Fin n → Fin q, ∃ i : Fin m, ∃ j k : Fin n,
    j ≠ k ∧ C i j = y j ∧ C i k = y k

/-! Pascal recursion and an explicit indexing of a constant-weight layer. -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, r + 1 => binom d (r + 1) + binom d r

def weight : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d + 1, f => (f 0).toNat + weight (fun i : Fin d => f i.succ)

/-- Index the columns first by head bit, then by the smaller layer. -/
def layer : (d r : Nat) → Fin (binom d r) → Fin d → Bool
  | 0, _, _ => Fin.elim0
  | _ + 1, 0, _ => fun _ => false
  | d + 1, r + 1, i =>
    Fin.addCases (motive := fun _ => Fin (d + 1) → Bool)
      (fun j => Fin.cases false (layer d (r + 1) j))
      (fun j => Fin.cases true (layer d r j)) i

private theorem weight_nil (d : Nat) : weight (fun _ : Fin d => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [weight, ih]

private theorem weight_cons {d : Nat} (b : Bool) (f : Fin d → Bool) :
    weight (Fin.cases (motive := fun _ => Bool) b f) = b.toNat + weight f := by
  simp only [weight, Fin.cases_succ, Fin.cases_zero]

private theorem layer_left (d r : Nat) (j : Fin (binom d (r+1))) :
    layer (d+1) (r+1) (Fin.castAdd (binom d r) j) =
      Fin.cases (motive := fun _ => Bool) false (layer d (r+1) j) := by
  rw [layer, Fin.addCases_left]

private theorem layer_right (d r : Nat) (j : Fin (binom d r)) :
    layer (d+1) (r+1) (Fin.natAdd (binom d (r+1)) j) =
      Fin.cases (motive := fun _ => Bool) true (layer d r j) := by
  rw [layer, Fin.addCases_right]

theorem layer_weight (d r : Nat) (i : Fin (binom d r)) :
    weight (layer d r i) = r := by
  induction d generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => exact Fin.elim0 i
  | succ d ih =>
    cases r with
    | zero => exact weight_nil (d+1)
    | succ r =>
      change Fin (binom d (r+1) + binom d r) at i
      cases i using Fin.addCases with
      | left j => rw [layer_left, weight_cons, ih]; simp
      | right j => rw [layer_right, weight_cons, ih]; simp [Nat.add_comm]

private theorem tail_eq {d : Nat} {b : Bool} {f g : Fin d → Bool}
    (h : Fin.cases (motive := fun _ => Bool) b f =
         Fin.cases (motive := fun _ => Bool) b g) : f = g := by
  funext i
  simpa only [Fin.cases_succ] using congrFun h i.succ

private theorem singleton_unique (i j : Fin 1) : i = j := by omega

theorem layer_injective (d r : Nat) : Function.Injective (layer d r) := by
  induction d generalizing r with
  | zero =>
    intro i j _
    cases r with
    | zero => exact singleton_unique i j
    | succ r => exact Fin.elim0 i
  | succ d ih =>
    cases r with
    | zero =>
      intro i j _
      exact singleton_unique i j
    | succ r =>
      intro i j
      change Fin (binom d (r+1) + binom d r) at i j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;> intro h
      · rw [layer_left, layer_left] at h
        exact congrArg (Fin.castAdd _) (ih _ (tail_eq h))
      · rw [layer_left, layer_right] at h
        have bad := congrFun h 0
        simp at bad
      · rw [layer_right, layer_left] at h
        have bad := congrFun h 0
        simp at bad
      · rw [layer_right, layer_right] at h
        exact congrArg (Fin.natAdd _) (ih _ (tail_eq h))

/-- Inclusion with the same weight forces equality. -/
private theorem weight_compare {d : Nat} (f g : Fin d → Bool)
    (h : ∀ i, f i = true → g i = true) :
    weight f ≤ weight g ∧ (weight f = weight g → f = g) := by
  induction d with
  | zero => exact ⟨Nat.le_refl 0, fun _ => funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    let f' := fun i : Fin d => f i.succ
    let g' := fun i : Fin d => g i.succ
    obtain ⟨hle, heq⟩ := ih f' g' (fun i => h i.succ)
    have hbit := h 0
    have le : (f 0).toNat ≤ (g 0).toNat := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp_all
    change (f 0).toNat + weight f' ≤ (g 0).toNat + weight g' ∧
      ((f 0).toNat + weight f' = (g 0).toNat + weight g' → f = g)
    refine ⟨Nat.add_le_add le hle, ?_⟩
    intro e
    have ebit : (f 0).toNat = (g 0).toNat := by omega
    have etail : f' = g' := heq (by omega)
    funext i
    cases i using Fin.cases with
    | zero => cases hf : f 0 <;> cases hg : g 0 <;> simp_all
    | succ i => exact congrFun etail i

theorem layer_complete (d r : Nat) (f : Fin d → Bool) (hf : weight f = r) :
    ∃ i, layer d r i = f := by
  induction d generalizing r with
  | zero =>
    have hr : r = 0 := hf.symm
    rw [hr]
    exact ⟨⟨0, by decide⟩, funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    cases r with
    | zero =>
      have e := (weight_compare (fun _ : Fin (d+1) => false) f
        (by simp)).2 (by rw [weight_nil, hf])
      exact ⟨⟨0, by simp [binom]⟩, e⟩
    | succ r =>
      let g := fun a : Fin d => f a.succ
      change (f 0).toNat + weight g = r + 1 at hf
      cases h : f 0 with
      | false =>
        rw [h] at hf
        obtain ⟨j, hj⟩ := ih (r+1) g (by simpa using hf)
        refine ⟨Fin.castAdd (binom d r) j, ?_⟩
        rw [layer_left, hj]
        funext a
        cases a using Fin.cases <;> simp [h, g]
      | true =>
        rw [h] at hf
        obtain ⟨j, hj⟩ := ih r g (by simp only [Bool.toNat_true] at hf; omega)
        refine ⟨Fin.natAdd (binom d (r+1)) j, ?_⟩
        rw [layer_right, hj]
        funext a
        cases a using Fin.cases <;> simp [h, g]

/-- Every two distinct labels of a layer realize the ordered pair 1,0. -/
theorem layer_separates {d r : Nat} {i j : Fin (binom d r)} (diff : i ≠ j) :
    ∃ a, layer d r i a = true ∧ layer d r j a = false := by
  apply Classical.byContradiction
  intro fail
  have h (a : Fin d) (hi : layer d r i a = true) : layer d r j a = true := by
    cases he : layer d r j a with
    | true => rfl
    | false => exact False.elim (fail ⟨a, hi, he⟩)
  exact diff (layer_injective d r ((weight_compare _ _ h).2
    ((layer_weight d r i).trans (layer_weight d r j).symm)))


/-! An injective word on the diagonal alphabet uses every symbol. -/
private def dropOther {n : Nat} (a b : Fin (n+1)) (h : b ≠ a) : Fin n :=
  ⟨if b.val < a.val then b.val else b.val - 1, by
    have hv : b.val ≠ a.val := fun e => h (Fin.ext e)
    split <;> omega⟩

private theorem drop_inj {n : Nat} {a b c : Fin (n+1)} {hb : b ≠ a} {hc : c ≠ a}
    (e : dropOther a b hb = dropOther a c hc) : b = c := by
  have hb' : b.val ≠ a.val := fun he => hb (Fin.ext he)
  have hc' : c.val ≠ a.val := fun he => hc (Fin.ext he)
  have he := congrArg Fin.val e
  simp only [dropOther] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

private theorem ontoFin {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Function.Surjective f := by
  induction n with
  | zero => intro v; exact Fin.elim0 v
  | succ n ih =>
    have apart (i : Fin n) : f i.succ ≠ f 0 := fun e => Fin.succ_ne_zero i (hf e)
    let g (i : Fin n) := dropOther (f 0) (f i.succ) (apart i)
    have hg : Function.Injective g := by
      intro x y e
      exact Fin.succ_inj.mp (hf (drop_inj e))
    intro v
    by_cases hv : v = f 0
    · exact ⟨0, hv.symm⟩
    · obtain ⟨i, hi⟩ := ih g hg (dropOther (f 0) v hv)
      exact ⟨i.succ, drop_inj hi⟩

/-- The first q rows are constant, including the all-zero and all-one rows.
The last d rows read the binary columns in the chosen weight layer. -/
def diagonalCode (q d r : Nat) (hq : 2 ≤ q) (cap : q ≤ binom d r) :
    Fin (q + d) → Fin q → Fin q :=
  Fin.addCases (motive := fun _ => Fin q → Fin q)
    (fun i _ => i)
    (fun a j => if layer d r (Fin.castLE cap j) a then ⟨1, by omega⟩ else ⟨0, by omega⟩)

theorem diagonalCode_hits (q d r : Nat) (hq : 2 ≤ q) (cap : q ≤ binom d r) :
    TwoHits q q (q + d) (diagonalCode q d r hq cap) := by
  intro y
  by_cases hinj : Function.Injective y
  · obtain ⟨j, hj⟩ := ontoFin y hinj ⟨0, by omega⟩
    obtain ⟨k, hk⟩ := ontoFin y hinj ⟨1, by omega⟩
    have diff : j ≠ k := by
      intro he
      subst k
      have bad := congrArg Fin.val (hj.symm.trans hk)
      simp at bad
    have ne : Fin.castLE cap k ≠ Fin.castLE cap j := by
      intro he
      have h := congrArg Fin.val he.symm
      exact diff (Fin.ext h)
    obtain ⟨a, ha, hb⟩ := layer_separates ne
    refine ⟨Fin.natAdd q a, j, k, diff, ?_, ?_⟩
    · simp only [diagonalCode, Fin.addCases_right, hb, hj]
      rfl
    · simp only [diagonalCode, Fin.addCases_right, ha, hk]
      rfl
  · apply Classical.byContradiction
    intro impossible
    apply hinj
    intro j k e
    apply Classical.byContradiction
    intro ne
    refine impossible ⟨Fin.castAdd d (y j), j, k, ne, ?_, ?_⟩
    · simp only [diagonalCode, Fin.addCases_left]
    · simpa only [diagonalCode, Fin.addCases_left] using e

theorem array_upper (q d : Nat) (hq : 2 ≤ q) (cap : q ≤ binom d (d / 2)) :
    ∃ C, TwoHits q q (q + d) C :=
  ⟨diagonalCode q d (d / 2) hq cap, diagonalCode_hits q d (d / 2) hq cap⟩

/-- Adjacent binomial coefficients, with denominators cleared. -/
private theorem binom_step (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      have h0 : binom n 0 = 1 := by cases n <;> rfl
      simp only [binom, h0] at h ⊢
      omega
    | succ k =>
      have h := ih k
      have h' := ih (k+1)
      simp only [binom] at h h' ⊢
      grind

private theorem middle_odd (n : Nat) :
    (n+1) * binom (n+n+1) n = (n+n+1) * binom (n+n) n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := binom_step (n+1 + (n+1)) n
    rw [binom] at h
    rw [binom]
    grind

private theorem middle_even (n : Nat) :
    (n+1) * binom (n+1+(n+1)) (n+1) = 2 * (n+n+1) * binom (n+n) n := by
  rw [show n+1+(n+1) = n+n+1+1 by omega, binom_step]
  have h := middle_odd n
  grind

/-- The +1 makes the induction start at zero. The polynomial slack
in the induction step is exactly one after removing a factor of four. -/
private theorem central_even (n : Nat) :
    4^(n+n) ≤ (4*n+1) * binom (n+n) n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (Nat.pow_pos (by omega))
    have step : (n+1)^2 * 16 * (4*n+1) ≤ (4*(n+1)+1) * (2*(n+n+1))^2 := by
      grind
    calc
      (n+1)^2 * 4^(n+1+(n+1)) = (n+1)^2 * 16 * 4^(n+n) := by
        rw [show n+1+(n+1) = n+n+2 by omega, Nat.pow_add]
        grind
      _ ≤ (n+1)^2 * 16 * ((4*n+1) * binom (n+n) n ^ 2) := Nat.mul_le_mul_left _ ih
      _ = (n+1)^2 * 16 * (4*n+1) * binom (n+n) n ^ 2 := by simp only [Nat.mul_assoc]
      _ ≤ (4*(n+1)+1) * (2*(n+n+1))^2 * binom (n+n) n ^ 2 := Nat.mul_le_mul_right _ step
      _ = (4*(n+1)+1) * ((n+1) * binom (n+1+(n+1)) (n+1))^2 := by
        simp only [middle_even, Nat.mul_pow, Nat.mul_assoc]
      _ = (n+1)^2 * ((4*(n+1)+1) * binom (n+1+(n+1)) (n+1) ^ 2) := by
        rw [Nat.mul_pow, Nat.mul_left_comm]

private theorem central_odd (n : Nat) :
    4^(n+n+1) ≤ (4*n+5) * binom (n+n+1) n ^ 2 := by
  have ht : binom (n+1+(n+1)) (n+1) = 2 * binom (n+n+1) n := by
    apply Nat.eq_of_mul_eq_mul_left (n := n+1) (by omega)
    rw [middle_even]
    have h := middle_odd n
    grind
  have h := central_even (n+1)
  rw [ht, show 4 * (n+1) + 1 = 4*n+5 by omega,
      show n+1+(n+1) = n+n+1+1 by omega, Nat.pow_succ, Nat.mul_pow] at h
  rw [← Nat.mul_assoc, Nat.mul_right_comm] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

/-- The square of the middle-layer size has the required order for all d. -/
theorem central_lower (d : Nat) :
    4^d ≤ (2*d+3) * binom d (d/2) ^ 2 := by
  let n := d / 2
  have hd : d = n+n ∨ d = n+n+1 := by omega
  change 4^d ≤ (2*d+3) * binom d n ^ 2
  rcases hd with hd | hd
  · rw [hd]
    exact Nat.le_trans (central_even n) (Nat.mul_le_mul_right _ (by omega))
  · rw [hd]
    exact Nat.le_trans (central_odd n) (Nat.mul_le_mul_right _ (by omega))

theorem middle_capacity (q d : Nat) (h : (2*d+3) * q^2 ≤ 4^d) :
    q ≤ binom d (d/2) := by
  have hs := Nat.le_of_mul_le_mul_left (Nat.le_trans h (central_lower d)) (by omega)
  apply Nat.le_of_not_gt
  intro hq
  exact Nat.not_lt_of_ge hs (Nat.pow_lt_pow_left hq (by decide))

/-- A purely arithmetic sufficient condition for q+d rows. -/
theorem array_upper_quantitative (q d : Nat) (hq : 2 ≤ q)
    (h : (2*d+3) * q^2 ≤ 4^d) : ∃ C, TwoHits q q (q+d) C :=
  array_upper q d hq (middle_capacity q d h)

/-- The same conclusion with a uniform factor times d+1. -/
theorem array_upper_uniform (q d : Nat) (hq : 2 ≤ q)
    (h : 16 * (d+1) * q^2 ≤ 4^d) : ∃ C, TwoHits q q (q+d) C :=
  array_upper_quantitative q d hq (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h)

end Diagonal
