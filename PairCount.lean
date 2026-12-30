import Std

namespace PairCount

/-! Integer coefficient bounds for pair-avoiding subsets.
The two weights are u (absent) and v (present), so the tilt is v/u.
All point-mass bounds are squared to avoid division and square roots. -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, r + 1 => binom d (r + 1) + binom d r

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

private theorem fair_step (n k : Nat) :
    ∃ h : Nat, (n/2+1) * binom (n+1) k ≤ (n+1) * binom n h := by
  cases k with
  | zero =>
    have h0 : binom n 0 = 1 := by cases n <;> rfl
    exact ⟨0, by simp only [binom, h0, Nat.mul_one]; omega⟩
  | succ k =>
    have h := binom_step n k
    by_cases hk : n/2+1 ≤ k+1
    · exact ⟨k, by rw [← h]; exact Nat.mul_le_mul_right _ hk⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      have e : r * binom (n+1) (k+1) = (n+1) * binom n (k+1) := by
        rw [binom] at h ⊢
        grind
      exact ⟨k+1, by rw [← e]; exact Nat.mul_le_mul_right _ (by omega)⟩

private theorem fair_factor (n : Nat) :
    (n+2+(n+1)%2) * (n+1)^2 ≤ (n/2+1)^2 * 4 * (n+1+n%2) := by
  let t := n/2
  change (n+2+(n+1)%2) * (n+1)^2 ≤ (t+1)^2 * 4 * (n+1+n%2)
  by_cases h : n = t + t
  · rw [show (n+1)%2 = 1 by omega, show n%2 = 0 by omega, h]
    grind
  · rw [show (n+1)%2 = 0 by omega, show n%2 = 1 by omega, show n = t+t+1 by omega]
    grind

private theorem fair_aux (n k : Nat) :
    (n+1+n%2) * binom n k ^ 2 ≤ 4^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    obtain ⟨h, hh⟩ := fair_step n k
    apply Nat.le_of_mul_le_mul_left (c := (n/2+1)^2) _ (Nat.pow_pos (by omega))
    calc
      (n/2+1)^2 * ((n+2+(n+1)%2) * binom (n+1) k ^ 2)
          = (n+2+(n+1)%2) * ((n/2+1) * binom (n+1) k)^2 := by
            rw [Nat.mul_pow, Nat.mul_left_comm]
      _ ≤ (n+2+(n+1)%2) * ((n+1) * binom n h)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
      _ = (n+2+(n+1)%2) * (n+1)^2 * binom n h ^ 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (n/2+1)^2 * 4 * (n+1+n%2) * binom n h ^ 2 := Nat.mul_le_mul_right _ (fair_factor n)
      _ = (n/2+1)^2 * 4 * ((n+1+n%2) * binom n h ^ 2) := Nat.mul_assoc _ _ _
      _ ≤ (n/2+1)^2 * 4 * 4^n := Nat.mul_le_mul_left _ (ih h)
      _ = (n/2+1)^2 * 4^(n+1) := by rw [Nat.pow_succ 4 n, Nat.mul_assoc, Nat.mul_comm 4]

theorem fair_point (n k : Nat) : (n+1) * binom n k ^ 2 ≤ 4^n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (fair_aux n k)

/-- Cauchy–Schwarz for the sum of two nonnegative terms. -/
private theorem square_add {D a b c d e f : Nat}
    (h : D*a^2 ≤ b*c) (h' : D*d^2 ≤ e*f) :
    D*(a+d)^2 ≤ (b+e)*(c+f) := by
  have amgm (x y : Nat) : 4*x*y ≤ (x+y)^2 := by
    rcases Nat.le_total x y with hxy | hxy
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hxy
      rw [ht]
      have eq : (x+(x+t))^2 = 4*x*(x+t) + t^2 := by grind
      omega
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hxy
      rw [ht]
      have eq : (y+t+y)^2 = 4*(y+t)*y + t^2 := by grind
      omega
  have cross : 2*D*a*d ≤ b*f+e*c := by
    have hs : (2*D*a*d)^2 ≤ (b*f+e*c)^2 := by
      calc
        (2*D*a*d)^2 = 4*(D*a^2)*(D*d^2) := by grind
        _ ≤ 4*(b*c)*(e*f) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) h'
        _ = 4*(b*f)*(e*c) := by grind
        _ ≤ (b*f+e*c)^2 := amgm _ _
    exact Nat.le_of_not_gt (fun ha => Nat.not_lt_of_ge hs (Nat.pow_lt_pow_left ha (by decide)))
  calc
    D*(a+d)^2 = D*a^2 + D*d^2 + 2*D*a*d := by grind
    _ ≤ b*c + e*f + (b*f+e*c) := Nat.add_le_add (Nat.add_le_add h h') cross
    _ = (b+e)*(c+f) := by grind

private theorem square_scale {D a b c : Nat} (h : D*a^2 ≤ b*c) (p : Nat) :
    D*(p*a)^2 ≤ p*b*(p*c) := by
  calc
    D*(p*a)^2 = p^2*(D*a^2) := by grind
    _ ≤ p^2*(b*c) := Nat.mul_le_mul_left _ h
    _ = p*b*(p*c) := by grind

private theorem square_linear {D a b z : Nat} (ha : D*a^2 ≤ z) (hb : D*b^2 ≤ z) (p r : Nat) :
    D*(p*a+r*b)^2 ≤ (p+r)^2*z := by
  have aux := square_add (square_scale (b:=1) (c:=z) (a:=a) (D:=D) (by simpa using ha) p)
    (square_scale (b:=1) (c:=z) (a:=b) (D:=D) (by simpa using hb) r)
  exact Nat.le_trans aux (by simp only [Nat.mul_one, ← Nat.add_mul, Nat.pow_two, Nat.mul_assoc]; exact Nat.le_refl _)

/-! Expand u+vX as w+v(1+X), where w=u-v. The argument s records
the number of fair factors already present. A common denominator D
lets us compute the mean of 1/(s+1) using just natural numbers. -/

private def mix (w v : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => f s
  | n+1, s => w * mix w v f n s + v * mix w v f n (s+1)

private theorem common (n : Nat) :
    ∃ D : Nat, 0 < D ∧ ∀ s ≤ n, (s+1) ∣ D := by
  induction n with
  | zero => exact ⟨1, by decide, fun s h => by simp [Nat.eq_zero_of_le_zero h]⟩
  | succ n ih =>
    obtain ⟨D, hd, h⟩ := ih
    refine ⟨(n+2)*D, Nat.mul_pos (by omega) hd, ?_⟩
    intro s hs
    by_cases hle : s ≤ n
    · exact Nat.dvd_trans (h s hle) (Nat.dvd_mul_left _ _)
    · rw [show s = n+1 by omega]
      exact Nat.dvd_mul_right _ _

private def moment (w v D : Nat) :=
  mix w v (fun s => 2^s * (D / (s+1)))

private theorem moment_step (w v D n s : Nat) :
    moment w v D (n+1) s = w * moment w v D n s + v * moment w v D n (s+1) := rfl

private theorem moment_base (w v D s : Nat) (hd : (s+1) ∣ D) :
    (s+1) * moment w v D 0 s = 2^s * D := by
  change (s+1) * (2^s * (D / (s+1))) = _
  rw [Nat.mul_left_comm, Nat.mul_div_cancel' hd]

/-- A discrete integration by parts identity. -/
private theorem moment_aux (w v D n s : Nat) (hd : ∀ t ≤ n+s+1, (t+1) ∣ D) :
    (s+1) * moment w v D (n+1) s + (n+1)*v * moment w v D n (s+1) =
      2^s * D * (w+2*v)^(n+1) := by
  induction n generalizing s with
  | zero =>
    have h := moment_base w v D s (hd s (by omega))
    have h' := moment_base w v D (s+1) (hd (s+1) (by omega))
    rw [Nat.pow_succ 2 s] at h'
    rw [moment_step, Nat.pow_one]
    grind
  | succ n ih =>
    have h := ih s (fun t ht => hd t (by omega))
    have h' := ih (s+1) (fun t ht => hd t (by omega))
    rw [Nat.pow_succ 2 s] at h'
    rw [moment_step, moment_step w v D n (s+1), Nat.pow_succ (w+2*v) (n+1)]
    rw [moment_step w v D n (s+1)] at h'
    grind

private theorem moment_sum (w v D n : Nat) (hd : ∀ t ≤ n, (t+1) ∣ D) :
    2*v*(n+1) * moment w v D n 0 + D * w^(n+1) = D * (w+2*v)^(n+1) := by
  induction n with
  | zero =>
    have h := moment_base w v D 0 (hd 0 (by decide))
    rw [Nat.pow_one, Nat.pow_one]
    simp only [Nat.pow_zero, Nat.one_mul] at h
    grind
  | succ n ih =>
    have h := ih (fun t ht => hd t (by omega))
    have h' := moment_aux w v D n 0 (fun t ht => hd t (by omega))
    rw [moment_step] at h' ⊢
    rw [Nat.pow_succ w (n+1), Nat.pow_succ (w+2*v) (n+1)]
    simp only [Nat.pow_zero, Nat.one_mul] at h'
    grind

private def fairMix (w v n s k : Nat) :=
  mix w v (fun t => binom t k) n s

private theorem mix_bound (w v D n s k : Nat) (hd : ∀ t ≤ n+s, (t+1) ∣ D) :
    D*(fairMix w v n s k)^2 ≤ 2^s * (w+2*v)^n * moment w v D n s := by
  induction n generalizing s with
  | zero =>
    change D*(binom s k)^2 ≤ _
    rw [Nat.pow_zero, Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left (c := s+1) _ (by omega)
    calc
      (s+1) * (D * binom s k ^ 2) = D * ((s+1) * binom s k ^ 2) := Nat.mul_left_comm _ _ _
      _ ≤ D * 4^s := Nat.mul_le_mul_left _ (fair_point s k)
      _ = 2^s * ((s+1) * moment w v D 0 s) := by
        rw [moment_base _ _ _ _ (hd s (by omega)), show 4 = 2*2 by decide, Nat.mul_pow]
        grind
      _ = (s+1) * (2^s * moment w v D 0 s) := Nat.mul_left_comm _ _ _
  | succ n ih =>
    have h := square_scale (ih s (fun t ht => hd t (by omega))) w
    have h' := square_scale (ih (s+1) (fun t ht => hd t (by omega))) v
    have hc := square_add h h'
    have eq : w * (2^s * (w+2*v)^n) + v * (2^(s+1) * (w+2*v)^n) =
        2^s * (w+2*v)^(n+1) := by
      rw [Nat.pow_succ 2 s, Nat.pow_succ (w+2*v) n]
      grind
    rw [eq, ← moment_step] at hc
    exact hc

private theorem mix_point (w v n k : Nat) :
    2*v*(n+1) * fairMix w v n 0 k ^ 2 ≤ (w+2*v) * ((w+2*v)^n)^2 := by
  obtain ⟨D, hpos, hd⟩ := common n
  have h := mix_bound w v D n 0 k (fun t ht => hd t ht)
  simp only [Nat.pow_zero, Nat.one_mul] at h
  have h' : 2*v*(n+1) * moment w v D n 0 ≤ D * (w+2*v)^(n+1) :=
    Nat.le.intro (moment_sum w v D n hd)
  apply Nat.le_of_mul_le_mul_left (c := D) _ hpos
  calc
    D * (2*v*(n+1) * fairMix w v n 0 k ^ 2) =
        2*v*(n+1) * (D * fairMix w v n 0 k ^ 2) := Nat.mul_left_comm _ _ _
    _ ≤ 2*v*(n+1) * ((w+2*v)^n * moment w v D n 0) := Nat.mul_le_mul_left _ h
    _ = (w+2*v)^n * (2*v*(n+1) * moment w v D n 0) := Nat.mul_left_comm _ _ _
    _ ≤ (w+2*v)^n * (D * (w+2*v)^(n+1)) := Nat.mul_le_mul_left _ h'
    _ = D * ((w+2*v) * ((w+2*v)^n)^2) := by
      rw [Nat.pow_succ (w+2*v) n]
      grind

/-! Iteration of the coefficient recurrence for multiplication by u+vX. -/
private def shift (u v : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => u * f 0
  | k+1 => u * f (k+1) + v * f k

def coin (u v : Nat) : Nat → Nat → Nat
  | 0 => binom 0
  | n+1 => shift u v (coin u v n)

/-- Coefficient of X^k in (u+vX)^n (u+2vX)^j. -/
def coeff (u v n : Nat) : Nat → Nat → Nat
  | 0 => coin u v n
  | j+1 => shift u (2*v) (coeff u v n j)

/-- Number of subsets of size at most b from n singletons and j pairs,
with the empty set and either individual element allowed on each pair. -/
def count (n j : Nat) : Nat → Nat
  | 0 => coeff 1 1 n j 0
  | b+1 => count n j b + coeff 1 1 n j (b+1)

private theorem fairMix_step (w v n s k : Nat) :
    fairMix w v (n+1) s k = w * fairMix w v n s k + v * fairMix w v n (s+1) k := rfl

private theorem fairMix_extra (w v n s k : Nat) :
    fairMix w v n (s+1) k = shift 1 1 (fairMix w v n s) k := by
  induction n generalizing s with
  | zero =>
    cases k with
    | zero => cases s <;> rfl
    | succ k => simp [fairMix, mix, shift, binom]
  | succ n ih =>
    rw [fairMix_step, ih s, ih (s+1)]
    cases k <;> simp only [shift, fairMix_step] <;> grind

private theorem coin_mix (w v n k : Nat) :
    coin (w+v) v n k = fairMix w v n 0 k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [coin, fairMix_step, fairMix_extra]
    cases k <;> simp only [shift, ih] <;> grind

/-- Squared point-mass bound for all integer tilts with v ≤ u. -/
theorem coin_bound (u v n k : Nat) (h : v ≤ u) :
    2*v*(n+1) * coin u v n k ^ 2 ≤ (u+v) * ((u+v)^n) ^ 2 := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h
  rw [hw, Nat.add_comm v w, coin_mix, show w+v+v = w+2*v by omega]
  exact mix_point w v n k

/-- Multiplying by the pair factors preserves the normalized mass bound. -/
theorem coeff_bound (u v n j k : Nat) (h : v ≤ u) :
    2*v*(n+1) * coeff u v n j k ^ 2 ≤ (u+v) * ((u+v)^n * (u+2*v)^j)^2 := by
  induction j generalizing k with
  | zero =>
    rw [coeff, Nat.pow_zero, Nat.mul_one]
    exact coin_bound u v n k h
  | succ j ih =>
    let z := (u+v) * ((u+v)^n * (u+2*v)^j)^2
    have step : 2*v*(n+1) * coeff u v n (j+1) k ^ 2 ≤ (u+2*v)^2 * z := by
      cases k with
      | zero =>
        have h0 : 2*v*(n+1) * 0^2 ≤ z := by simp
        simpa only [coeff, shift, Nat.mul_zero, Nat.add_zero, z] using
          square_linear (ih 0) h0 u (2*v)
      | succ k => exact square_linear (ih (k+1)) (ih k) u (2*v)
    refine Nat.le_trans step ?_
    unfold z
    rw [Nat.pow_succ (u+2*v) j]
    exact Nat.le_of_eq (by grind)

/-! Undo the tilt and sum over degrees up to the cutoff. -/
private theorem shift_tilt {u v m : Nat} {f g : Nat → Nat}
    (h : ∀ k, v^k * f k * u^m = u^k * g k) (t k : Nat) :
    v^k * shift 1 t f k * u^(m+1) = u^k * shift u (t*v) g k := by
  cases k with
  | zero =>
    have h0 := h 0
    simp only [Nat.pow_zero, Nat.one_mul, shift, Nat.pow_succ u m] at h0 ⊢
    grind
  | succ k =>
    have h0 := h k
    have h1 := h (k+1)
    simp only [shift, Nat.pow_succ u m, Nat.pow_succ u k, Nat.pow_succ v k] at h1 ⊢
    grind

private theorem coin_tilt (u v n k : Nat) :
    v^k * coin 1 1 n k * u^n = u^k * coin u v n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coin, binom]
  | succ n ih =>
    simp only [coin]
    simpa only [Nat.one_mul] using shift_tilt ih 1 k

theorem coeff_tilt (u v n j k : Nat) :
    v^k * coeff 1 1 n j k * u^(n+j) = u^k * coeff u v n j k := by
  induction j generalizing k with
  | zero => exact coin_tilt u v n k
  | succ j ih => exact shift_tilt ih 2 k

/-- A finite geometric sum, bounded by a single weighted coefficient. -/
private theorem truncate (u v n j b : Nat) (h : v ≤ u) :
    ∃ k ≤ b, (u-v) * v^b * count n j b * u^(n+j) ≤ u * u^b * coeff u v n j k := by
  induction b with
  | zero =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rw [count, Nat.mul_assoc (u-v) (v^0), Nat.mul_assoc (u-v), coeff_tilt, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le u v))
  | succ b ih =>
    obtain ⟨k, hk, hp⟩ := ih
    obtain ⟨l, hl, hi, hi'⟩ : ∃ l ≤ b+1, coeff u v n j k ≤ coeff u v n j l ∧
        coeff u v n j (b+1) ≤ coeff u v n j l := by
      rcases Nat.le_total (coeff u v n j k) (coeff u v n j (b+1)) with h0 | h0
      · exact ⟨b+1, Nat.le_refl _, h0, Nat.le_refl _⟩
      · exact ⟨k, by omega, Nat.le_refl _, h0⟩
    refine ⟨l, hl, ?_⟩
    have he := coeff_tilt u v n j (b+1)
    have hs : v + (u-v) = u := by omega
    calc
      (u-v) * v^(b+1) * count n j (b+1) * u^(n+j) =
          v * ((u-v) * v^b * count n j b * u^(n+j)) +
          (u-v) * (u^(b+1) * coeff u v n j (b+1)) := by
            rw [count, ← he, Nat.pow_succ v b]
            grind
      _ ≤ v * (u * u^b * coeff u v n j l) +
          (u-v) * (u^(b+1) * coeff u v n j l) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ hi)))
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi'))
      _ = u * u^(b+1) * coeff u v n j l := by
        rw [Nat.pow_succ u b]
        grind

/-- These four recurrences identify count with the subset count by
deleting a pair or, in the absence of pairs, one free point. -/
theorem count_empty (b : Nat) : count 0 0 b = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [count, ih, coeff, coin, binom, Nat.add_zero]

theorem count_zero (n j : Nat) : count n j 0 = 1 := by
  have h : coin 1 1 n 0 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [coin, shift, Nat.one_mul, ih]
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [count] at ih
    simp only [count, coeff, shift, Nat.one_mul, ih]

theorem count_single (n b : Nat) :
    count (n+1) 0 (b+1) = count n 0 (b+1) + count n 0 b := by
  induction b with
  | zero =>
    have h0 : coin 1 1 n 0 = 1 := count_zero n 0
    rw [count.eq_2]
    conv => rhs; lhs; rw [count.eq_2]
    simp only [count_zero, coeff, coin, shift, Nat.one_mul, h0]
    omega
  | succ b ih =>
    rw [count, ih]
    conv => rhs; lhs; rw [count]
    rw [count.eq_2 n 0 b]
    simp only [coeff, coin, shift, Nat.one_mul]
    omega

theorem count_pair (n j b : Nat) :
    count n (j+1) (b+1) = count n j (b+1) + 2 * count n j b := by
  induction b with
  | zero =>
    have h0 : coeff 1 1 n j 0 = 1 := count_zero n j
    rw [count.eq_2]
    conv => rhs; lhs; rw [count.eq_2]
    simp only [count_zero, coeff, shift, Nat.one_mul, h0, Nat.mul_one]
    omega
  | succ b ih =>
    rw [count, ih]
    conv => rhs; lhs; rw [count]
    rw [count.eq_2 n j b]
    simp only [coeff, shift, Nat.one_mul, Nat.mul_one]
    omega

/-- Pair estimate for rational x=v/u, with n free points, j disjoint
forbidden pairs, and size cutoff b. All denominators are cleared. -/
theorem pair_bound (u v n j b : Nat) (_hv : 0 < v) (hu : v < u) :
    2*v*(n+1) * ((u-v) * v^b * count n j b * u^(n+j))^2 ≤
      (u+v) * (u * u^b * ((u+v)^n * (u+2*v)^j))^2 := by
  have h : v ≤ u := by omega
  obtain ⟨k, _, hk⟩ := truncate u v n j b h
  have hp := coeff_bound u v n j k h
  calc
    2*v*(n+1) * ((u-v) * v^b * count n j b * u^(n+j))^2 ≤
        2*v*(n+1) * (u * u^b * coeff u v n j k)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = (u * u^b)^2 * (2*v*(n+1) * coeff u v n j k ^ 2) := by
      rw [Nat.mul_pow, Nat.mul_left_comm]
    _ ≤ (u * u^b)^2 * ((u+v) * ((u+v)^n * (u+2*v)^j)^2) := Nat.mul_le_mul_left _ hp
    _ = (u+v) * (u * u^b * ((u+v)^n * (u+2*v)^j))^2 := by
      rw [Nat.mul_left_comm, Nat.mul_pow (u * u^b)]

/-- In the paper n=m-2j and d ≤ 2n. -/
theorem pair_bound_d (u v n j b d : Nat) (hv : 0 < v) (hu : v < u) (hd : d ≤ 2*n) :
    v*d * ((u-v) * v^b * count n j b * u^(n+j))^2 ≤
      (u+v) * (u * u^b * ((u+v)^n * (u+2*v)^j))^2 := by
  have hs : v*d ≤ 2*v*(n+1) := by
    rw [Nat.mul_comm 2 v, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hs) (pair_bound u v n j b hv hu)

end PairCount
