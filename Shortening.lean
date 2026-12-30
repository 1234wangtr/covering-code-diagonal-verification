import Std

/-! Section 5, two rounds for length q - 1. All bounds are finite.
The exponential reference scale A = 2^(H₂(1/4) d) is used only through
A^4 = 4^(4d)/3^(3d). Clearing powers and denominators avoids real arithmetic.
Block lists store excess sizes (block size minus two), so zeros are pairs. -/
namespace Diagonal.Shortening

/-- Numerator of z over 168. Truncating 3D-d at zero does not change the
    maximum because the other argument is nonnegative. -/
def z168 (d D : Nat) : Nat := min (56*D) (max (21*(3*D-d)) (32*d))
def firstCut (d D : Nat) : Nat := 2 + z168 d D / 168
def secondCut (D : Nat) : Nat := 2 + D / 4

theorem cut_bounds {d D : Nat} (hD : D ≤ d) :
    168 * D ≤ 5 * z168 d D ∧ 3 * z168 d D ≤ 168 * D ∧
    168 * (firstCut d D - 2) ≤ z168 d D ∧
    z168 d D < 168 * (firstCut d D - 1) ∧
    4 * (secondCut D - 2) ≤ D ∧ D < 4 * (secondCut D - 1) := by
  unfold firstCut secondCut z168
  omega

theorem cut_ranges {d D : Nat} (hD : D ≤ d) :
    (63*D ≤ 53*d → z168 d D = min (56*D) (32*d)) ∧
    (53*d < 63*D → z168 d D = 21*(3*D-d)) ∧
    (7*D ≤ 4*d → z168 d D = 56*D) ∧
    (4*d ≤ 7*D → 63*D ≤ 53*d → z168 d D = 32*d) := by
  unfold z168
  omega

theorem constants :
    2*15^3 = 6750 ∧ 13^4 = 28561 ∧ 2*15^3 < 13^4 ∧
    15^30 < 2^21 * 13^26 ∧ 3^63 < 2^100 ∧
    4^8 = 65536 ∧ 3^11 = 177147 ∧ 4^8 < 3^11 ∧
    4^4 * 15^2 * 27 = 3^5 * 16^2 * 25 ∧ 25 < 27 := by
  decide

private theorem excess_bound (u : List Nat) (a : Nat) (h : ∀ t ∈ u, a ≤ t) :
    u.length * a ≤ u.sum := by
  induction u with
  | nil => simp
  | cons t u ih =>
    have ht := h t (by simp)
    have hu := ih fun y hy => h y (by simp [hy])
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

theorem pair_count (v : List Nat) : v.length ≤ v.count 0 + v.sum := by
  induction v with
  | nil => simp
  | cons t v ih =>
    cases t <;> simp <;> omega

/-- After the first maximal matching, every unrepresented block is larger
    than the cutoff. The disjoint-block obstruction limits the represented
    count to s-3. This theorem takes those two facts as explicit hypotheses. -/
theorem first_survival {d D s : Nat} {u v : List Nat}
    (hd : d = D + s) (hs : 3 ≤ s)
    (hblocks : u.length + v.length = s) (htotal : u.sum + v.sum = D)
    (hrep : v.length ≤ s-3)
    (hlarge : ∀ t ∈ u, firstCut d D < 2+t) :
    3 ≤ u.length ∧ u.length ≤ 4 ∧ 3*z168 d D < 168*D ∧
    z168 d D = max (21*(3*D-d)) (32*d) ∧ 4*d < 7*D := by
  have h := excess_bound u (firstCut d D - 1) (fun t ht => by
    have := hlarge t ht
    omega)
  have h3 : 3 ≤ u.length := by omega
  have hu := Nat.mul_le_mul_right (firstCut d D - 1) h3
  have hc := cut_bounds (d := d) (D := D) (by omega)
  have h4 : u.length ≤ 4 := by
    apply Classical.byContradiction
    intro hn
    have h5 := Nat.mul_le_mul_right (firstCut d D - 1) (show 5 ≤ u.length by omega)
    omega
  have hstrict : 3*z168 d D < 168*D := by omega
  refine ⟨h3, h4, hstrict, ?_⟩
  unfold z168 at *
  omega

/-- A four-block witness supplies the recorded pairs for the second round.
    j is computed here as the actual number of pairs among its other blocks. -/
theorem four_blocks {d D s : Nat} {u v : List Nat}
    (hd : d = D + s) (hblocks : u.length + v.length = s)
    (htotal : u.sum + v.sum = D) (hu : u.length = 4)
    (hlarge : ∀ t ∈ u, firstCut d D < 2+t) :
    let j := v.count 0
    (∃ t ∈ u, 2+t ≤ secondCut D) ∧ 2*D < 2*u.sum+s ∧
    2*v.sum < s ∧ s < 2*j+8 ∧ j ≤ s-4 ∧
    D+8 ≤ d+s-2*j ∧ d < 2*(d+s-2*j) := by
  have hs := first_survival hd (by omega) hblocks htotal (by omega) hlarge
  have hf := excess_bound u (firstCut d D - 1) (fun t ht => by
    have := hlarge t ht
    omega)
  rw [hu] at hf
  have hc := cut_bounds (d := d) (D := D) (by omega)
  have hp := pair_count v
  have hj : v.count 0 ≤ v.length := List.count_le_length
  refine ⟨?_, by omega⟩
  apply Classical.byContradiction
  intro h
  have he := excess_bound u (secondCut D - 1) (fun t ht => by
    have hn : ¬ 2+t ≤ secondCut D := fun he => h ⟨t, ht, he⟩
    omega)
  rw [hu] at he
  omega

/-- Maximality in the second round rules out an eligible fourth block.
    The hypotheses also cover the case in which no second round is needed. -/
theorem after_two_rounds {d D s : Nat} {u v : List Nat}
    (hd : d = D + s) (hs : 3 ≤ s)
    (hblocks : u.length + v.length = s) (htotal : u.sum + v.sum = D)
    (hrep : v.length ≤ s-3)
    (hlarge : ∀ t ∈ u, firstCut d D < 2+t)
    (hclosed : u.length = 4 → ∀ t ∈ u, secondCut D < 2+t) :
    u.length = 3 ∧ v.length = s-3 ∧
    32*d ≤ z168 d D ∧ (∀ t ∈ u, firstCut d D + 1 ≤ 2+t) := by
  have hf := first_survival hd hs hblocks htotal hrep hlarge
  have hn : u.length ≠ 4 := by
    intro hu
    obtain ⟨⟨t, ht, he⟩, _⟩ := four_blocks hd hblocks htotal hu hlarge
    exact Nat.not_le_of_lt (hclosed hu t ht) he
  exact ⟨by omega, by omega, by omega, fun t ht => hlarge t ht⟩

/-- From the distinct-unions count, N survivors with one free block each
    have exponent strictly below 17d/21. -/
theorem survivor_exponent {d D s N : Nat}
    (hd : d = D + s) (hs : 3 ≤ s) (hz : 32*d ≤ z168 d D)
    (hu : N * 2^((s-3+1)+(firstCut d D+1)) ≤ 2^(d+s)) :
    let e := d+1-firstCut d D
    (d+s)-((s-3+1)+(firstCut d D+1)) = e ∧
    N ≤ 2^e ∧ 21*e < 17*d ∧ 168*e + z168 d D < 168*d ∧ N^21 < 2^(17*d) := by
  let a := (s-3+1)+(firstCut d D+1)
  let e := d+1-firstCut d D
  have hc := cut_bounds (d := d) (D := D) (by omega)
  have he : e+a = d+s := by unfold e a; omega
  have hn : N ≤ 2^e := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := a) (by decide))
    rw [← Nat.pow_add, he]
    exact hu
  have hex : 21*e < 17*d := by unfold e; omega
  refine ⟨by omega, hn, hex, by omega, ?_⟩
  have h := Nat.pow_le_pow_left hn 21
  rw [← Nat.pow_mul, Nat.mul_comm e] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) hex)

/-- At x = 2/13, bound the expression ((15/13)^m (13/2)^f)^21,
    f = b-2, by 2^(17d). Here m need not be a multiple of 21.
    The two slack variables measure the distance to the peak and the
    slack in m ≤ 2d - 3f. -/
private theorem peak {d m f : Nat} (hm : m+3*f ≤ 2*d) (hf : 21*f ≤ 4*d) :
    15^(21*m) * 13^(21*f) ≤ 2^(17*d+21*f) * 13^(21*m) := by
  let a := 4*d - 21*f
  let e := 42*d - 63*f - 21*m
  have ha : 21*m + e = 30*d + 3*a := by unfold a e; omega
  have hb : (26*d + 4*a) + 21*f = 21*m + e := by unfold a e; omega
  have hc : 17*d+21*f+a = 21*d := by unfold a; omega
  have h1 := Nat.pow_le_pow_left (show 15^30 ≤ 2^21 * 13^26 by decide) d
  have h2 := Nat.pow_le_pow_left (show 15^3 * 2 ≤ 13^4 by decide) a
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  have h3 : 15^(21*m+e) * 2^a ≤ 2^(21*d) * 13^(26*d+4*a) := by
    rw [ha, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ (21*d))]
    exact Nat.mul_le_mul h1 h2
  have h4 : 15^(21*m) * 13^(21*f) * 15^e * 2^a ≤
      2^(17*d+21*f) * 13^(21*m) * 13^e * 2^a := by
    calc
      _ = 15^(21*m+e) * 2^a * 13^(21*f) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 2^(21*d) * 13^(26*d+4*a) * 13^(21*f) := Nat.mul_le_mul_right _ h3
      _ = _ := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hb, ← hc, Nat.pow_add 2 _ a,
            Nat.pow_add 13 _ e]
        ac_rfl
  have h5 := Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h5
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 13 ≤ 15 by decide) e)))
    (Nat.pow_pos (by decide))

theorem first_low {d D s : Nat} (hd : d = D+s) (h : 63*D ≤ 53*d) :
    let f := firstCut d D - 2
    15^(21*(d+s)) * 13^(21*f) ≤ 2^(17*d + 21*f) * 13^(21*(d+s)) := by
  have hc := cut_bounds (d := d) (D := D) (by omega)
  have hz := (cut_ranges (d := d) (D := D) (by omega)).1 h
  exact peak (by omega) (by omega)

/-- At x = 1/3 the first-round cost without the fixed factor 9 is
    ((4/3)^m 3^f)^8 ≤ A^8, with denominators cleared. -/
theorem first_high {d D s : Nat} (hd : d = D+s) (h : 53*d < 63*D) :
    let f := firstCut d D - 2
    4^(8*(d+s)) * 3^(8*f+6*d) ≤ 4^(8*d) * 3^(8*(d+s)) := by
  intro f
  have hc := cut_bounds (d := d) (D := D) (by omega)
  have hz := (cut_ranges (d := d) (D := D) (by omega)).2.1 h
  have hf : 8*f + 3*s ≤ 2*d := by unfold f; omega
  have h1 := Nat.pow_le_pow_left (show 4^8 ≤ 3^11 by decide) s
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- With j recorded pairs, retain the full factor (25/27)^s in the
    fourth power. Moving four factors 15/16 to the left produces the
    fixed multiplier (16/15)^4 in the bound before taking fourth powers. -/
theorem second_power {d D s j : Nat} (hd : d = D+s) (hj : s < 2*j+8) :
    let f := secondCut D - 2
    4^(4*(d+s)) * 3^(4*f+3*d) * 15^(4*(j+4)) * 27^s ≤
    4^(4*d) * 3^(4*(d+s)) * 16^(4*(j+4)) * 25^s := by
  intro f
  have hf : 4*f ≤ D := by unfold f secondCut; omega
  let a := 4*(j+4) - 2*s
  have ha : 4*(j+4) = 2*s+a := by unfold a; omega
  have he : 4*f+3*d+5*s ≤ 4*(d+s) := by omega
  have h0 := congrArg (fun n : Nat => n^s)
    (show 4^4 * 15^2 * 27 = 3^5 * 16^2 * 25 by decide)
  dsimp only at h0
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h0
  calc
    _ = 4^(4*d) * (3^(4*f+3*d) * (4^(4*s) * 15^(2*s) * 27^s)) * 15^a := by
      rw [ha, Nat.mul_add 4 d s, Nat.pow_add 4, Nat.pow_add 15]
      ac_rfl
    _ ≤ 4^(4*d) * (3^(4*f+3*d) * (3^(5*s) * 16^(2*s) * 25^s)) * 16^a := by
      rw [h0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 4^(4*d) * 3^(4*f+3*d+5*s) * 16^(4*(j+4)) * 25^s := by
      rw [ha, Nat.pow_add 3 _ (5*s), Nat.pow_add 16]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)))

/-- The fourth-power form has the same scale as the other estimates. -/
theorem first_high_fourth {d D s : Nat} (hd : d = D+s) (h : 53*d < 63*D) :
    let f := firstCut d D - 2
    (4^(d+s) * 3^f)^4 * 3^(3*d) ≤ (3^(d+s))^4 * 4^(4*d) := by
  intro f
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  simp only [Nat.mul_pow, ← Nat.pow_mul]
  have hu := first_high hd h
  change 4^(8*(d+s)) * 3^(8*f+6*d) ≤ 4^(8*d) * 3^(8*(d+s)) at hu
  rw [Nat.pow_add 3, ← Nat.mul_assoc, Nat.mul_comm (4 ^ (8*d))] at hu
  rw [show (d+s)*4*2 = 8*(d+s) by omega, show f*4*2 = 8*f by omega,
      show 3*d*2 = 6*d by omega, show 4*d*2 = 8*d by omega]
  exact hu

/-- Dropping (25/27)^s gives a uniform second-round fourth-power estimate. -/
theorem second_fourth {d D s j : Nat} (hd : d = D+s) (hj : s < 2*j+8) :
    let f := secondCut D - 2
    (4^(d+s) * 3^f * 15^(j+4))^4 * 3^(3*d) ≤
      (3^(d+s) * 16^(j+4))^4 * 4^(4*d) := by
  intro f
  have hu := second_power hd hj
  change 4^(4*(d+s)) * 3^(4*f+3*d) * 15^(4*(j+4)) * 27^s ≤
    4^(4*d) * 3^(4*(d+s)) * 16^(4*(j+4)) * 25^s at hu
  have h' := Nat.le_of_mul_le_mul_right (Nat.le_trans hu
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 25 ≤ 27 by decide) s)))
    (Nat.pow_pos (by decide))
  rw [Nat.pow_add 3 _ (3*d)] at h'
  simp only [Nat.mul_pow, ← Nat.pow_mul]
  rw [Nat.mul_comm (d+s) 4, Nat.mul_comm f 4, Nat.mul_comm (j+4) 4]
  calc
    _ = 4^(4*(d+s)) * (3^(4*f) * 3^(3*d)) * 15^(4*(j+4)) := by ac_rfl
    _ ≤ 4^(4*d) * 3^(4*(d+s)) * 16^(4*(j+4)) := h'
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm (4^(4*d))]

/-- An explicit polynomial absorption bound, valid even at d = 0. -/
private theorem absorb (d p k : Nat)
    (hgap : 3^63 * 1000^p ≤ 999^p * 2^k) :
    d^p * 3^(63*d) ≤ 1000^p * 2^(k*d) := by
  have hb : d * 999^d ≤ 1000 * 1000^d := by
    induction d with
    | zero => simp
    | succ n ih =>
      have hl := Nat.pow_le_pow_left (show 999 ≤ 1000 by decide) n
      rw [Nat.pow_succ, Nat.pow_succ, Nat.succ_mul, ← Nat.mul_assoc n]
      omega
  have hh := Nat.pow_le_pow_left hgap d
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul 2] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d)
    (Nat.pow_pos (n := p) (a := 999) (by decide)))
  calc
    _ = (d * 999^d)^p * 3^(63*d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul 999, ← Nat.pow_mul 999, Nat.mul_comm d p]
      ac_rfl
    _ ≤ (1000 * 1000^d)^p * 3^(63*d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb p)
    _ = 1000^p * (3^(63*d) * (1000^p)^d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul 1000, ← Nat.pow_mul 1000, Nat.mul_comm d p]
      ac_rfl
    _ ≤ 1000^p * ((999^p)^d * 2^(k*d)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ac_rfl

/-- If a/b ≤ 2^(17d/21), then (a/b)^4 d² ≤ 1000² A^4.
    The constant is uniform in d. The statement does not require b > 0. -/
theorem entropy_gap {a b d : Nat} (h : a^21 ≤ b^21 * 2^(17*d)) :
    d^2*a^4*3^(3*d) ≤ 1000^2*b^4*4^(4*d) := by
  have hp := absorb d 42 100 (by decide)
  have hh := Nat.pow_le_pow_left h 4
  rw [Nat.mul_pow, ← Nat.pow_mul a, ← Nat.pow_mul b, ← Nat.pow_mul 2] at hh
  apply (Nat.pow_le_pow_iff_left (show 21 ≠ 0 by decide)).mp
  calc
    _ = d^42 * a^(21*4) * 3^(63*d) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      rw [show 3*d*21 = 63*d by omega]
    _ ≤ d^42 * (b^(21*4) * 2^(17*d*4)) * 3^(63*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = b^(21*4) * 2^(17*d*4) * (d^42 * 3^(63*d)) := by ac_rfl
    _ ≤ b^(21*4) * 2^(17*d*4) * (1000^42 * 2^(100*d)) :=
      Nat.mul_le_mul_left _ hp
    _ = _ := by
      rw [show 4 = 2^2 by decide]
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      rw [show 2 * (2^2*d)*21 = 17*d*2^2 + 100*d by omega, Nat.pow_add]
      ac_rfl

/-- Quantitative survivor estimate, with the inverse square root absorbed. -/
theorem survivor_bound {d D s N : Nat}
    (hd : d = D + s) (hs : 3 ≤ s) (hz : 32*d ≤ z168 d D)
    (hu : N * 2^((s-3+1)+(firstCut d D+1)) ≤ 2^(d+s)) :
    d^2*N^4*3^(3*d) ≤ 1000^2*4^(4*d) := by
  have h := (survivor_exponent hd hs hz hu).2.2.2.2
  have hb := entropy_gap (a := N) (b := 1) (d := d) (by simpa using Nat.le_of_lt h)
  simpa using hb

/-- The same gap applies to the first-round weighted expression at 2/13
    even before the extra point-mass estimate. The cutoff factor (13/2)^2
    has been removed. -/
theorem first_low_bound {d D s : Nat} (hd : d = D+s) (h : 63*D ≤ 53*d) :
    let f := firstCut d D - 2
    d^2*(15^(d+s)*13^f)^4*3^(3*d) ≤ 1000^2*(2^f*13^(d+s))^4*4^(4*d) := by
  intro f
  apply entropy_gap
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 15, ← Nat.pow_mul 13,
      ← Nat.pow_mul 2, ← Nat.pow_mul 13]
  rw [Nat.mul_comm (d+s) 21, Nat.mul_comm f 21]
  calc
    _ ≤ 2^(17*d + 21*f) * 13^(21*(d+s)) := first_low hd h
    _ = _ := by rw [Nat.pow_add]; ac_rfl

private theorem poly_small {d T : Nat} (ht : T ≤ d^2) :
    d^2*T^4*3^(3*d) ≤ 1000^10 * 4^(4*d) := by
  have hp := absorb d 210 168 (by decide)
  calc
    _ ≤ d^2*(d^2)^4*3^(3*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
    _ = d^10 * 3^(3*d) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ _ := by
      apply (Nat.pow_le_pow_iff_left (show 21 ≠ 0 by decide)).mp
      rw [show 4 = 2^2 by decide]
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      rw [show 3*d*21 = 63*d by omega, show 2*(2^2*d)*21 = 168*d by omega]
      exact hp

/-- The at most rD omitted columns also obey an explicit bound.
    A generous constant allows one uniform inequality for all d. -/
theorem omitted_bound {d D s r T : Nat} (hd : d = D+s)
    (hr : s = r+1) (ht : T ≤ r*D) :
    d^2*T^4*3^(3*d) ≤ 1000^10 * 4^(4*d) := by
  have ht' : T ≤ d^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans ht (Nat.mul_le_mul (by omega) (by omega))
  exact poly_small ht'


/-- The finite coefficient estimate used from PairCount.pair_bound.
    In that application, count n j b sums the first b+1 coefficients
    of (1+X)^n (1+2X)^j. -/
def CoefficientBound (count : Nat → Nat → Nat → Nat) : Prop :=
  ∀ u v n j b : Nat, 0 < v → v < u →
    2*v*(n+1) * ((u-v) * v^b * count n j b * u^(n+j))^2 ≤
    (u+v) * (u * u^b * ((u+v)^n * (u+2*v)^j))^2

private def Bottom (u v n j b : Nat) := (u-v)*v^b*u^(n+j)
private def Top (u v n j b : Nat) := u*u^b*((u+v)^n*(u+2*v)^j)

private theorem weighted_count {count : Nat → Nat → Nat → Nat}
    (pair_bound : CoefficientBound count) {u v n j b d N : Nat}
    (hv : 0 < v) (hu : v < u) (hd : d ≤ 2*n) (hn : N ≤ count n j b) :
    d*N^2*(Bottom u v n j b)^2 ≤ (u+v)*(Top u v n j b)^2 := by
  have hp := pair_bound u v n j b hv hu
  have hi := Nat.le_mul_of_pos_left (2*(n+1)) hv
  have hl : d ≤ 2*v*(n+1) := by
    rw [Nat.mul_comm 2 v, Nat.mul_assoc]
    omega
  calc
    _ = d*(N * Bottom u v n j b)^2 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 2*v*(n+1)*(count n j b * Bottom u v n j b)^2 :=
      Nat.mul_le_mul hl (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _)
    _ = 2*v*(n+1)*((u-v)*v^b*count n j b*u^(n+j))^2 := by
      unfold Bottom
      ac_rfl
    _ ≤ _ := hp

private theorem transfer {d N P Q A B t c : Nat}
    (hp : 0 < P) (hb : 0 < B)
    (hcount : d*N^2*P^2 ≤ t*Q^2)
    (hratio : Q*B ≤ c*P*A)
    (hscale : A^4 * 3^(3*d) ≤ 1000^2*B^4*4^(4*d))
    (ht : t ≤ 15) (hc : c ≤ 2000000) :
    d^2*N^4*3^(3*d) ≤ 10^40 * 4^(4*d) := by
  let X := 3^(3*d)
  let Y := 4^(4*d)
  have h1 := Nat.pow_le_pow_left hcount 2
  have h2 := Nat.pow_le_pow_left hratio 4
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h1 h2
  have h3 : t^2*c^4*1000^2 ≤ 10^40 := by
    refine Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (Nat.pow_le_pow_left hc _))) ?_
    decide
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.pow_pos (n := 4) hp) (Nat.pow_pos (n := 4) hb))
  calc
    _ = d^2*N^4*P^4 * B^4 * X := by unfold X; ac_rfl
    _ ≤ t^2*Q^4 * B^4 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = t^2 * (Q^4 * B^4) * X := by ac_rfl
    _ ≤ t^2 * (c^4 * P^4 * A^4) * X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = t^2*c^4*P^4 * (A^4 * X) := by ac_rfl
    _ ≤ t^2*c^4*P^4 * (1000^2*B^4*Y) := Nat.mul_le_mul_left _ hscale
    _ = t^2*c^4*1000^2 * Y * (P^4 * B^4) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)

private theorem first_ratio (m f : Nat) :
    Top 13 2 m 0 (2+f) * (2^f * 13^m) ≤
      2197 * Bottom 13 2 m 0 (2+f) * (15^m * 13^f) := by
  have hQ : Top 13 2 m 0 (2+f) = 2197 * (15^m * 13^f) := by
    unfold Top
    rw [Nat.pow_add, Nat.pow_zero, Nat.mul_one, ← Nat.mul_assoc 13]
    change 2197 * 13^f * 15^m = _
    ac_rfl
  have hP : 2^f * 13^m ≤ Bottom 13 2 m 0 (2+f) := by
    unfold Bottom
    rw [Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  rw [hQ, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)

private theorem third_ratio {m n j : Nat} (hm : n+2*j = m) (f a : Nat) :
    Top 3 1 n j (2+f) * (3^m * 16^(j+a)) ≤
    (27*16^a) * Bottom 3 1 n j (2+f) * (4^m * 3^f * 15^(j+a)) := by
  subst m
  have hQ : Top 3 1 n j (2+f) = 27 * 3^f * (4^n * 5^j) := by
    unfold Top
    rw [Nat.pow_add, ← Nat.mul_assoc 3]
  have hP : 3^(n+j) ≤ Bottom 3 1 n j (2+f) := by
    unfold Bottom
    rw [Nat.one_pow, Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have hx : 3^(n+2*j) = 3^(n+j) * 3^j := by
    rw [← Nat.pow_add, show n+2*j = n+j+j by omega]
  have hy : 4^n * 16^j = 4^(n+2*j) := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hz : 5^j * 3^j = 15^j := by rw [← Nat.mul_pow]
  calc
    _ = (27*16^a) * 3^(n+j) * ((4^n * 16^j) * 3^f * (5^j * 3^j)) := by
      rw [hQ, hx, Nat.pow_add 16]
      ac_rfl
    _ ≤ _ := by
      rw [hy, hz]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hP)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem bottom_pos {u v : Nat} (hv : 0 < v) (hu : v < u) (n j b : Nat) :
    0 < Bottom u v n j b := by
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hv)) (Nat.pow_pos (by omega))

private theorem increase_scale {A B d : Nat}
    (h : A^4 * 3^(3*d) ≤ B^4 * 4^(4*d)) :
    A^4 * 3^(3*d) ≤ 1000^2*B^4*4^(4*d) :=
  Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))

theorem first_round_bound {count : Nat → Nat → Nat → Nat}
    (pair_bound : CoefficientBound count) {d D s N : Nat}
    (hd : d = D+s) (hs : 3 ≤ s)
    (hn : N ≤ count (d+s) 0 (firstCut d D)) :
    d^2*N^4*3^(3*d) ≤ 10^40 * 4^(4*d) := by
  let f := firstCut d D - 2
  have hb : firstCut d D = 2 + f := by unfold f firstCut; omega
  rw [hb] at hn
  by_cases h : 63*D ≤ 53*d
  · have hcount := weighted_count pair_bound (u := 13) (v := 2)
      (d := d) (by decide) (by decide) (by omega) hn
    have hscale := first_low_bound hd h
    have hi : (15^(d+s)*13^f)^4*3^(3*d) ≤
        1000^2*(2^f*13^(d+s))^4*4^(4*d) := by
      apply Nat.le_trans _ hscale
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    exact transfer (bottom_pos (by decide) (by decide) _ _ _)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      hcount (first_ratio (d+s) f) hi (by decide) (by decide)
  · have hcount := weighted_count pair_bound (u := 3) (v := 1)
      (d := d) (by decide) (by decide) (by omega) hn
    have hratio := third_ratio (n := d+s) (m := d+s) (j := 0) (by omega) f 0
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hratio
    exact transfer (bottom_pos (by decide) (by decide) _ _ _) (Nat.pow_pos (by decide))
      hcount hratio (increase_scale (first_high_fourth hd (by omega))) (by decide) (by decide)

theorem second_round_bound {count : Nat → Nat → Nat → Nat}
    (pair_bound : CoefficientBound count) {d D s N j : Nat}
    (hd : d = D+s) (hj : s < 2*j+8)
    (hsize : d < 2*(d+s-2*j))
    (hn : N ≤ count (d+s-2*j) j (secondCut D)) :
    d^2*N^4*3^(3*d) ≤ 10^40 * 4^(4*d) := by
  let f := secondCut D - 2
  have hb : secondCut D = 2+f := by unfold f secondCut; omega
  rw [hb] at hn
  have hcount := weighted_count pair_bound (u := 3) (v := 1)
    (d := d) (by decide) (by decide) (by omega) hn
  have hratio := third_ratio (n := d+s-2*j) (m := d+s) (j := j) (by omega) f 4
  exact transfer (bottom_pos (by decide) (by decide) _ _ _)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    hcount hratio (increase_scale (second_fourth hd hj)) (by decide) (by decide)

private def Fits (d n : Nat) : Prop := d^2*n^4*3^(3*d) ≤ 10^40 * 4^(4*d)

private theorem fits_max {d m n : Nat} (hm : Fits d m) (hn : Fits d n) :
    Fits d (max m n) := by
  rcases Nat.le_total m n with h | h
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left h]

private theorem fits_of_small {d T : Nat} (h : T ≤ d^2) : Fits d T := by
  exact Nat.le_trans (poly_small h) (Nat.mul_le_mul_right _ (by decide))

private theorem total_bound {q d t a b n : Nat}
    (hd : 3 ≤ d) (hq : q ≤ 1+t+a+b+n)
    (ht : Fits d t) (ha : Fits d a) (hb : Fits d b) (hn : Fits d n) :
    q^4 * (d+1)^2 * 3^(3*d) ≤ 10^44 * 2^(8*d) := by
  let M := max (max (max (max 1 t) a) b) n
  have h1 : Fits d 1 := fits_of_small (Nat.pow_pos (by omega))
  have hm : Fits d M := fits_max (fits_max (fits_max (fits_max h1 ht) ha) hb) hn
  have hq' : q ≤ 5*M := by unfold M; omega
  have hd' : d+1 ≤ 2*d := by omega
  have he : 4^(4*d) = 2^(8*d) := by
    change (2^2)^(4*d) = _
    rw [← Nat.pow_mul, show 2*(4*d) = 8*d by omega]
  calc
    _ ≤ (5*M)^4*(2*d)^2*3^(3*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hq' _)
        (Nat.pow_le_pow_left hd' _))
    _ = (5^4*2^2)*(d^2*M^4*3^(3*d)) := by
      rw [Nat.mul_pow, Nat.mul_pow]
      ac_rfl
    _ ≤ (5^4*2^2)*(10^40 * 4^(4*d)) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := by
      rw [← Nat.mul_assoc, he]
      exact Nat.mul_le_mul_right _ (by decide)

/-- Structural inputs for the two-round count.
* The q-1 columns are bounded by the omitted count T, matching sizes A,B,
  and the final number of survivors N. The first matching supplies A
  distinct subsets up to the first cutoff.
* If the second matching is nonempty, one column after the first round
  has four unrepresented blocks u. Its other blocks v supply the actual
  list of forbidden pairs. The second matching yields B distinct subsets
  avoiding these pairs.
* If a survivor exists, take one with minimum free-block size, splitting
  its excesses into unrepresented u and represented v. The closure
  condition says it cannot retain four unrepresented blocks with a small
  one among them. The last inequality is the distinct-unions count
  using a common lower bound w+2 on the free-block sizes.
This is a finite conditional statement, separate from the existence of the
matchings and the construction of the injections into subset families. -/
def RoundData (count : Nat → Nat → Nat → Nat) (q d : Nat) : Prop :=
  ∃ r s D T A B N : Nat,
    2 ≤ r ∧ s = r+1 ∧ d = D+s ∧
    q ≤ 1+T+A+B+N ∧ T ≤ r*D ∧ A ≤ count (d+s) 0 (firstCut d D) ∧
    (B ≠ 0 → ∃ u v : List Nat,
      u.length + v.length = s ∧ u.sum + v.sum = D ∧ u.length = 4 ∧
      (∀ t ∈ u, firstCut d D < 2+t) ∧
      B ≤ count (d+s-2*v.count 0) (v.count 0) (secondCut D)) ∧
    (N ≠ 0 → ∃ (u v : List Nat) (w : Nat),
      u.length + v.length = s ∧ u.sum + v.sum = D ∧ v.length ≤ s-3 ∧
      (∀ t ∈ u, firstCut d D < 2+t) ∧
      (u.length = 4 → ∀ t ∈ u, secondCut D < 2+t) ∧
      w ∈ u ∧ N * 2^((v.length+1)+(2+w)) ≤ 2^(d+s))

theorem final_bound {count : Nat → Nat → Nat → Nat}
    (pair_bound : CoefficientBound count) {q d : Nat} (data : RoundData count q d) :
    q^4 * (d+1)^2 * 3^(3*d) ≤ 10^44 * 2^(8*d) := by
  obtain ⟨r,s,D,T,A,B,N,hr,hs,hd,hq,ht,ha,hb,hn⟩ := data
  apply total_bound (by omega) hq
  · exact Nat.le_trans (omitted_bound hd hs ht) (Nat.mul_le_mul_right _ (by decide))
  · exact first_round_bound pair_bound hd (by omega) ha
  · by_cases hz : B = 0
    · exact fits_of_small (by omega)
    obtain ⟨u,v,hL,hD,h4,hbig,hcnt⟩ := hb hz
    obtain ⟨_,_,_,hpair,_,_,hsize⟩ := four_blocks hd hL hD h4 hbig
    exact second_round_bound pair_bound hd hpair hsize hcnt
  · by_cases hz : N = 0
    · exact fits_of_small (by omega)
    obtain ⟨u,v,w,hL,hD,hrep,hbig,hclosed,hw,hcnt⟩ := hn hz
    obtain ⟨_,hv,hz',hmin⟩ := after_two_rounds hd (by omega) hL hD hrep hbig hclosed
    have hcut := hmin w hw
    have hup : N * 2^((s-3+1)+(firstCut d D+1)) ≤ 2^(d+s) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hcnt
    exact Nat.le_trans (survivor_bound hd (by omega) hz' hup) (Nat.mul_le_mul_right _ (by decide))

end Diagonal.Shortening
