import Std

/-! Arithmetic for the diagonal bound at length q. -/
namespace Diagonal

private theorem cutoff_cube {d r b : Nat} (hr : r ≤ d)
    (hb : b * 3^(2+(d-r)/3) * 8^(d+r) ≤ 8^(2+(d-r)/3) * 11^(d+r)) :
    b^3 * 3^6 * 192^d ≤ 8^6 * 1331^d := by
  let e := 2 + (d-r)/3
  let t := (6+(d-r)) - e*3
  have he : e*3+t = 6+(d-r) := by unfold t e; omega
  have hh := Nat.pow_le_pow_left hb 3
  change (b * 3^e * 8^(d+r))^3 ≤ (8^e * 11^(d+r))^3 at hh
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hh
  have h :
      b^3 * 3^(6+(d-r)) * 8^((d+r)*3) ≤ 8^(6+(d-r)) * 1331^(d+r) := by
    rw [← he, Nat.pow_add 3, Nat.pow_add 8]
    calc
      _ = b^3 * 3^(e*3) * 8^((d+r)*3) * 3^t := by ac_rfl
      _ ≤ 8^(e*3) * 11^((d+r)*3) * 8^t :=
        Nat.mul_le_mul hh (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by
        rw [Nat.mul_comm (d+r) 3, Nat.pow_mul 11, Nat.mul_right_comm]
  have hk : b^3 * 3^(6+(d-r)) * 8^(2*d+4*r) ≤ 8^6 * 1331^(d+r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 8) (n := d-r) (by decide))
    rw [Nat.mul_assoc _ (8^(2*d+4*r)), ← Nat.pow_add,
        show 2*d+4*r+(d-r) = (d+r)*3 by omega, Nat.mul_right_comm (8^6), ← Nat.pow_add]
    exact h
  have hp := Nat.pow_le_pow_left (show 1331*3 ≤ 8^4 by decide) r
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 8) (n := 4*r) (by decide))
  calc
    _ = b^3 * 3^(6+(d-r)) * 8^(2*d+4*r) * 3^r := by
      have heq : 192^d = 3^d * 8^(2*d) := by
        rw [Nat.pow_mul, ← Nat.mul_pow]
      rw [heq, Nat.pow_add 8, Nat.pow_add 3, show 3^d = 3^(d-r)*3^r from
        (Nat.pow_sub_mul_pow 3 hr).symm]
      ac_rfl
    _ ≤ 8^6 * 1331^(d+r) * 3^r := Nat.mul_le_mul_right _ hk
    _ = 8^6 * 1331^d * (1331^r*3^r) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hp

private theorem cutoff_base {d b : Nat} (h : b^3*3^6*192^d ≤ 8^6*1331^d) :
    b*192^d ≤ 8^2*2^d*191^d := by
  have h' : b^3*192^d ≤ 8^6*1331^d :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))) h
  have hi := Nat.pow_le_pow_left (show 1331 * 192^2 ≤ 8 * 191^3 by decide) d
  rw [Nat.mul_pow, Nat.mul_pow] at hi
  apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
  calc
    _ = b^3 * 192^d * (192^2)^d := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc,
          ← Nat.pow_add, show d*3 = d+2*d by omega]
    _ ≤ 8^6*1331^d*(192^2)^d := Nat.mul_le_mul_right _ h'
    _ = 8^6*(1331^d*(192^2)^d) := by rw [Nat.mul_assoc]
    _ ≤ 8^6*(8^d*(191^3)^d) := Nat.mul_le_mul_left _ hi
    _ = _ := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 8, ← Nat.pow_mul 2, ← Nat.pow_mul 191 d 3,
          Nat.mul_comm d 3, Nat.pow_mul 2, Nat.pow_mul 191, Nat.mul_assoc]

/-- Absorb a linear factor against a fixed geometric gap. -/
private theorem slack (d k : Nat) (hk : 0 < k) :
    (d+1)*k^d ≤ k*(k+1)^d := by
  induction d with
  | zero => simpa using hk
  | succ n ih =>
    have hl := Nat.pow_le_pow_left (show k ≤ k+1 by omega) n
    calc
      _ = (n+1)*k^n*k + k^n*k := by
        rw [Nat.pow_succ k, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ ≤ k*(k+1)^n*k + (k+1)^n*k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _ hl)
      _ = _ := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add _ k 1, Nat.mul_one, Nat.mul_comm ((k+1)^n) k]

theorem representative_count {d r b : Nat} (hr : r ≤ d)
    (hb : b * 3^(2+(d-r)/3) * 8^(d+r) ≤ 8^(2+(d-r)/3) * 11^(d+r)) :
    b*(d+1) ≤ (8^2*191) * 2^d := by
  have hs := slack d 191 (by decide)
  have hi := cutoff_base (cutoff_cube hr hb)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 192) (n := d) (by decide))
  calc
    _ = b*192^d*(d+1) := by rw [Nat.mul_right_comm]
    _ ≤ 8^2*2^d*191^d*(d+1) := Nat.mul_le_mul_right _ hi
    _ = 8^2*2^d*((d+1)*191^d) := by rw [Nat.mul_assoc, Nat.mul_comm (191^d)]
    _ ≤ 8^2*2^d*(191*192^d) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_right_comm (8^2) (2^d)]

private theorem error_count (d r : Nat) (hr : r ≤ d) :
    r*(d-r)*(d+1) ≤ 7^3*2^d := by
  have hs := Nat.pow_le_pow_left (slack d 7 (by decide)) 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 7, ← Nat.pow_mul 8, Nat.mul_comm d 3,
      Nat.pow_mul 7, Nat.pow_mul 8] at hs
  have ht : r*(d-r)*(d+1) ≤ (d+1)^3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 7^3) (n := d) (by decide))
  refine Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_trans hs ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

private theorem square_cost {b d K c : Nat} (hc : c ≤ 10^5)
    (hb : b*(d+1) ≤ c*2^d) : b^2*(d+1) ≤ 10^10*(K+1)*4^d := by
  calc
    _ ≤ (b*(d+1))^2 := by
      rw [Nat.mul_pow, Nat.pow_two (d+1)]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ (c*2^d)^2 := Nat.pow_le_pow_left hb _
    _ = c^2 * 4^d := by
      rw [Nat.mul_pow, ← Nat.pow_mul 2, Nat.mul_comm d 2, Nat.pow_mul]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      exact Nat.le_trans (Nat.pow_le_pow_left hc 2)
        (Nat.le_mul_of_pos_right _ (by omega))

/-- Finite diagonal accounting. The assumption on a is the survivors'
    estimate, while that on b is the weighted cutoff count at x = 3/8. -/
theorem diagonal_count {q d r a b K : Nat} (hr : r ≤ d)
    (hq : q ≤ a+b+r*(d-r)) (ha : a^2 * (d+1) ≤ K * 4^d)
    (hb : b * 3^(2+(d-r)/3) * 8^(d+r) ≤ 8^(2+(d-r)/3) * 11^(d+r)) :
    q^2 * (d+1) ≤ 10^30 * (K+1) * 4^d := by
  let M := max a (max b (r*(d-r)))
  have hq' : q ≤ 3*M := by unfold M; omega
  have hm : M^2*(d+1) ≤ 10^10*(K+1)*4^d := by
    unfold M
    rcases Nat.le_total (max b (r*(d-r))) a with h | h
    · rw [Nat.max_eq_left h]
      exact Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.max_eq_right h]
    rcases Nat.le_total (r*(d-r)) b with h | h
    · rw [Nat.max_eq_left h]
      exact square_cost (by decide) (representative_count hr hb)
    · rw [Nat.max_eq_right h]
      exact square_cost (by decide) (error_count d r hr)
  calc
    _ ≤ (3*M)^2*(d+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq' _)
    _ = 3^2*(M^2*(d+1)) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 3^2*(10^10*(K+1)*4^d) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Diagonal
