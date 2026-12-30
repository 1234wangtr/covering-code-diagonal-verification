import LayoutCount
import Asymptotics
import DiagonalCount

/-! Reduction of the second-order diagonal lower bound to weighted packing. -/
namespace Diagonal
open BlockSystem BlockSystem.Reduction

/-- Squared version of the packing estimate for a surviving layout.
    There are d+p+2 points, two distinguished blocks and p cells.
    Each cell contains a recorded block. Any p+2 disjoint cells would
    yield p+2 differently recorded columns, violating NoRainbow. -/
def PackingAt (d c : ℕ) : Prop :=
  ∀ {X C B I : Type} {D : BlockSystem X C B} {p : ℕ}
      (F : D.Layout p I) (rows : List X) (cols : List I),
    rows.Nodup → (∀ x, x ∈ rows) → cols.Nodup →
    p+2 ≤ d → rows.length = d+(p+2) →
    (∀ i x, ¬ F.rest i x) → D.NoRainbow (p+2) →
    Function.Injective (Layout.Choice.carrier (F := F)) →
    (∀ a b : F.Choice, a.weight = b.weight →
      (∀ x, a.carrier x → b.carrier x) → a = b) →
    cols.length^2 * (d+1) ≤ c * 4^d

/-- Disregarding the antichain condition costs a factor d+1 in the squared bound. -/
theorem elementary_packing (d : ℕ) : PackingAt d (4*(d+1)) := by
  intro X C B I D p F rows cols _ all nd _ len _ no _ _
  have h := survivor_count F no rows all cols nd 0
    (fun _ _ => ⟨[],by simp⟩)
  rw [len, Nat.add_zero, show d+(p+2) = (d+1)+(p+1) by omega, pow_add 2 (d+1)] at h
  have bound : cols.length ≤ 2^(d+1) := Nat.le_of_mul_le_mul_right h (by positivity)
  have sq := Nat.pow_le_pow_left bound 2
  rw [← pow_mul, Nat.mul_comm (d+1), pow_mul, pow_succ] at sq
  apply (Nat.mul_le_mul_right (d+1) sq).trans
  change 4^d * 4 * (d+1) ≤ 4*(d+1)*4^d
  exact le_of_eq (by ac_rfl)

private theorem remaining {C B : Type} (base : List C) (book : C → Option B)
    (h : base.Nodup) :
    ∃ L : List {i // book i = none}, L.Nodup ∧ L.length = (left base book).length := by
  let l := left base book
  let f : {i // i ∈ l} → {i // book i = none} := fun i =>
    ⟨i.val, by
      have hi := (List.mem_filter.mp i.property).2
      simpa using hi⟩
  have hf : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun x : {i // book i = none} => x.val) eq)
  have nd : l.Nodup := h.filter _
  exact ⟨l.attach.map f, (List.nodup_attach.mpr nd).map hf, by simp [l]⟩

theorem diagonal_finite {q d c : ℕ} (hq : 2 ≤ q) (pack : PackingAt d c)
    {A : Fin (q+d) → Fin q → Fin q} (hit : TwoHits q q (q+d) A) :
    q^2 * (d+1) ≤ 10^30 * (c+1) * 4^d := by
  obtain ⟨M,full,p,book,F,_,hr,len,bound,_,rep,_,_,empty,no,inj,ac⟩ :=
    BlockSystem.Reduction.diagonal (d := d) hq rfl A hit
  obtain ⟨l,nd,card⟩ := remaining _ book (all_cols M).1
  have ha := pack F _ l (all_rows M).1 (all_rows M).2.1 nd hr len empty no inj ac
  rw [card] at ha
  exact diagonal_count hr bound ha (rep 3 8 (by decide))

theorem K_diagonal_lower {c : ℕ} (pack : ∀ d, PackingAt d c)
    (q : ℕ) (hq : 2 ≤ q) :
    target q - loss (L (10^30 * (c+1) : ℕ) / 2) ≤ (K q q : ℝ) - q := by
  obtain ⟨d,he,A,hA⟩ := minimizer q q hq
  have h := diagonal_inversion hq (by positivity : 0 < 10^30 * (c+1))
    (diagonal_finite hq (pack d) hA)
  rw [he, Nat.cast_add, add_sub_cancel_left]
  exact h

/-- A first-order lower bound which needs no weighted estimate. -/
theorem K_diagonal_first_order (q : ℕ) (hq : 2 ≤ q) :
    L q - L (5*10^30) / 2 ≤ (K q q : ℝ) - q := by
  obtain ⟨d,he,A,hA⟩ := minimizer q q hq
  have h := diagonal_finite hq (elementary_packing d) hA
  have hu : q^2 ≤ 5*10^30*4^d := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < d+1 by omega)
    apply h.trans
    have b : 4*(d+1)+1 ≤ 5*(d+1) := by omega
    exact (Nat.mul_le_mul_right (4^d) (Nat.mul_le_mul_left (10^30) b)).trans
      (le_of_eq (by ac_rfl))
  have h' : (q:ℝ)^2 ≤ 5*10^30*(4:ℝ)^d := by exact_mod_cast hu
  have qp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hl
  rw [he, Nat.cast_add, add_sub_cancel_left]
  unfold L
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_right_comm, ← sub_div, div_le_iff₀ hp]
  push_cast at hl
  calc
    _ = (2 * Real.log q - Real.log (5*10^30)) / 2 := by ring
    _ ≤ ((Real.log (5*10^30) + (d:ℝ) * (2 * Real.log 2)) - Real.log (5*10^30)) / 2 :=
      div_le_div_of_nonneg_right (sub_le_sub_right hl _) (by norm_num)
    _ = _ := by ring

end Diagonal

#print axioms Diagonal.K_diagonal_lower
#print axioms Diagonal.K_diagonal_first_order
