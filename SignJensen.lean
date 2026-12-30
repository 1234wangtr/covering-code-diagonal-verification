import SignSum

/-! Conditional second-tilt lower bound on the encoded partitions.
The input signs are indexed by Option L. Each cell reads its own some l bit.
The two distinguished blocks can read none and its complement. Their only
required property is invariance when an ordinary cell bit is toggled. -/
namespace Diagonal.SignGap
noncomputable section
open Real Finset Classical

variable {X J G L : Type} [Fintype X] [Fintype L] [DecidableEq L]

/-- Jensen for a finite uniform sign average, from the tangent line to exp. -/
theorem jensen_log_exp (f : (Option L → Bool) → ℝ) :
    mean f ≤ Real.log (mean (fun τ => exp (f τ))) := by
  have point (τ) : exp (mean f) * (f τ - mean f + 1) ≤ exp (f τ) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f τ - mean f))
      (Real.exp_pos (mean f)).le
    rw [← Real.exp_add,add_sub_cancel] at h
    exact h
  have h := mean_mono point
  rw [mean_mul,mean_add,mean_sub,mean_const,mean_const,sub_self,zero_add,mul_one] at h
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h

/-- A cell is constant on its own bit. Flipping this bit leaves every
point outside that cell fixed. -/
structure ReadsCells (enc : G → (Option L → Bool) → X → Bool)
    (member : G → L → X → Prop) : Prop where
  inside : ∀ g l x, member g l x → ∀ τ, enc g τ x = τ (some l)
  outside : ∀ g l x, ¬ member g l x → ∀ τ,
    enc g (toggle (some l) τ) x = enc g τ x


/-- A direct realization with two opposite distinguished signs. -/
def encode (label : G → X → Option L) (side : G → X → Bool)
    (g : G) (τ : Option L → Bool) (x : X) :=
  match label g x with
  | some l => τ (some l)
  | none => if side g x then τ none else !(τ none)

omit [Fintype X] [Fintype L] in
theorem encode_reads (label : G → X → Option L) (side : G → X → Bool) :
    ReadsCells (encode label side) (fun g l x => label g x = some l) := by
  constructor
  · intro g l x h τ
    simp [encode,h]
  · intro g l x h τ
    unfold encode
    cases e : label g x with
    | none => simp [toggle]
    | some k =>
      have ne : some k ≠ some l := fun eq => h (e.trans eq)
      simp only [toggle,if_neg ne]

def Aligned (member : G → L → X → Prop) (aligned : G → J → X → Prop) : Prop :=
  ∀ g i, (∀ x, ¬ aligned g i x) ∨ ∃ l, ∀ x, aligned g i x ↔ member g l x

def mass (a : X → Prop) (u : X → ℝ) :=
  ∑ x, if a x then u x else 0

variable {enc : G → (Option L → Bool) → X → Bool} {member : G → L → X → Prop}
  {aligned : G → J → X → Prop}

omit [Fintype L] in
/-- The difference of the two linear forms isolates the entire chosen cell. -/
theorem cell_difference (ok : ReadsCells enc member) (g : G) (l : L)
    (u : X → ℝ) (τ : Option L → Bool) :
    sign (τ (some l)) * (dot u univ (enc g τ) -
      dot u univ (enc g (toggle (some l) τ))) = 2 * mass (member g l) u := by
  unfold dot mass
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : member g l x
  · rw [ok.inside _ _ _ hx,ok.inside _ _ _ hx,if_pos hx]
    cases e : τ (some l) <;> simp [toggle,e,sign] <;> ring
  · rw [ok.outside _ _ _ hx,if_neg hx]
    ring

theorem cell_mean (ok : ReadsCells enc member) (g : G) (l : L) (u : X → ℝ) :
    mass (member g l) u ≤ mean (fun τ => |dot u univ (enc g τ)|) := by
  let f := fun τ => |dot u univ (enc g τ)|
  have h (τ) : mass (member g l) u ≤ average (some l) f τ := by
    let a := dot u univ (enc g τ)
    let b := dot u univ (enc g (toggle (some l) τ))
    have eq : sign (τ (some l)) * (a - b) = 2 * mass (member g l) u :=
      cell_difference ok g l u τ
    change mass (member g l) u ≤ (|a| + |b|)/2
    cases e : τ (some l) <;> simp only [e,sign,Bool.false_eq_true,if_false,if_true] at eq
    · linarith only [eq,neg_le_abs a,le_abs_self b]
    · linarith only [eq,le_abs_self a,neg_le_abs b]
  have p := mean_mono h
  rw [mean_const,mean_average] at p
  exact p

theorem aligned_mean (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (g : G) (i : J) (u : X → ℝ) :
    mass (aligned g i) u ≤ mean (fun τ => |dot u univ (enc g τ)|) := by
  rcases cells g i with empty | ⟨l,h⟩
  · have z : mass (aligned g i) u = 0 := by simp [mass,empty]
    rw [z,← mean_const (X := Option L) 0]
    exact mean_mono (fun _ => abs_nonneg _)
  · have eq : aligned g i = member g l := funext (fun x => propext (h x))
    rw [eq]
    exact cell_mean ok g l u

theorem aligned_total_mean (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (g : G) (I : Finset J) (u : J → X → ℝ) :
    (∑ i ∈ I, mass (aligned g i) (u i)) ≤
      mean (fun τ => total I u (enc g τ)) := by
  unfold total
  rw [mean_sum]
  exact Finset.sum_le_sum (fun i _ => aligned_mean ok cells g i (u i))

theorem aligned_total_log (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (g : G) (I : Finset J) (u : J → X → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    θ * (∑ i ∈ I, mass (aligned g i) (u i)) ≤
      Real.log (mean (fun τ => exp (θ * total I u (enc g τ)))) := by
  apply (mul_le_mul_of_nonneg_left (aligned_total_mean ok cells g I u) hθ).trans
  rw [← mean_mul]
  exact jensen_log_exp _

variable [Fintype G]

def groupMean (f : G → ℝ) : ℝ := (∑ g, f g) / Fintype.card G

def frequency (aligned : G → J → X → Prop) (i : J) (x : X) : ℝ :=
  groupMean (fun g => if aligned g i x then 1 else 0)

theorem groupMean_mono {f h : G → ℝ} (p : ∀ g, f g ≤ h g) : groupMean f ≤ groupMean h := by
  unfold groupMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun g _ => p g)) (by positivity)

theorem groupMean_mul (c : ℝ) (f : G → ℝ) :
    groupMean (fun g => c * f g) = c * groupMean f := by
  unfold groupMean
  rw [← Finset.mul_sum,mul_div_assoc]

theorem groupMean_sum (I : Finset J) (f : J → G → ℝ) :
    groupMean (fun g => ∑ i ∈ I, f i g) = ∑ i ∈ I, groupMean (f i) := by
  simp only [groupMean,div_eq_mul_inv]
  rw [Finset.sum_comm,Finset.sum_mul]

/-- Each u_i is the restriction of its aligned-cell frequency to a support. -/
def Restricted (I : Finset J) (aligned : G → J → X → Prop) (u : J → X → ℝ) : Prop :=
  ∀ i ∈ I, ∀ x, u i x = 0 ∨ u i x = frequency aligned i x

theorem mean_mass (aligned : G → J → X → Prop) (u : J → X → ℝ) (i : J)
    (h : ∀ x, u i x = 0 ∨ u i x = frequency aligned i x) :
    groupMean (fun g => mass (aligned g i) (u i)) = variance u i := by
  unfold mass variance
  rw [groupMean_sum]
  apply Finset.sum_congr rfl
  intro x _
  have eq : (fun g => if aligned g i x then u i x else 0) =
      fun g => u i x * (if aligned g i x then 1 else 0) := by
    funext g
    by_cases hx : aligned g i x <;> simp [hx]
  rw [eq,groupMean_mul]
  change u i x * frequency aligned i x = u i x ^ 2
  rcases h x with e | e <;> rw [e] <;> ring

theorem mean_mass_total (I : Finset J) (u : J → X → ℝ)
    (hu : Restricted I aligned u) :
    groupMean (fun g => ∑ i ∈ I, mass (aligned g i) (u i)) =
      ∑ i ∈ I, variance u i := by
  rw [groupMean_sum]
  exact Finset.sum_congr rfl (fun i hi => mean_mass aligned u i (hu i hi))

theorem partition_total_mean (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (I : Finset J) (u : J → X → ℝ) (hu : Restricted I aligned u) :
    (∑ i ∈ I, variance u i) ≤
      groupMean (fun g => mean (fun τ => total I u (enc g τ))) := by
  rw [← mean_mass_total I u hu]
  exact groupMean_mono (fun g => aligned_total_mean ok cells g I u)

/-- The conditional log moment, averaged over partitions, dominates
the linear term θ times the total squared norm. -/
theorem partition_total_log (ok : ReadsCells enc member) (cells : Aligned member aligned)
    (I : Finset J) (u : J → X → ℝ) (hu : Restricted I aligned u)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    θ * (∑ i ∈ I, variance u i) ≤
      groupMean (fun g => Real.log (mean (fun τ => exp (θ * total I u (enc g τ))))) := by
  rw [← mean_mass_total I u hu,← groupMean_mul]
  exact groupMean_mono (fun g => aligned_total_log ok cells g I u hθ)

end
end Diagonal.SignGap
