import Unions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose

/-! Cardinality of the injective encoding by block unions with free coordinates. -/
namespace Diagonal.BlockSystem

private noncomputable def mark {Y : Type} {k : ℕ} (e : Fin k → Y)
    (b : Fin k → Bool) (x : Y) : Bool := by
  classical
  exact decide (∃ i, e i = x ∧ b i = true)

private theorem marked {Y : Type} {k : ℕ} {e : Fin k → Y} {b : Fin k → Bool} {x : Y} :
    mark e b x = true ↔ ∃ i, e i = x ∧ b i = true := by classical simp [mark]

private theorem mark_inj {Y : Type} {k : ℕ} {e : Fin k → Y} (h : Function.Injective e) :
    Function.Injective (mark e) := by
  intro a b eq
  have read (v : Fin k → Bool) (i : Fin k) : mark e v (e i) = v i := by
    apply Bool.eq_iff_iff.mpr
    rw [marked]
    exact ⟨fun ⟨j, hj, vj⟩ => h hj ▸ vj, fun vi => ⟨i,rfl,vi⟩⟩
  funext i
  exact (read a i).symm.trans ((congrFun eq (e i)).trans (read b i))

theorem survivor_count {X C B I : Type} {D : BlockSystem X C B} {p : Nat}
    (F : D.Layout p I) (no : D.NoRainbow (p+2))
    (rows : List X) (all : ∀ x, x ∈ rows)
    (cols : List I) (nd : cols.Nodup) (w : Nat)
    (free : ∀ i ∈ cols, ∃ L : List X, L.Nodup ∧ w ≤ L.length ∧ ∀ x ∈ L, F.rest i x) :
    cols.length * 2^((p+1)+w) ≤ 2^rows.length := by
  classical
  let col := cols.get
  have cf (i : Fin cols.length) := free (col i) (List.get_mem cols i)
  choose L nL wL fL using cf
  let e (i : Fin cols.length) := (F.reps (col i)).get ∘ Fin.castLE (F.size (col i)).ge
  let z (i : Fin cols.length) := (L i).get ∘ Fin.castLE (wL i)
  have ei (i) : Function.Injective (e i) := fun _ _ h =>
    Fin.castLE_injective _ ((F.nd (col i)).get_inj_iff.mp h)
  have zi (i) : Function.Injective (z i) := fun _ _ h =>
    Fin.castLE_injective _ ((nL i).get_inj_iff.mp h)
  let make (i : Fin cols.length) (t : Bool) (a : Fin p → Bool) (b : Fin w → Bool) :
      F.Choice := {
    idx := col i
    side := t
    sel := mark (e i) a
    extra := fun x => mark (z i) b x = true
    supported := by
      intro x hx
      obtain ⟨j,rfl,_⟩ := marked.mp hx
      exact List.get_mem _ _
    allowed := by
      intro x hx
      obtain ⟨j,rfl,_⟩ := marked.mp hx
      exact fL i _ (List.get_mem _ _) }
  let enc : (Fin cols.length × Bool × (Fin p → Bool) × (Fin w → Bool)) → F.Choice :=
    fun s => make s.1 s.2.1 s.2.2.1 s.2.2.2
  have ie : Function.Injective enc := by
    rintro ⟨i,t,a,b⟩ ⟨j,u,c,d⟩ h
    change make i t a b = make j u c d at h
    have hi : i = j := nd.get_inj_iff.mp (congrArg Layout.Choice.idx h)
    subst j
    have ht : t = u := congrArg Layout.Choice.side h
    have ha : a = c := mark_inj (ei i) (congrArg Layout.Choice.sel h)
    have hb : b = d := by
      apply mark_inj (zi i)
      funext x
      apply Bool.eq_iff_iff.mpr
      exact Iff.of_eq (congrArg (fun v => Layout.Choice.extra v x) h)
    rw [ht,ha,hb]
  let code (a : F.Choice) (i : Fin rows.length) := decide (a.carrier (rows.get i))
  have ic : Function.Injective code := by
    intro a b eq
    apply a.distinct no
    intro x
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (all x)
    simpa only [code, decide_eq_decide] using congrFun eq j
  have h := Fintype.card_le_of_injective _ (ic.comp ie)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  simpa only [pow_add, pow_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end Diagonal.BlockSystem

#print axioms Diagonal.BlockSystem.survivor_count
