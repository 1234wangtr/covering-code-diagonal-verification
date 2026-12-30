import NoCells
import Alignment
import Mathlib.Data.Fintype.BigOperators

namespace Diagonal.BlockSystem.Layout
open Alignment
variable {X C B I : Type} {D : BlockSystem X C B} {p : Nat}
    (F : D.Layout p I) (rows : Domain X)

def label (i : I) (j : Fin p) : B := (F.reps i).get (Fin.cast (F.size i).symm j)

theorem label_in (i : I) (j : Fin p) : F.label i j ∈ F.reps i :=
  List.get_mem _ _

theorem label_injective (i : I) : Function.Injective (F.label i) := by
  intro j k he
  unfold label at he
  have h := (F.nd i).get_inj_iff.mp he
  exact Fin.ext (congrArg (fun a : Fin (F.reps i).length => a.val) h)

def system : System (Fin p) X I where
  ids := ⟨List.finRange p, List.nodup_finRange p, fun i => List.mem_finRange i⟩
  pts := rows
  cell := fun i j x => D.mem (F.col i) (F.label i j) x
  disj := fun {i _ _ _} a b => F.label_injective i (D.unique a b)

theorem no_packing (no : D.NoRainbow (p+2)) : (F.system rows).NoPacking := by
  intro L dis h
  have ht := D.no_represented_packing no F.book
    (fun e : I × Fin p => F.col e.1) (fun e => F.label e.1 e.2) L
    (fun e _ => F.ready e.1 _ (F.label_in e.1 e.2)) dis
  simp only [system, List.length_finRange] at h
  omega

end Diagonal.BlockSystem.Layout
#print axioms Diagonal.BlockSystem.Layout.no_packing
