import Encoding
import SelectionReal
import BothTilts
import PressureBound
import DiagonalBounds

namespace Diagonal
open BlockSystem Alignment
noncomputable section

def packingConstant : ℕ := ⌈4 * Real.exp 2000⌉₊

/-- The remaining finite task, expressed on a complete list of partitions. -/
def UniformPressure : Prop :=
  ∀ {X C B G : Type} [Fintype X] [Fintype G] [DecidableEq X] [Nonempty X] [Nonempty G]
    {D : BlockSystem X C B} {p : ℕ} (F : D.Layout p G) (_rows : Domain X),
    2*p ≤ Fintype.card X → (∀ i x, ¬ F.rest i x) → D.NoRainbow (p+2) →
    Tilt.pressure (Fintype.card G) (Fintype.card (Layout.Signs p)) (Fintype.card X) ≤ 1000

theorem packing_from_pressure (bound : UniformPressure) (d : ℕ) : PackingAt d packingConstant := by
  classical
  intro X C B I D p F rows cols ndR allR nd hp len empty no _ _
  by_cases hi : cols.length = 0
  · simp [hi]
  letI fx := Fintype.ofList rows allR
  have hcard : Fintype.card X = rows.length := by
    change rows.toFinset.card = _
    exact List.toFinset_card_of_nodup ndR
  have nx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have ni : Nonempty (Fin cols.length) := ⟨⟨0,by omega⟩⟩
  let K := F.restricted cols nd
  have h := bound K ⟨rows,ndR,allR⟩ (by omega) (fun i x => empty (cols.get i) x) no
  simp only [Layout.Signs, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_option, hcard, len] at h
  exact Tilt.pressure_bound (by omega) h

/-- The packing estimate with no assumptions on cell sizes. -/
theorem uniform_pressure : UniformPressure := by
  classical
  intro X C B G fx fg dx nx ng D p F rows hs empty no
  let S := F.system rows
  have size : 2 * Fintype.card (Fin p) ≤ Fintype.card X := by simpa using hs
  obtain ⟨P,hP⟩ := RealData.exists_ready S (F.no_packing rows no) size
  let C' (g : G) (i : Fin p) (x : X) := x ∈ P.C g i
  have cells : SignGap.Aligned S.cell C' := by
    intro g i
    rcases P.aligned_cases g i with e | ⟨j,e,_⟩
    · left
      simp [C',e]
    · right
      refine ⟨j,fun x => ?_⟩
      simp [C',e,RealData.ordinary]
  let r (u : G × Layout.Signs p) :=
    P.R u.1 (fun i => u.2 (some i)) (F.encode u.1 u.2)
  have small (g : G) (s : Layout.Signs p) : (r (g,s)).natAbs ≤ P.b g := by
    apply P.residual_bound
    intro i x h
    rw [F.read_cell rows g i x h s]
  have ac (a b : G × Layout.Signs p) (he : r a = r b)
      (inc : ∀ x, F.encode a.1 a.2 x ≤ F.encode b.1 b.2 x)
      (tr : ∀ x ∈ P.H, F.encode a.1 a.2 x = F.encode b.1 b.2 x) : a = b := by
    apply F.encoded_ac no empty a b _ inc
    exact P.residual_level (g := a.1) (g' := b.1) he tr
  have hl : (∑ x, P.f x ^ 2) - Fintype.card (Fin p) = P.Λ - 2 := by
    have ident := hP.identity
    unfold Selection.energy at ident
    linarith only [ident]
  have hw (i : Fin p) (x : X) : P.w i x = SignGap.frequency C' i x := by
    rw [P.w_eq]
    unfold SignGap.frequency SignGap.groupMean RealData.av
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    by_cases he : x ∈ P.C g i <;> simp [C',he]
  exact Tilt.both S F.encode (F.reads rows empty) (F.off rows empty)
    (F.encoded_inj no) C' cells P.f P.w P.u P.Λ P.off P.H P.J
    P.f_eq hw ((by norm_num : (0:ℝ) ≤ 1).trans hP.lower) hl
    hP.cubic hP.selected r P.b small ac hP.mean Fintype.card_pos

theorem packing (d : ℕ) : PackingAt d packingConstant :=
  packing_from_pressure uniform_pressure d

end
end Diagonal
#print axioms Diagonal.packing
