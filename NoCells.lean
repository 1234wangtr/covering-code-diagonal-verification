import Unions

/-! A packing bound for arbitrary disjoint represented cells.
The original columns may repeat. Disjointness forces the recording columns
to be distinct because each recording column stores only one nonempty block. -/

namespace Diagonal.BlockSystem
universe u v w t z
variable {X : Type u} {C : Type v} {B : Type w} {A : Type t} (D : BlockSystem X C B)

/-- Replace each represented cell by its recorded subblock. The auxiliary
labels A may distinguish several cells in a single column. -/
theorem lift_cells (book : C → Option B) (col : A → C) (name : A → B) (l : List A)
    (rep : ∀ e ∈ l, D.represented book (col e) (name e))
    (dis : l.Pairwise (fun e f => ∀ x,
      D.mem (col e) (name e) x → D.mem (col f) (name f) x → False)) :
    ∃ L : List (C × B), L.length = l.length ∧ L.Pairwise D.rainbow ∧
      ∀ a ∈ L, book a.1 = some a.2 ∧ ∃ e ∈ l, D.inside a (D.mem (col e) (name e)) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons e l ih =>
    obtain ⟨sep,pw⟩ := List.pairwise_cons.mp dis
    obtain ⟨a,ha,suba⟩ := rep e (by simp)
    obtain ⟨L,len,ok,spec⟩ := ih (fun f hf => rep f (by simp [hf])) pw
    refine ⟨a :: L,by simp [len],List.pairwise_cons.mpr ⟨?_,ok⟩,?_⟩
    · intro b hb
      obtain ⟨recb,f,hf,subb⟩ := spec b hb
      have apart : D.apart a b := fun x hx hy => sep f hf x (suba x hx) (subb x hy)
      refine ⟨?_,apart⟩
      intro same
      have eq : a.2 = b.2 :=
        Option.some.inj (ha.symm.trans ((congrArg book same).trans recb))
      have ab : a = b := Prod.ext same eq
      subst b
      obtain ⟨x,hx⟩ := D.inhabited a.1 a.2
      exact apart x hx hx
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ⟨ha,e,by simp,suba⟩
      · obtain ⟨recb,f,hf,subb⟩ := spec b mem
        exact ⟨recb,f,by simp [hf],subb⟩

theorem no_represented_packing {r : Nat} (no : D.NoRainbow r)
    (book : C → Option B) (col : A → C) (name : A → B) (l : List A)
    (rep : ∀ e ∈ l, D.represented book (col e) (name e))
    (dis : l.Pairwise (fun e f => ∀ x,
      D.mem (col e) (name e) x → D.mem (col f) (name f) x → False)) :
    l.length < r := by
  obtain ⟨L,len,ok,_⟩ := D.lift_cells book col name l rep dis
  exact len ▸ D.short no ok

namespace Layout
variable {D : BlockSystem X C B} {p : Nat} {I : Type z} (F : D.Layout p I)

/-- At most p+1 pairwise disjoint cells from the represented parts of the
layout, including the case in which several cells come from the same column. -/
theorem no_cells (no : D.NoRainbow (p+2)) (l : List (I × B))
    (rep : ∀ e ∈ l, e.2 ∈ F.reps e.1)
    (dis : l.Pairwise (fun e f => ∀ x,
      D.mem (F.col e.1) e.2 x → D.mem (F.col f.1) f.2 x → False)) :
    l.length < p+2 :=
  D.no_represented_packing no F.book (fun e => F.col e.1) Prod.snd l
    (fun e he => F.ready e.1 e.2 (rep e he)) dis

end Layout
end Diagonal.BlockSystem
