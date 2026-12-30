import ShortMatch
import PairCount

namespace PairCount
open Classical
noncomputable section

variable {X C : Type}

private theorem injective_bound {A B : Type} (l : List A) (t : List B) (f : A → B)
    (nd : l.Nodup) (sub : ∀ i ∈ l, f i ∈ t)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : l.length ≤ t.length := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have le := ih (t.erase (f a)) hn (by
      intro i hi
      have ne : f i ≠ f a := by
        intro eq
        have hia := inj i (by simp [hi]) a (by simp) eq
        exact ha (hia ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub i (by simp [hi])))
      (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

private theorem subset_bound {l t : List X} (nd : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ t) : l.length ≤ t.length :=
  injective_bound l t id nd sub (fun _ _ _ _ h => h)

private def freeWords : List X → Nat → List (List X)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | x :: xs, b+1 => freeWords xs (b+1) ++ (freeWords xs b).map (List.cons x)

private def words (xs : List X) : List (X × X) → Nat → List (List X)
  | [], b => freeWords xs b
  | _ :: _, 0 => [[]]
  | (x,y) :: ps, b+1 =>
    words xs ps (b+1) ++ (words xs ps b).map (List.cons x) ++
      (words xs ps b).map (List.cons y)

private theorem free_length (xs : List X) (b : Nat) :
    (freeWords xs b).length = count xs.length 0 b := by
  induction xs generalizing b with
  | nil => simp [freeWords, count_empty]
  | cons x xs ih =>
    cases b with
    | zero => simp [freeWords, count_zero]
    | succ b => simp [freeWords, ih, count_single]

private theorem words_length (xs : List X) (P : List (X × X)) (b : Nat) :
    (words xs P b).length = count xs.length P.length b := by
  induction P generalizing b with
  | nil => exact free_length xs b
  | cons e P ih =>
    obtain ⟨x,y⟩ := e
    cases b with
    | zero => simp [words, count_zero]
    | succ b =>
      simp only [words, List.length_append, List.length_map, List.length_cons, ih, count_pair]
      omega

private theorem free_mem (xs : List X) (p : X → Bool) (b : Nat)
    (small : (xs.filter p).length ≤ b) : xs.filter p ∈ freeWords xs b := by
  induction xs generalizing b with
  | nil => simp [freeWords]
  | cons x xs ih =>
    cases b with
    | zero =>
      rw [List.length_eq_zero_iff.mp (by omega : ((x :: xs).filter p).length = 0)]
      simp [freeWords]
    | succ b =>
      rw [freeWords]
      by_cases hx : p x = true
      · rw [List.filter_cons_of_pos hx] at small ⊢
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨xs.filter p,
          ih b (by simpa using small), rfl⟩))
      · rw [List.filter_cons_of_neg hx] at small ⊢
        exact List.mem_append.mpr (.inl (ih (b+1) small))

private def endpoints (P : List (X × X)) := P.flatMap (fun e => [e.1,e.2])

private theorem endpoint_length (P : List (X × X)) :
    (endpoints P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    change (_ :: _ :: endpoints P).length = _
    simp only [List.length_cons, ih]
    omega

private theorem words_mem (xs : List X) (P : List (X × X)) (p : X → Bool) (b : Nat)
    (small : ((endpoints P ++ xs).filter p).length ≤ b)
    (safe : ∀ e ∈ P, p e.1 = true → p e.2 = true → False) :
    (endpoints P ++ xs).filter p ∈ words xs P b := by
  induction P generalizing b with
  | nil => exact free_mem xs p b small
  | cons e P ih =>
    obtain ⟨x,y⟩ := e
    have rest : ∀ e ∈ P, p e.1 = true → p e.2 = true → False :=
      fun e he => safe e (by simp [he])
    cases b with
    | zero =>
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
      rw [h]
      simp [words]
    | succ b =>
      change ((x :: y :: (endpoints P ++ xs)).filter p).length ≤ b+1 at small
      change (x :: y :: (endpoints P ++ xs)).filter p ∈ _
      rw [words]
      by_cases hx : p x = true
      · have hy : ¬p y = true := safe (x,y) (by simp) hx
        rw [List.filter_cons_of_pos hx, List.filter_cons_of_neg hy] at small ⊢
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨_, ih b (by simpa using small) rest, rfl⟩))))
      · rw [List.filter_cons_of_neg hx] at small ⊢
        by_cases hy : p y = true
        · rw [List.filter_cons_of_pos hy] at small ⊢
          exact List.mem_append.mpr (.inr
            (List.mem_map.mpr ⟨_, ih b (by simpa using small) rest, rfl⟩))
        · rw [List.filter_cons_of_neg hy] at small ⊢
          exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (ih (b+1) small rest))))

/-- Put the disjoint pairs first and list the remaining free points last.
The two lists give the same ground set, with no repetition. -/
private theorem reorder (rows : List X) (P : List (X × X))
    (nd : rows.Nodup) (all : ∀ x, x ∈ rows) (pairs : (endpoints P).Nodup) :
    ∃ xs : List X, xs.length = rows.length - 2 * P.length ∧
      (endpoints P ++ xs).Nodup ∧ ∀ x, x ∈ endpoints P ++ xs := by
  let xs := rows.filter (fun x => decide (x ∉ endpoints P))
  have nd' : (endpoints P ++ xs).Nodup := by
    refine List.nodup_append.mpr ⟨pairs, List.Pairwise.filter _ nd, ?_⟩
    intro a ha b hb e
    have h : b ∉ endpoints P := of_decide_eq_true (List.mem_filter.mp hb).2
    exact h (e ▸ ha)
  have all' (x : X) : x ∈ endpoints P ++ xs := by
    by_cases hx : x ∈ endpoints P
    · exact List.mem_append.mpr (.inl hx)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨all x, decide_eq_true hx⟩))
  refine ⟨xs, ?_, nd', all'⟩
  have h := Nat.le_antisymm (subset_bound nd' (fun x _ => all x))
    (subset_bound nd (fun x _ => all' x))
  rw [List.length_append, endpoint_length] at h
  omega

/-- Distinct representatives of size at most cut that contain no full
forbidden pair inject into the list of valid subset descriptions. -/
theorem encoding : Diagonal.ShortMatch.PairBound count := by
  intro X C rows P cols hit cut nd all pairs distinct small safe inj
  obtain ⟨xs, length, nd', all'⟩ := reorder rows P nd all pairs
  let p := fun i x => decide (hit i x)
  let code := fun i => (endpoints P ++ xs).filter (p i)
  have mem (i : C) (x : X) : x ∈ code i ↔ hit i x := by
    simp only [code, List.mem_filter, all' x, true_and, p, decide_eq_true_eq]
  have maps (i : C) (hi : i ∈ cols) : code i ∈ words xs P cut := by
    apply words_mem
    · have h : (code i).length ≤ (rows.filter (p i)).length := by
        apply subset_bound (List.Pairwise.filter _ nd')
        intro x hx
        exact List.mem_filter.mpr ⟨all x, decide_eq_true ((mem i x).mp hx)⟩
      exact Nat.le_trans h (small i hi)
    · intro e he a b
      exact safe i hi e he (of_decide_eq_true a) (of_decide_eq_true b)
  have unique (i : C) (hi : i ∈ cols) (j : C) (hj : j ∈ cols) (e : code i = code j) :
      i = j := by
    apply inj i hi j hj
    intro x
    rw [← mem i x, ← mem j x, e]
  have h := injective_bound cols (words xs P cut) code distinct maps unique
  rw [words_length, length] at h
  exact h

end
end PairCount
