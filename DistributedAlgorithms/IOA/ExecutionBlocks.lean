import DistributedAlgorithms.IOA.FairExtension
import DistributedAlgorithms.IOA.TracePropertyPrefix

/-! Concatenating an infinite sequence of nonempty finite execution blocks
into an infinite legal stateful path, supporting constructions such as
Lynch §10.9.3 (Theorem 10.44). -/
namespace DistributedAlgorithms.IOA

namespace Word

variable {α : Type}

theorem prepend_ofList (xs ys : List α) :
    prepend xs (ofList ys) = ofList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [prepend, ih, List.cons_append, ofList_cons]

/-- Concatenation of the first `i` blocks. -/
def blockPrefix (e : Nat → List α) : Nat → List α
  | 0 => []
  | i + 1 => blockPrefix e i ++ e i

@[simp] theorem blockPrefix_zero (e : Nat → List α) :
    blockPrefix e 0 = [] := rfl

@[simp] theorem blockPrefix_succ (e : Nat → List α) (i : Nat) :
    blockPrefix e (i + 1) = blockPrefix e i ++ e i := rfl

/-- Starting index of block `i` in the concatenation of `e`. -/
def blockOffset (e : Nat → List α) : Nat → Nat
  | 0 => 0
  | i + 1 => blockOffset e i + (e i).length

@[simp] theorem blockOffset_zero (e : Nat → List α) :
    blockOffset e 0 = 0 := rfl

@[simp] theorem blockOffset_succ (e : Nat → List α) (i : Nat) :
    blockOffset e (i + 1) = blockOffset e i + (e i).length := rfl

theorem blockPrefix_length (e : Nat → List α) (i : Nat) :
    (blockPrefix e i).length = blockOffset e i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [blockPrefix_succ, blockOffset_succ, ih]

theorem blockOffset_mono (e : Nat → List α) {i j : Nat} (h : i ≤ j) :
    blockOffset e i ≤ blockOffset e j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem le_blockOffset {e : Nat → List α} (nonempty : ∀ i, e i ≠ []) (i : Nat) :
    i ≤ blockOffset e i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hpos : 0 < (e i).length := List.length_pos_iff.mpr (nonempty i)
    simp only [blockOffset_succ]
    omega

private theorem blockPrefix_mono (e : Nat → List α) :
    Monotone (fun i => ofList (blockPrefix e i)) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (ofList_le_ofList_iff ..).2 ⟨e i, rfl⟩

theorem blockPrefix_getElem?_block (e : Nat → List α) (i j : Nat) :
    (blockPrefix e (i + 1))[blockOffset e i + j]? = (e i)[j]? := by
  rw [blockPrefix_succ, ← blockPrefix_length e i,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The prefixes of the concatenation determine its event word. Nonempty blocks
ensure that every index belongs to some prefix. -/
noncomputable def concatBlocks (e : Nat → List α) (_nonempty : ∀ i, e i ≠ []) : Word α :=
  chainUnion (fun i => ofList (blockPrefix e i)) (blockPrefix_mono e)

theorem concatBlocks_get?_of_lt {e : Nat → List α} (nonempty : ∀ i, e i ≠ [])
    {i k : Nat} (hk : k < blockOffset e i) :
    (concatBlocks e nonempty).get? k = (blockPrefix e i)[k]? := by
  have h : k < (blockPrefix e i).length := by rwa [blockPrefix_length]
  rw [List.getElem?_eq_getElem h]
  exact (chainUnion_get?_iff _ (blockPrefix_mono e) _ _).2
    ⟨i, List.getElem?_eq_getElem h⟩

theorem concatBlocks_get?_block {e : Nat → List α} (nonempty : ∀ i, e i ≠ [])
    (i : Nat) {j : Nat} (hj : j < (e i).length) :
    (concatBlocks e nonempty).get? (blockOffset e i + j) = (e i)[j]? := by
  have hk : blockOffset e i + j < blockOffset e (i + 1) := by
    simp only [blockOffset_succ]
    omega
  rw [concatBlocks_get?_of_lt nonempty hk, blockPrefix_getElem?_block]

private theorem blockOffset_exists_index_aux (e : Nat → List α) :
    ∀ n k, k < blockOffset e n → ∃ i j, i < n ∧ j < (e i).length ∧ k = blockOffset e i + j
  | 0, _, hk => by
    simp only [blockOffset_zero] at hk
    omega
  | n + 1, k, hk => by
    by_cases h : k < blockOffset e n
    · obtain ⟨i, j, hi, hj, rfl⟩ := blockOffset_exists_index_aux e n k h
      exact ⟨i, j, Nat.lt_succ_of_lt hi, hj, rfl⟩
    · refine ⟨n, k - blockOffset e n, Nat.lt_succ_self n, ?_, ?_⟩
      · simp only [blockOffset_succ] at hk
        omega
      · omega

/-- Forward coverage: every index `k` equals `blockOffset e i + j` for some
block `i` and within-block position `j < (e i).length`. -/
theorem blockOffset_exists_index {e : Nat → List α} (nonempty : ∀ i, e i ≠ []) (k : Nat) :
    ∃ i j, j < (e i).length ∧ k = blockOffset e i + j := by
  have hk : k < blockOffset e (k + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_blockOffset nonempty (k + 1))
  obtain ⟨i, j, _, hj, hk'⟩ := blockOffset_exists_index_aux e (k + 1) k hk
  exact ⟨i, j, hj, hk'⟩

end Word

namespace Path

variable {S Act : Type}

/-- Finite path formed by concatenating the first `i` blocks from `s`. -/
def prefixBlocks (s : S) (e : Nat → List (Act × S)) (i : Nat) : Path S Act :=
  ofList s (Word.blockPrefix e i)

/-- Infinite path formed by concatenating nonempty blocks `e` from `s`. -/
noncomputable def concatBlocks (s : S) (e : Nat → List (Act × S)) (nonempty : ∀ i, e i ≠ []) : Path S Act :=
  ⟨s, Word.concatBlocks e nonempty⟩

@[simp] theorem concatBlocks_start (s : S) (e : Nat → List (Act × S))
    (nonempty : ∀ i, e i ≠ []) :
    (concatBlocks s e nonempty).start = s := rfl

theorem prefixBlocks_succ_eq_join (s t : S) (e : Nat → List (Act × S)) (i : Nat) :
    prefixBlocks s e (i + 1) =
      (prefixBlocks s e i).join (Word.blockPrefix e i) (ofList t (e i)) := by
  change Path.mk s (Word.ofList (Word.blockPrefix e i ++ e i)) =
    Path.mk s (Word.prepend (Word.blockPrefix e i) (Word.ofList (e i)))
  rw [Word.prepend_ofList]

theorem prefixBlocks_stateAt_end {b : Nat → S} {e : Nat → List (Act × S)}
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) (i : Nat) :
    (prefixBlocks (b 0) e i).stateAt (Word.blockOffset e i) = b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hbound : (ofList (b i) (e i)).start =
        (prefixBlocks (b 0) e i).stateAt (Word.blockPrefix e i).length := by
      rw [Word.blockPrefix_length]
      exact ih.symm
    rw [prefixBlocks_succ_eq_join (b 0) (b i) e i, Word.blockOffset_succ,
      ← Word.blockPrefix_length e i,
      join_state_add (prefixBlocks (b 0) e i) (ofList (b i) (e i))
        (xs := Word.blockPrefix e i) rfl hbound]
    exact ends i

theorem prefixBlocks_stateAt_block {b : Nat → S} {e : Nat → List (Act × S)}
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) (i j : Nat) :
    (prefixBlocks (b 0) e (i + 1)).stateAt (Word.blockOffset e i + j) =
      (ofList (b i) (e i)).stateAt j := by
  have hbound : (ofList (b i) (e i)).start =
      (prefixBlocks (b 0) e i).stateAt (Word.blockPrefix e i).length := by
    rw [Word.blockPrefix_length]
    exact (prefixBlocks_stateAt_end ends i).symm
  rw [prefixBlocks_succ_eq_join (b 0) (b i) e i, ← Word.blockPrefix_length e i]
  exact join_state_add (prefixBlocks (b 0) e i) (ofList (b i) (e i))
    (xs := Word.blockPrefix e i) rfl hbound j

theorem prefixBlocks_legal {A : Automaton S Act} {b : Nat → S} {e : Nat → List (Act × S)}
    (legal : ∀ i, (ofList (b i) (e i)).Legal A)
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) (i : Nat) :
    (prefixBlocks (b 0) e i).Legal A := by
  induction i with
  | zero =>
    intro n a t he
    change ([] : List (Act × S))[n]? = some (a, t) at he
    simp at he
  | succ i ih =>
    have hbound : (ofList (b i) (e i)).start =
        (prefixBlocks (b 0) e i).stateAt (Word.blockPrefix e i).length := by
      rw [Word.blockPrefix_length]
      exact (prefixBlocks_stateAt_end ends i).symm
    rw [prefixBlocks_succ_eq_join (b 0) (b i) e i]
    exact join_legal ih (xs := Word.blockPrefix e i) rfl hbound (legal i)

theorem concatBlocks_event_of_lt (s : S) {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ []) {i k : Nat} (hk : k < Word.blockOffset e i) :
    (concatBlocks s e nonempty).events.get? k = (prefixBlocks s e i).events.get? k :=
  Word.concatBlocks_get?_of_lt nonempty hk

theorem concatBlocks_event (s : S) {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ []) (i : Nat) {j : Nat} (hj : j < (e i).length) :
    (concatBlocks s e nonempty).events.get? (Word.blockOffset e i + j) = (e i)[j]? :=
  Word.concatBlocks_get?_block nonempty i hj

theorem concatBlocks_stateAt_of_le (s : S) {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ []) {i n : Nat} (hn : n ≤ Word.blockOffset e i) :
    (concatBlocks s e nonempty).stateAt n = (prefixBlocks s e i).stateAt n := by
  apply stateAt_eq_of_prefix (r := concatBlocks s e nonempty)
    (q := prefixBlocks s e i) rfl n
  intro k hk
  exact concatBlocks_event_of_lt s nonempty (Nat.lt_of_lt_of_le hk hn)

theorem concatBlocks_stateAt_offset {b : Nat → S} {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ [])
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) (i : Nat) :
    (concatBlocks (b 0) e nonempty).stateAt (Word.blockOffset e i) = b i := by
  rw [concatBlocks_stateAt_of_le (b 0) nonempty (Nat.le_refl _)]
  exact prefixBlocks_stateAt_end ends i

theorem concatBlocks_stateAt_block {b : Nat → S} {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ [])
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1))
    (i : Nat) {j : Nat} (hj : j ≤ (e i).length) :
    (concatBlocks (b 0) e nonempty).stateAt (Word.blockOffset e i + j) =
      (ofList (b i) (e i)).stateAt j := by
  have hle : Word.blockOffset e i + j ≤ Word.blockOffset e (i + 1) := by
    simp only [Word.blockOffset_succ]
    omega
  rw [concatBlocks_stateAt_of_le (b 0) nonempty hle]
  exact prefixBlocks_stateAt_block ends i j

theorem concatBlocks_legal {A : Automaton S Act} {b : Nat → S} {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ [])
    (legal : ∀ i, (ofList (b i) (e i)).Legal A)
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) :
    (concatBlocks (b 0) e nonempty).Legal A := by
  intro n a t he
  have hn : n < Word.blockOffset e (n + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Word.le_blockOffset nonempty (n + 1))
  rw [concatBlocks_stateAt_of_le (b 0) nonempty (Nat.le_of_lt hn)]
  rw [concatBlocks_event_of_lt (b 0) nonempty hn] at he
  exact prefixBlocks_legal legal ends (n + 1) n a t he

theorem concatBlocks_isExecution {A : Automaton S Act} {b : Nat → S} {e : Nat → List (Act × S)}
    (init : A.initial (b 0))
    (nonempty : ∀ i, e i ≠ [])
    (legal : ∀ i, (ofList (b i) (e i)).Legal A)
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) :
    (concatBlocks (b 0) e nonempty).IsExecution A :=
  ⟨init, concatBlocks_legal nonempty legal ends⟩

/-- Forward coverage for the block-concatenated path: every event index `k`
lies within some block `i` at offset `j`, matching both its event and state. -/
theorem concatBlocks_locate {b : Nat → S} {e : Nat → List (Act × S)}
    (nonempty : ∀ i, e i ≠ [])
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) (k : Nat) :
    ∃ i j, j < (e i).length ∧ k = Word.blockOffset e i + j ∧
      (concatBlocks (b 0) e nonempty).events.get? k = (e i)[j]? ∧
      (concatBlocks (b 0) e nonempty).stateAt k = (ofList (b i) (e i)).stateAt j := by
  obtain ⟨i, j, hj, rfl⟩ := Word.blockOffset_exists_index nonempty k
  exact ⟨i, j, hj, rfl, concatBlocks_event (b 0) nonempty i hj,
    concatBlocks_stateAt_block nonempty ends i (Nat.le_of_lt hj)⟩

/-- Bundled construction of a legal execution path from nonempty finite blocks
linked at boundary states `b`. -/
theorem concatBlocks_exists {A : Automaton S Act} (b : Nat → S) (e : Nat → List (Act × S))
    (nonempty : ∀ i, e i ≠ [])
    (legal : ∀ i, (ofList (b i) (e i)).Legal A)
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) :
    ∃ (r : Path S Act) (offset : Nat → Nat),
      r.start = b 0 ∧
      r.Legal A ∧
      offset 0 = 0 ∧
      (∀ i, offset (i + 1) = offset i + (e i).length) ∧
      (∀ i, i ≤ offset i) ∧
      (∀ i j, j < (e i).length → r.events.get? (offset i + j) = (e i)[j]?) ∧
      (∀ i, r.stateAt (offset i) = b i) ∧
      (∀ i j, j ≤ (e i).length → r.stateAt (offset i + j) = (ofList (b i) (e i)).stateAt j) ∧
      (∀ k, ∃ i j, j < (e i).length ∧ k = offset i + j) :=
  ⟨concatBlocks (b 0) e nonempty, Word.blockOffset e,
    rfl,
    concatBlocks_legal nonempty legal ends,
    rfl,
    fun _ => rfl,
    Word.le_blockOffset nonempty,
    fun i _ hj => concatBlocks_event (b 0) nonempty i hj,
    concatBlocks_stateAt_offset nonempty ends,
    fun i _ hj => concatBlocks_stateAt_block nonempty ends i hj,
    Word.blockOffset_exists_index nonempty⟩

end Path

end DistributedAlgorithms.IOA
