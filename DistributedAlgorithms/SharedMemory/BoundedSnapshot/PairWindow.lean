import Mathlib.Data.Bool.Basic

namespace DistributedAlgorithms.SharedMemory.BoundedSnapshot

/-! A reader/writer handshake during a window with a fixed probe bit. -/

/-- Projection of one writer's publication record and unfinished handshake
onto one reader's bit. The scan fixes its own reader bit during this window. -/
structure PairWindow where
  published : Bool
  toggle : Bool
  nextBit : Option Bool
  deriving DecidableEq

inductive PairWindow.Step (readerBit : Bool) : PairWindow → Nat → PairWindow → Prop where
  | idle (s) : Step readerBit s 0 s
  | sample (s) : s.nextBit = none →
      Step readerBit s 0 { s with nextBit := some (!readerBit) }
  | publish (s bit) : s.nextBit = some bit →
      Step readerBit s 1 ⟨bit, !s.toggle, none⟩

inductive PairWindow.Run (readerBit : Bool) (start : PairWindow) : Nat → PairWindow → Prop where
  | empty : Run readerBit start 0 start
  | append {n m mid finish} (before : Run readerBit start n mid)
      (last : Step readerBit mid m finish) : Run readerBit start (n + m) finish

theorem PairWindow.Run.handshake_invariant {readerBit start n finish}
    (run : Run readerBit start n finish) :
    (finish.nextBit = some readerBit → n = 0) ∧
    (finish.published = readerBit → n ≤ 1) ∧
    (n = 0 → finish.toggle = start.toggle) ∧
    (n = 1 → finish.toggle = !start.toggle) := by
  induction run with
  | empty => simp
  | append before last ih =>
    cases last with
    | idle => exact ih
    | sample _ =>
      refine ⟨?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      intro impossible
      have same := Option.some.inj impossible
      cases readerBit <;> cases same
    | publish bit pending =>
      refine ⟨by simp, ?_, by omega, ?_⟩
      · intro matched
        change bit = readerBit at matched
        have nZero := ih.1 (matched ▸ pending)
        omega
      · intro one
        have unchanged := ih.2.2.1 (by omega)
        exact congrArg (fun bit => !bit) unchanged

/-- If the second sample matches the reader bit, at most one write can
have occurred since the first sample. Its toggle rules out that last case. -/
theorem PairWindow.Run.clean_pair_no_publication {readerBit start n finish}
    (run : Run readerBit start n finish) (matched : finish.published = readerBit)
    (sameToggle : finish.toggle = start.toggle) : n = 0 := by
  have inv := run.handshake_invariant
  have limit := inv.2.1 matched
  by_contra nonzero
  have flipped := inv.2.2.2 (by omega)
  rw [sameToggle] at flipped
  cases h : start.toggle <;> simp [h] at flipped

theorem PairWindow.Run.zero_publications_preserve_record {readerBit start n finish}
    (run : Run readerBit start n finish) (none : n = 0) :
    finish.published = start.published ∧ finish.toggle = start.toggle := by
  induction run with
  | empty => exact ⟨rfl, rfl⟩
  | append before last ih =>
    cases last with
    | idle => exact ih none
    | sample _ => exact ih none
    | publish _ _ => omega

/-- From the scanner's handshake read through its second collect, either
the pair looks clean or there was a real publication by this writer.
The handshake read and write are separated by an arbitrary interleaving. -/
theorem PairWindow.dirty_implies_publication {oldReaderBit : Bool} {start beforeArm left right : PairWindow}
    {before after between : Nat}
    (arming : Run oldReaderBit start before beforeArm)
    (collecting : Run start.published beforeArm after left)
    (checking : Run start.published left between right)
    (dirty : left.published ≠ start.published ∨ right.published ≠ start.published ∨
      left.toggle ≠ right.toggle) :
    0 < before + after + between := by
  by_cases some : 0 < before + after + between
  · exact some
  exfalso
  obtain ⟨first, _⟩ := arming.zero_publications_preserve_record (by omega)
  obtain ⟨second, _⟩ := collecting.zero_publications_preserve_record (by omega)
  obtain ⟨third, unchanged⟩ := checking.zero_publications_preserve_record (by omega)
  exact (dirty.elim (fun changed => changed (second.trans first)) (fun rest =>
    rest.elim (fun changed => changed (third.trans (second.trans first)))
      (fun changed => changed unchanged.symm)))

end DistributedAlgorithms.SharedMemory.BoundedSnapshot
