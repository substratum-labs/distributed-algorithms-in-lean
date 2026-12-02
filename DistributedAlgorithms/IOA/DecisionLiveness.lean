import DistributedAlgorithms.IOA.Invariants

/-! Decision liveness in Lynch, *Distributed Algorithms*, §8.5.3,
Example 8.5.3 (p. 219). Both specifications concern external words. -/
namespace DistributedAlgorithms.IOA.DecisionLiveness

open Validity (Action)

/-- Each input has some decision strictly after it. -/
def singleDecision (V : Type) : TraceProperty (Action V) where
  sig := Validity.signature V
  accepts w := w.Over (Validity.signature V).external ∧
    ∀ i v, w.get? i = some (.init v) → ∃ j > i, ∃ d, w.get? j = some (.decide d)
  accepts_over := And.left

/-- After each input, decision positions exceed every proposed bound. -/
def recurringDecision (V : Type) : TraceProperty (Action V) where
  sig := Validity.signature V
  accepts w := w.Over (Validity.signature V).external ∧
    ∀ i v, w.get? i = some (.init v) → ∀ k : Nat,
      ∃ j > max i k, ∃ d, w.get? j = some (.decide d)
  accepts_over := And.left

/-- One final output answers every input in the finite prefix. -/
theorem singleDecision_isLive (V : Type) : (singleDecision V).IsLive := by
  intro xs over
  by_cases hasInput : ∃ v, Action.init v ∈ xs
  · obtain ⟨d, _⟩ := hasInput
    let ys := xs ++ [.decide d]
    refine ⟨Word.ofList ys, ⟨?_, ?_⟩, (Word.ofList_le_ofList_iff ..).2 ⟨_, rfl⟩⟩
    · apply (Word.over_ofList_iff ..).2
      intro a ha
      rcases List.mem_append.mp ha with old | last
      · exact (Word.over_ofList_iff ..).1 over a old
      · obtain rfl := List.mem_singleton.mp last
        rfl
    · intro i v hit
      have last : (Word.ofList ys).get? xs.length = some (.decide d) := by
        simp [ys, Word.ofList]
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (show ys[i]? = _ from hit)
      have bound : i < xs.length + 1 := by simpa [ys] using hi
      have ne : i ≠ xs.length := by
        rintro rfl
        cases last.symm.trans hit
      exact ⟨xs.length, by omega, d, last⟩
  · exact ⟨Word.ofList xs, ⟨over, fun _ v hit =>
      (hasInput ⟨v, List.mem_of_getElem? hit⟩).elim⟩, le_rfl⟩

/-- A constant stream of decisions supplies an output beyond every bound. -/
theorem recurringDecision_isLive (V : Type) : (recurringDecision V).IsLive := by
  intro xs over
  by_cases hasInput : ∃ v, Action.init v ∈ xs
  · obtain ⟨d, _⟩ := hasInput
    let tail := Word.ofStream fun _ => Action.decide d
    refine ⟨Word.prepend xs tail, ⟨?_, ?_⟩, ?_⟩
    · intro i a hit
      by_cases hi : i < xs.length
      · rw [Word.prepend_get?_lt _ _ hi] at hit
        exact over i a hit
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
        rw [Word.prepend_get?_add] at hit
        cases hit
        rfl
    · intro i _ _ k
      exact ⟨xs.length + (max i k + 1), by omega, d, Word.prepend_get?_add ..⟩
    · intro i a hit
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (show xs[i]? = some a from hit)
      exact (Word.prepend_get?_lt _ _ hi).trans hit
  · exact ⟨Word.ofList xs, ⟨over, fun _ v hit =>
      (hasInput ⟨v, List.mem_of_getElem? hit⟩).elim⟩, le_rfl⟩

end DistributedAlgorithms.IOA.DecisionLiveness
