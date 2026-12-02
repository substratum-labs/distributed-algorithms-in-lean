import DistributedAlgorithms.IOA.DecisionLiveness

namespace IOADecisionLivenessChecks

open DistributedAlgorithms.IOA
open DecisionLiveness
open Validity (Action)

/-- Position 1 answers position 0 even though the two Booleans differ.
There is no event beyond position 1. -/
theorem different_values :
    let w := Word.ofList [Action.init false, .decide true]
    (singleDecision Bool).accepts w ∧ ¬ (recurringDecision Bool).accepts w := by
  dsimp only
  constructor
  · refine ⟨(Word.over_ofList_iff ..).2 ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · obtain rfl := List.mem_singleton.mp ha
        rfl
    · intro i v hit
      cases i with
      | zero => exact ⟨1, by decide, true, rfl⟩
      | succ n => cases n with
        | zero => cases hit
        | succ n => simp [Word.ofList] at hit
  · intro accepted
    obtain ⟨j, after, d, hit⟩ := accepted.2 0 false rfl 1
    have hj := (List.getElem?_eq_some_iff.mp hit).1
    simp at hj after
    omega

/-- The first input has an answer, but the last input has none. -/
theorem trailing_input :
    let w := Word.ofList [Action.init false, .decide true, .init true]
    ¬ (singleDecision Bool).accepts w ∧ ¬ (recurringDecision Bool).accepts w := by
  dsimp only
  have noLater {j : Nat} (after : 2 < j) (d : Bool) :
      (Word.ofList [Action.init false, .decide true, .init true]).get? j ≠ some (.decide d) := by
    intro hit
    have hj := (List.getElem?_eq_some_iff.mp hit).1
    simp at hj
    omega
  constructor
  · intro accepted
    obtain ⟨j, after, d, hit⟩ := accepted.2 2 true rfl
    exact noLater after d hit
  · intro accepted
    obtain ⟨j, after, d, hit⟩ := accepted.2 2 true rfl 2
    exact noLater (by simpa using after) d hit

theorem no_input {w : Word (Action V)} (over : w.Over (Validity.signature V).external)
    (none : ∀ i v, w.get? i ≠ some (.init v)) :
    (singleDecision V).accepts w ∧ (recurringDecision V).accepts w :=
  ⟨⟨over, fun i v hit => (none i v hit).elim⟩, ⟨over, fun i v hit => (none i v hit).elim⟩⟩

example : (singleDecision Empty).accepts (Word.ofList []) ∧
    (recurringDecision Empty).accepts (Word.ofList []) :=
  no_input ((Word.over_ofList_iff ..).2 (by simp)) (by simp [Word.ofList])

example (d : V) : (singleDecision V).accepts (Word.ofList [.decide d]) ∧
    (recurringDecision V).accepts (Word.ofList [.decide d]) := by
  apply no_input
  · exact (Word.over_ofList_iff ..).2 (fun _ ha => List.mem_singleton.mp ha ▸ rfl)
  · intro i v hit
    have h := List.mem_of_getElem? hit
    simp at h

/-- Even an input-free word must use the external alphabet. -/
example : ¬ (singleDecision Empty).accepts (Word.ofList [.other]) ∧
    ¬ (recurringDecision Empty).accepts (Word.ofList [.other]) := by
  constructor <;> intro h <;> cases h.1 0 .other rfl

#print axioms singleDecision_isLive
#print axioms recurringDecision_isLive
#print axioms different_values
#print axioms trailing_input
#print axioms no_input

end IOADecisionLivenessChecks
