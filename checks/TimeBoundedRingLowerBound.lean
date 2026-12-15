import DistributedAlgorithms.TimeBoundedRingLowerBound

open DistributedAlgorithms.TimeBoundedRingLowerBound

namespace TimeBoundedRingLowerBoundChecks

def bothPorts : Protocol Nat Nat where
  init _ id := id
  sendRight _ t _ state := if t = 0 ∧ state = 0 then some (state + 1) else none
  sendLeft _ t _ state := if t = 0 ∧ state = 0 then some (state + 10) else none
  step _ _ _ _ left right := left.getD 0 + 10 * right.getD 0
  elected _ _ _ state := state = 101

def naturalIds (i : Fin 2) : Nat := i.val

example : totalSends bothPorts naturalIds 0 = 0 := by decide
example : totalSends bothPorts naturalIds 1 = 2 := by decide
example : totalSends bothPorts naturalIds 2 = 2 := by decide
example : stateAt bothPorts naturalIds allPorts 1 1 = 101 := by decide
example : stateAt bothPorts naturalIds (fun _ => (true, false)) 1 1 = 1 := by decide
example : transmissionMask bothPorts naturalIds 0 = (true, true) := by decide
example : transmissionMask bothPorts naturalIds 1 = (false, false) := by decide
example : UniqueElected bothPorts naturalIds 1 := by
  refine ⟨1, by decide, ?_⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 := by
    apply (show j.val = 0 ∨ j.val = 1 from by have := j.isLt; omega).imp Fin.ext Fin.ext
  rcases cases with rfl | rfl
  · contradiction
  · rfl

/-- A small, known pool can hand the leader privilege to a fixed identifier without sends. -/
def beacon : Protocol Nat Unit where
  init _ id := id
  sendRight _ _ _ _ := none
  sendLeft _ _ _ _ := none
  step _ _ _ state _ _ := state
  elected _ _ _ state := state = 0

example : UniqueElected beacon naturalIds 0 := by
  refine ⟨0, by decide, ?_⟩
  intro j hj
  exact Fin.ext (of_decide_eq_true hj)

example : totalSends beacon naturalIds 20 = 0 := by decide

#print axioms DistributedAlgorithms.FiniteRamsey.exists_threshold
#print axioms stateAt_window
#print axioms stateAt_transmissionMask
#print axioms observe_window
#print axioms observe_transmissionMask
#print axioms time_bounded_message_lower_bound
#print axioms time_bounded_election_worst_case

end TimeBoundedRingLowerBoundChecks
