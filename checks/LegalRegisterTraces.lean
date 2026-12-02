import DistributedAlgorithms.SharedMemory.LegalRegisterTraces

namespace DistributedAlgorithms.SharedMemory.LegalRegisterTraces.Checks

open SplitRegisterAgreement (VariableType Invocation Response register)

example (T : VariableType) : LegalFiniteTrace T [] :=
  (legalFiniteTrace_iff_replay ..).2 rfl

-- The same calls must observe the supplied initial value and acknowledge the write.
example : ¬ LegalFiniteTrace (register Nat 3)
    [(.read, .value 0), (.write 8, .ack), (.read, .value 8)] :=
  fun h => (by decide : (0 : Nat) ≠ 3) ((read_write_read_iff ..).1 h).1

example : ¬ LegalFiniteTrace (register Nat 0) [(.write 8, .value 8)] := by
  intro h
  cases (legalFiniteTrace_iff_replay ..).1 h

example : LegalFiniteTrace (register Nat 0)
    [(.read, .value 0), (.write 8, .ack), (.read, .value 8)] := printed_trace

example : ¬ LegalFiniteTrace (register Nat 0)
    [(.read, .value 0), (.write 8, .ack), (.read, .value 0)] := stale_read_illegal

-- After the one write, arbitrarily many reads can observe the new value.
private def calls : Nat → (register Nat 0).Invocation
  | 0 => .write 8
  | _ + 1 => .read

private theorem afterWrite (n : Nat) : streamState (register Nat 0) calls (n + 1) = (8 : Nat) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

example : ((infiniteExecution (register Nat 0) calls).actions).get? 0 =
    some (.write 8, .ack) := by rw [infiniteExecution_trace (register Nat 0) calls]; rfl

example (n : Nat) : ((infiniteExecution (register Nat 0) calls).actions).get? (n + 1) =
    some (.read, .value 8) := by
  rw [infiniteExecution_trace (register Nat 0) calls]
  exact congrArg (fun v : Nat => some (Invocation.read (X := Nat), Response.value v)) (afterWrite n)

#print axioms replay_invocations
#print axioms legalFiniteTrace_iff_replay
#print axioms infiniteExecution_stateAt
#print axioms infiniteExecution_trace
#print axioms read_write_read_iff
#print axioms printed_trace
#print axioms stale_read_illegal

end DistributedAlgorithms.SharedMemory.LegalRegisterTraces.Checks
