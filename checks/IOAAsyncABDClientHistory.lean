import DistributedAlgorithms.IOA.AsyncABDClientHistory

open DistributedAlgorithms.IOA PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence
open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

#print axioms abd_swmr_stop_free_history
#print axioms abd_swmr_invocation_eventually_matched
#print axioms abd_swmr_prefix_wellFormed
#print axioms abd_swmr_crash_prefix_interval
#print axioms abd_swmr_client_progress

namespace ABDClientHistoryControl

private def initial : ABDConfig 1 Nat
  | .inl _ => initState 0
  | .inr _ => []

private def written : ABDConfig 1 Nat
  | .inl _ => { initState 0 with val := 7, tag := 1, phase := .writing 7 1 Finset.univ ∅ }
  | .inr _ => []

private def stopped : ABDConfig 1 Nat
  | .inl i => { node written i with stopped := true }
  | .inr _ => []

private def crashed : Path (ABDConfig 1 Nat) (ABDAct 1 Nat) :=
  .ofList initial [(.invoke 0 (.write 7), written), (.stop 0, stopped)]

private theorem crashRun : crashed.IsExecution (network 0 0) := by
  refine ⟨?_, ?_⟩
  · intro c
    cases c <;> rfl
  · intro k a t hit
    change [((.invoke 0 (.write 7) : ABDAct 1 Nat), written),
      ((.stop 0 : ABDAct 1 Nat), stopped)][k]? = some (a, t) at hit
    cases k with
    | zero =>
        cases hit
        refine ⟨?_, ?_⟩
        · have role := familyRole_of_participant (family (endpoints (0 : Nat) 0))
            (compatible (endpoints (0 : Nat) 0)) (.inl (0 : Fin 1)) (.invoke 0 (.write 7))
          simp [PointToPoint.family_role, PointToPoint.role, PointToPoint.control, listener] at role
          change familyRole _ _ ≠ .absent
          rcases role with h | h <;> rw [h] <;> decide
        · intro c
          cases c with
          | inl i =>
              have : i = 0 := Subsingleton.elim ..; subst i
              simp [Participates, family, endpoints, nodeAutomaton, initial, written, initState,
                PointToPoint.role, PointToPoint.control, listener, Path.stateAt, crashed, Path.ofList]
          | inr e =>
              simp [Participates, family, fifo, LabeledFIFO.channel, port, initial, written,
                Path.stateAt, crashed, Path.ofList]
              rfl
    | succ k =>
        cases k with
        | zero =>
            cases hit
            refine ⟨?_, ?_⟩
            · have role := familyRole_of_participant (family (endpoints (0 : Nat) 0))
                (compatible (endpoints (0 : Nat) 0)) (.inl (0 : Fin 1)) (.stop 0)
              simp [PointToPoint.family_role, PointToPoint.role, PointToPoint.control, listener] at role
              change familyRole _ _ ≠ .absent
              rcases role with h | h <;> rw [h] <;> decide
            · intro c
              cases c with
              | inl i =>
                  have : i = 0 := Subsingleton.elim ..; subst i
                  simp [Participates, family, endpoints, nodeAutomaton, stopped,
                    PointToPoint.role, PointToPoint.control, listener, Path.stateAt, crashed,
                    Path.ofList, Word.ofList]
              | inr e =>
                  simp [Participates, family, fifo, LabeledFIFO.channel, port, stopped, written,
                    Path.stateAt, crashed, Path.ofList, Word.ofList]
                  rfl
        | succ k => cases k <;> cases hit

private theorem crashClient : SWMRWellFormedClient 0 crashed := by
  intro k i inp t hit
  change [((.invoke 0 (.write 7) : ABDAct 1 Nat), written),
    ((.stop 0 : ABDAct 1 Nat), stopped)][k]? = some (.invoke i inp, t) at hit
  cases k with
  | zero =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (i = 0 ∧ inp = .write 7) ∧ t = written := by
        simpa using hit.symm
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ k => cases k with
    | zero => cases hit
    | succ k => cases k <;> cases hit

private theorem stoppedWriteHistory :
    prefixHistory crashed 2 = [.invoke ⟨0, 0⟩ (.write 7)] := rfl

/-- The actual stopped execution is outside the all-completed premise. -/
example : ¬ AllCompleted (prefixHistory crashed 2) := by
  rw [stoppedWriteHistory]
  intro complete
  obtain ⟨r, hr⟩ := complete ⟨0, by decide⟩ rfl
  have index : r.val = 0 := by have := r.isLt; simp only [List.length_singleton] at this; omega
  have zero : r = ⟨0, by decide⟩ := Fin.ext index
  rw [zero] at hr
  cases hr.2

/-- The new safety theorem still supplies an interval witness. -/
example : ∃ points, IntervalWitness registerStep 0 (prefixHistory crashed 2) points :=
  abd_swmr_crash_prefix_interval crashRun crashClient 2

private theorem inputRoles :
    (network (0 : Nat) (0 : Fin 1)).role (.stop 0) = .input ∧
    (network (0 : Nat) (0 : Fin 1)).role (.invoke 0 .read) = .input := by
  constructor <;>
    simp [DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR.network, PointToPoint.network, familyProduct, familyRole,
      PointToPoint.family_role, PointToPoint.role, PointToPoint.control, listener]

/-- The network accepts the input at an idle stopped port. The well-formed
client discipline still rejects this executable path. -/
example : ∃ r : Path (ABDConfig 1 Nat) (ABDAct 1 Nat),
    r.IsExecution (network 0 0) ∧ ¬ SWMRWellFormedClient 0 r := by
  obtain ⟨halted, stop⟩ := (network (0 : Nat) (0 : Fin 1)).input_enabled
    initial (.stop 0) inputRoles.1
  obtain ⟨next, invoke⟩ := (network (0 : Nat) (0 : Fin 1)).input_enabled
    halted (.invoke 0 .read) inputRoles.2
  let r : Path (ABDConfig 1 Nat) (ABDAct 1 Nat) :=
    Path.ofList initial [(.stop 0, halted), (.invoke 0 .read, next)]
  have run : r.IsExecution (network 0 0) := by
    refine ⟨crashRun.1, ?_⟩
    intro k a t hit
    change [((.stop 0 : ABDAct 1 Nat), halted), ((.invoke 0 .read : ABDAct 1 Nat), next)][k]? =
      some (a, t) at hit
    cases k with
    | zero => cases hit; exact stop
    | succ k => cases k with
      | zero => cases hit; exact invoke
      | succ k => cases k <;> cases hit
  have stoppedIdle : (node halted 0).phase = .idle ∧ (node halted 0).stopped = true := by
    have localStop := stop.2 (.inl (0 : Fin 1))
    have update : node halted 0 = { node initial 0 with stopped := true } := by
      simpa [Participates, family, endpoints, nodeAutomaton, PointToPoint.role,
        PointToPoint.control, listener] using localStop
    rw [update]
    exact ⟨rfl, rfl⟩
  refine ⟨r, run, ?_⟩
  intro client
  have bad : (node halted 0).stopped = false := (client 1 0 .read next rfl).2.1
  rw [stoppedIdle.2] at bad
  cases bad

end ABDClientHistoryControl
