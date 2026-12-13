import DistributedAlgorithms.IOA.AsyncPerfectFailureDetector

open DistributedAlgorithms.IOA.AsyncPerfectFailureDetector

#print axioms Execution.known_origin_initialized
#print axioms Execution.ratified_witness
#print axioms Execution.decide_known_upper_bound
#print axioms Execution.validity
#print axioms Execution.unanimous_validity
#print axioms Execution.decision_integrity
#print axioms Execution.uniform_agreement
#print axioms Execution.detectorHistory_strongAccuracy
#print axioms Execution.detectorHistory_strongCompleteness
#print axioms Execution.wait_free_termination
#print axioms Execution.theorem_21_8

private def liveZero : ProcState 2 Bool :=
  { ProcState.init with inited := true, known := {0}, ratified := {0} }

private def zeroKnowsCrash : ProcState 2 Bool :=
  { liveZero with informed := {1}, stopped := {1} }

private def reportOnly (_ : ℕ) : Action 2 :=
  .informStopped 0 1

private def bothAlive : Fin 2 → ProcState 2 Bool :=
  fun i => if i = 0 then liveZero else ProcState.init

-- A report for a live peer cannot be an execution step.
example (next : Fin 2 → ProcState 2 Bool) :
    ¬ ValidStep (fun _ => false) reportOnly 0 bothAlive (.informStopped 0 1) next := by
  intro h
  have live := h.2.1
  change (bothAlive 1).alive = false at live
  simp [bothAlive, ProcState.init] at live

-- A report that has already been incorporated cannot reset ratifiers again.
example (next : Fin 2 → ProcState 2 Bool) :
    ¬ ValidStep (fun _ => false) reportOnly 0
      (fun i => if i = 0 then zeroKnowsCrash else { ProcState.init with alive := false })
      (.informStopped 0 1) next := by
  intro h
  exact h.2.2.1 (by decide)

-- An authentic but delayed report from a known stopped sender is ignored.
example :
    (recvUpdate 0 1 ⟨{0, 1}, ∅⟩ zeroKnowsCrash).known = {0} := by decide

-- Receipt of new information invalidates ratification of the previous vector.
example :
    (recvUpdate 0 1 ⟨{0, 1}, ∅⟩ { liveZero with ratified := {0, 1} }).ratified = {0} :=
  by decide

-- Receipt of an equal vector and stopped set records the peer's ratification.
example :
    (recvUpdate 0 1 liveZero.pair liveZero).ratified = {0, 1} := by decide

-- An unacknowledged live peer cannot be treated as having ratified the pair.
example : ¬ DecideEnabled liveZero := by
  intro h
  have hcovered := h.2.2.2
  have hmissing : (1 : Fin 2) ∉ liveZero.stopped ∪ liveZero.ratified := by decide
  exact hmissing (hcovered ▸ Finset.mem_univ 1)

-- The same actor can decide after learning its only peer has stopped.
example : DecideEnabled zeroKnowsCrash := by
  refine ⟨rfl, rfl, ⟨0, by decide⟩, ?_⟩
  decide

-- No majority premise is needed when only one of two ports survives.
example (e : Execution 2 Bool) (hf : e.Fair) (hi : e.AllCorrectInitialized)
    (h0 : e.Correct 0) (_h1 : ¬ e.Correct 1) :
    ∃ t v, (e.state t 0).decided = some v :=
  e.wait_free_termination hf hi 0 h0
