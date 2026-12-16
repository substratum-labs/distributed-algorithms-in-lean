import DistributedAlgorithms.IOA.AsyncLamportMutex
import DistributedAlgorithms.IOA.AsyncNetworkMutex

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint

namespace LamportAccountingChecks

open DistributedAlgorithms.LogicalTime.LamportMutex

private def config (left right : NodeState 2) (forward backward : List (MutexMsg 2)) :
    MutexConfig 2
  | .inl i => if i = 0 then left else right
  | .inr (i, j) => if (i, j) = (0, 1) then forward else if (i, j) = (1, 0) then backward else []

private def idle := initState 2
private def request : ReqId 2 := ⟨1, 0⟩
private def trying : NodeState 2 :=
  { idle with clock := 1, phase := .trying, myReq := some request, pending := [request] }
private def queued : NodeState 2 :=
  { trying with outbox := fun j => if j = 1 then [.req request] else [] }

private def peerAck : NodeState 2 :=
  { idle with
    clock := 2
    pending := [request]
    lastSeen := fun i => if i = 0 then 1 else 0
    outbox := fun i => if i = 0 then [.ack 2] else [] }

private def peerWait : NodeState 2 := { peerAck with outbox := fun _ => [] }

private def acknowledged : NodeState 2 :=
  { trying with
    clock := 3
    lastSeen := fun i => if i = 1 then 2 else 0 }

private def critical : NodeState 2 := { acknowledged with phase := .critical }

private def releasing : NodeState 2 :=
  { acknowledged with
    clock := 4
    phase := .idle
    myReq := none
    pending := []
    outbox := fun i => if i = 1 then [.rel 4 request] else [] }

private def released : NodeState 2 := { releasing with outbox := fun _ => [] }

private def peerDone : NodeState 2 :=
  { peerWait with
    clock := 5
    pending := []
    lastSeen := fun i => if i = 0 then 4 else 0 }

private def events : List (MutexAct 2 × MutexConfig 2) :=
  [(.invoke 0 (), config queued idle [] []),
   (.send (0, 1) (.req request), config trying idle [.req request] []),
   (.receive (0, 1) (.req request), config trying peerAck [] []),
   (.send (1, 0) (.ack 2), config trying peerWait [] [.ack 2]),
   (.receive (1, 0) (.ack 2), config acknowledged peerWait [] []),
   (.respond 0 (), config critical peerWait [] []),
   (.internal 0 (), config releasing peerWait [] []),
   (.send (0, 1) (.rel 4 request), config released peerWait [.rel 4 request] []),
   (.receive (0, 1) (.rel 4 request), config released peerDone [] [])]

private def run : Path (MutexConfig 2) (MutexAct 2) :=
  ⟨config idle idle [] [], Word.ofList events⟩

set_option maxHeartbeats 1000000 in
private theorem run_legal : run.IsExecution (network 2) := by
  refine ⟨?_, ?_⟩
  · intro c
    cases c with
    | inl i => fin_cases i <;> rfl
    | inr e =>
      obtain ⟨i, j⟩ := e
      fin_cases i <;> fin_cases j <;> rfl
  · intro k a s h
    have hk : k < 9 := by
      have hp : events[k]? = some (a, s) := h
      exact (List.getElem?_eq_some_iff.mp hp).1
    interval_cases k <;> simp only [run, Word.ofList, events, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩
    all_goals
      refine ⟨?_, ?_⟩
      · intro hAbsent
        have absent := (familyRole_absent_iff _ _).mp hAbsent
        have h0 := absent (.inl (0 : Fin 2))
        have h1 := absent (.inl (1 : Fin 2))
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener,
          completeTopo] at h0 h1
      · intro c
        cases c with
        | inl i =>
          fin_cases i <;> simp [Participates, family, endpoints, nodeAutomaton, role,
            PointToPoint.control, listener, completeTopo, run, Path.stateAt, Word.ofList,
            events, config, queued, trying, idle, initState, request, Function.update, funext_iff,
            peerAck, peerWait, acknowledged, critical, releasing, released, peerDone,
            IsAcked, IsMinPending, MutexMsg.ts]; try rfl
        | inr e =>
          obtain ⟨i, j⟩ := e
          fin_cases i <;> fin_cases j <;>
            simp [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single,
              SerialFIFO.channel, run, Path.stateAt, Word.ofList, events, config] <;> rfl

/-- A legal two-node prefix sends a request before any critical-section entry. -/
theorem sent_before_entry :
    run.IsExecution (network 2) ∧ sentMsgs run 2 = 1 ∧
      numEntries run 2 = 1 ∧ numExits run 2 = 0 ∧
      ∀ k ≤ 2, ∀ i, (node (run.stateAt k) i).phase ≠ .critical := by
  refine ⟨run_legal, rfl, rfl, rfl, ?_⟩
  intro k hk i
  interval_cases k <;> fin_cases i <;> decide

/-- Replacing attempts by actual grants gives a false prefix bound. -/
theorem grant_bound_counterexample :
    ¬ sentMsgs run 2 ≤ 3 * (2 - 1) * Word.rank (fun k =>
      match run.events.get? k with
      | some (.respond _ _, _) => true
      | _ => false) 2 := by decide

/-- Even the attempt-based bound is strict after sending the first request. -/
theorem prefix_equality_counterexample :
    sentMsgs run 2 < 3 * (2 - 1) * numEntries run 2 := by decide

/-- The same run grants the request, exits, and drains one release, for three wire sends. -/
theorem drained_cycle :
    run.IsExecution (network 2) ∧ sentMsgs run 9 = 3 ∧ numExits run 9 = 1 ∧
      (∀ i, (node (run.stateAt 9) i).phase = .idle) ∧
      (∀ i j, (node (run.stateAt 9) i).outbox j = []) ∧
      (∀ e, wire (run.stateAt 9) e = []) := by
  refine ⟨run_legal, rfl, rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl

example : sentMsgs run 9 = 3 * (2 - 1) * numExits run 9 := by
  obtain ⟨legal, _, _, idleAtCut, outboxes, wires⟩ := drained_cycle
  exact lamport_mutex_messages_at_drained_cut legal ⟨idleAtCut, outboxes, fun i j => wires (i, j)⟩

end LamportAccountingChecks

namespace RAAccountingChecks

open DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex

/-- The first attempt sends one request, while both processes are still outside the critical section. -/
theorem sent_before_entry :
    ∃ s, RAStep 2 (raInit 2) (.enterTry 0) s ∧ s.reqSends = 1 ∧
      s.replySends = 0 ∧ s.numTries = 1 ∧ s.status 0 = .trying ∧ s.status 1 = .rem := by
  exact ⟨_, RAStep.enterTry (raInit 2) 0 rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reachable first request makes the attempt-based bound strict. -/
theorem prefix_equality_counterexample :
    ∃ s, RAStep 2 (raInit 2) (.enterTry 0) s ∧
      s.reqSends + s.replySends < 2 * (2 - 1) * s.numTries := by
  obtain ⟨s, step, req, reply, tries, _, _⟩ := sent_before_entry
  exact ⟨s, step, by rw [req, reply, tries]; decide⟩

/-- A legal two-node history reaches the first entry after exactly one request and one reply. -/
theorem completed_entry :
    ∃ s₁ s₂ s₃ s₄, RAStep 2 (raInit 2) (.enterTry 0) s₁ ∧
      RAStep 2 s₁ (.recvReq 0 1 1) s₂ ∧ RAStep 2 s₂ (.recvReply 1 0) s₃ ∧
      RAStep 2 s₃ (.enterCrit 0) s₄ ∧ s₄.reqSends = 1 ∧ s₄.replySends = 1 ∧
      s₄.status 0 = .crit ∧ s₄.status 1 = .rem := by
  refine ⟨_, _, _, _, RAStep.enterTry (raInit 2) 0 rfl,
    RAStep.recvReq _ 0 1 1 [] (by decide) rfl,
    RAStep.recvReply _ 1 0 (by decide) (by decide),
    RAStep.enterCrit _ 0 rfl ?_, rfl, rfl, rfl, rfl⟩
  intro j h
  fin_cases j
  · exact (h rfl).elim
  · rfl

example : ∃ s, RASteps 2 (raInit 2) [.enterTry 0] s ∧
    ¬ raTotalSends s ≤ 2 * (2 - 1) * raEnterCritCount [.enterTry (0 : Fin 2)] := by
  obtain ⟨s, step, req, reply, _, _, _⟩ := sent_before_entry
  refine ⟨s, .cons _ step (.nil _), ?_⟩
  change ¬ s.reqSends + s.replySends ≤ 0
  rw [req, reply]
  decide

example : ∃ s, ∃ events, RASteps 2 (raInit 2) events s ∧
    raEnterCritCount events = 1 ∧ raTotalSends s = 2 * (2 - 1) * raEnterCritCount events := by
  obtain ⟨_, _, _, s, trying, request, reply, enter, _, _, left, right⟩ := completed_entry
  let events : List (RAAction 2) := [.enterTry 0, .recvReq 0 1 1, .recvReply 1 0, .enterCrit 0]
  have steps : RASteps 2 (raInit 2) events s :=
    .cons _ trying (.cons _ request (.cons _ reply (.cons _ enter (.nil _))))
  refine ⟨s, events, steps, rfl, ra_messages_at_completed_entries steps ?_⟩
  intro i
  fin_cases i
  · simp [left]
  · simp [right]

end RAAccountingChecks

#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_safety
#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_messages_bound
#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_message_accounting
#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_drained_entries_eq_exits
#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_messages_at_drained_cut
#print axioms DistributedAlgorithms.LogicalTime.LamportMutex.lamport_mutex_eventually_enters
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_mutex_safety
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_message_complexity
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_message_accounting
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.RASteps.trans
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.RASteps.snoc
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.RASteps.to_reflTransGen
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.RASteps.to_raReach
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_enterCrit_trying_conservation_from
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_enterCrit_trying_conservation
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_pendingReplies_eq_zero_of_no_trying
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_entries_eq_tries_of_no_trying
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_messages_at_completed_entries
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.RAFairRun.prefix_steps
#print axioms DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex.ra_mutex_liveness
#print axioms LamportAccountingChecks.sent_before_entry
#print axioms LamportAccountingChecks.grant_bound_counterexample
#print axioms LamportAccountingChecks.prefix_equality_counterexample
#print axioms LamportAccountingChecks.drained_cycle
#print axioms RAAccountingChecks.sent_before_entry
#print axioms RAAccountingChecks.prefix_equality_counterexample
#print axioms RAAccountingChecks.completed_entry
