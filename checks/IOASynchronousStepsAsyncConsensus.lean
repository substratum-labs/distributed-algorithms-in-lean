import DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus

open DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus

namespace SynchronousStepsAsyncConsensusChecks

private def protocol : SyncProtocol 2 Nat (List (Fin 2 × Nat)) where
  init _ _ := []
  transition _ _ _ inbox := ⟨inbox, [], none⟩

private def receiver : SimState 2 Nat (List (Fin 2 × Nat)) where
  clock := 0
  protoState := []
  outLog := fun _ => []
  known := fun _ => []
  cursor := fun _ => 0
  inboxes := []

private def firstCarrier := [(0, 7), (1, 8)]
private def extendedCarrier := [(0, 7), (1, 8), (1, 9)]

private def atZero := (simTransition protocol 1 receiver (some (0, extendedCarrier))).localState
private def atOne := (simTransition protocol 1 atZero (some (0, firstCarrier))).localState
private def atTwo := (simTransition protocol 1 atOne none).localState
private def atThree := (simTransition protocol 1 atTwo (some (0, extendedCarrier))).localState

-- A carrier arriving early cannot cause a receive at the virtual send tick.
example : atZero.protoState = [] ∧ atOne.protoState = [(0, 7)] := by decide

-- The late shorter snapshot cannot discard the newer payloads or reorder equal-tag sends.
example : atOne.known 0 = extendedCarrier ∧ atTwo.protoState = [(0, 8), (0, 9)] := by decide

-- Repeated snapshots never duplicate a logical delivery.
example : atThree.protoState = [] ∧ atThree.cursor 0 = 3 := by decide

private def wireProtocol : SyncProtocol 2 Nat Unit where
  init _ _ := ()
  transition p k _ _ :=
    ⟨(), if p = 0 ∧ k = 0 then [(1, 7)] else [], none⟩

private def inputs : Fin 2 → Bool := fun _ => false
private def stopped (p : Fin 2) : Option Nat := if p = 1 then some 1 else none

private def lateArrival (p : Fin 2) (k : Nat) : List (Fin 2 × Nat) :=
  if p = 1 ∧ k = 2 then [(0, 7)] else []

private theorem sends (q p : Fin 2) (t : Nat) :
    sentOnWirePrefix wireProtocol inputs stopped lateArrival q p t =
      if q = 0 ∧ p = 1 ∧ 0 < t then [(0, 7)] else [] := by
  induction t with
  | zero => simp [sentOnWirePrefix]
  | succ t ih =>
    rw [sentOnWirePrefix, ih]
    rcases t with _ | t <;> fin_cases q <;> fin_cases p <;>
      simp [sentOnWireAt, filterFor, syncStepSends, wireProtocol, stopped]

private theorem deliveries (q p : Fin 2) (t : Nat) :
    deliveredOnWirePrefix lateArrival q p t =
      if q = 0 ∧ p = 1 ∧ 2 < t then [7] else [] := by
  induction t with
  | zero => simp [deliveredOnWirePrefix]
  | succ t ih =>
    rw [deliveredOnWirePrefix, ih]
    by_cases heq : t = 2
    · subst t
      fin_cases q <;> fin_cases p <;> decide
    · have hlt : (2 < t + 1) = (2 < t) := propext (by omega)
      simp [lateArrival, projWire, heq, hlt]

private def lateExecution : SyncExecution wireProtocol where
  inputs := inputs
  stopAfter := stopped
  arrivals := lateArrival
  oneStop := ⟨some 1, fun p hp => by
    have hp' : p ≠ 1 := fun heq => hp (congrArg some heq)
    simp [stopped, hp']⟩
  causalFIFO q p k := by
    rw [deliveries, sends]
    by_cases h : q = 0 ∧ p = 1 ∧ 2 < k + 1
    · have hsend : q = 0 ∧ p = 1 ∧ 0 < k := ⟨h.1, h.2.1, by omega⟩
      rw [ite_eq_left h, ite_eq_left hsend]
      rfl
    · rw [ite_eq_right h]
      simp
  eventualDelivery q p t := by
    refine ⟨max t 3, ?_⟩
    rw [deliveries, sends]
    simp [show 2 < max t 3 by omega]
    split <;> simp_all

-- The packet is really delivered after the endpoint stops, with its ordinal retained.
example :
    ∃ d, (deliveredOnWirePrefix lateExecution.arrivals 0 1 d).length ≤ 0 ∧
      0 < (deliveredOnWirePrefix lateExecution.arrivals 0 1 (d + 1)).length ∧
      0 < d := by
  obtain ⟨d, hlo, hhi, _, hcausal, _⟩ := lateExecution.occurrence_schedule 0 1 1
    (i := 0) (sendStep := 0) (payload := 7) (by decide)
  exact ⟨d, hlo, hhi, hcausal⟩

example : deliveredOnWirePrefix lateExecution.arrivals 0 1 3 = [7] ∧
    syncStepDecision wireProtocol inputs stopped lateExecution.arrivals 1 2 = none ∧
    syncStepSends wireProtocol inputs stopped lateExecution.arrivals 1 2 = [] := by decide

-- Moving that delivery to its sending tick fails the causal FIFO predicate.
example : ¬ (deliveredOnWirePrefix (fun p k => if p = (1 : Fin 2) ∧ k = 0
    then [(0, 7)] else []) 0 1 1 <+:
    (sentOnWirePrefix wireProtocol inputs stopped lateArrival 0 1 0).map Prod.snd) := by decide

#print axioms simProtocol
#print axioms simStopAfter
#print axioms SyncExecution.occurrence_schedule
#print axioms SyncExecution.fifo_order
#print axioms sync_fifo_one_stop_no_decision
#print axioms no_one_stop_consensus

end SynchronousStepsAsyncConsensusChecks
