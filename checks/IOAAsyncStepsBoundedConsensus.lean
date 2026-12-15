import DistributedAlgorithms.IOA.AsyncStepsBoundedConsensus

open DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus
open DistributedAlgorithms.IOA.BoundedDelayFIFOConsensus

namespace AsyncStepsBoundedConsensusChecks

private def wireProtocol : SyncProtocol 2 Nat Unit where
  init _ _ := ()
  transition p k _ _ :=
    ⟨(), if p = 0 ∧ k = 0 then [(1, 7)] else [], none⟩

private def inputs : Fin 2 → Bool := fun _ => false
private def stopped (p : Fin 2) : Option Nat := if p = 1 then some 1 else none

private def lateArrival (p : Fin 2) (k : Nat) : List (Fin 2 × Nat) :=
  if p = 1 ∧ k = 100 then [(0, 7)] else []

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
      if q = 0 ∧ p = 1 ∧ 100 < t then [7] else [] := by
  induction t with
  | zero => simp [deliveredOnWirePrefix]
  | succ t ih =>
    rw [deliveredOnWirePrefix, ih]
    by_cases heq : t = 100
    · subst t
      fin_cases q <;> fin_cases p <;> decide
    · have hlt : (100 < t + 1) = (100 < t) := propext (by omega)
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
    by_cases h : q = 0 ∧ p = 1 ∧ 100 < k + 1
    · have hsend : q = 0 ∧ p = 1 ∧ 0 < k := ⟨h.1, h.2.1, by omega⟩
      rw [ite_eq_left h, ite_eq_left hsend]
      rfl
    · rw [ite_eq_right h]
      simp
  eventualDelivery q p t := by
    refine ⟨max t 101, ?_⟩
    rw [deliveries, sends]
    simp [show 100 < max t 101 by omega]
    split <;> simp_all

private noncomputable def timed : BoundedFIFOExecution wireProtocol 1 :=
  retimeExecution lateExecution (by norm_num) 0

-- The hundred-index lag violates the deadline under a unit clock.
example : ¬ ((100 : ℝ) - 0 ≤ 1) := by norm_num

-- Retiming preserves the long index lag while meeting the deadline.
example : 0 < retime lateExecution 1 0 100 ∧ retime lateExecution 1 0 100 ≤ 1 := by
  have hsend : (sentOnWirePrefix wireProtocol inputs stopped lateArrival 0 1 1)[0]? =
      some (0, 7) := by decide
  obtain ⟨k, _, _, huniq, _, _⟩ := lateExecution.occurrence_schedule 0 1 1 hsend
  have hlo : (deliveredOnWirePrefix lateExecution.arrivals 0 1 100).length ≤ 0 := by
    change (deliveredOnWirePrefix lateArrival 0 1 100).length ≤ 0
    rw [deliveries]
    decide
  have hhi : 0 < (deliveredOnWirePrefix lateExecution.arrivals 0 1 101).length := by
    change 0 < (deliveredOnWirePrefix lateArrival 0 1 101).length
    rw [deliveries]
    decide
  have hk : 100 = k := huniq 100 hlo hhi
  have hle := (retime_send_deadline lateExecution (by norm_num : (0 : ℝ) < 1) 0 hsend)
  obtain ⟨j, hjlo, hjhi, _, hjstrict, hjbound⟩ := hle
  have hj : j = 100 := (huniq j hjlo hjhi).trans hk.symm
  subst j
  rw [retime_zero] at hjstrict hjbound
  exact ⟨hjstrict, by simpa using hjbound⟩

-- The actual payload reaches the stopped recipient, with no computation attributed to it.
example : ∃ del, timed.wireDelivery 0 1 0 = some del ∧ del.payload = 7 ∧
    0 < del.recvTime ∧ del.recvTime ≤ 1 ∧ del.consumedAt = none := by
  have hsend : (sentOnWirePrefix wireProtocol timed.inputs timed.stopAfter timed.arrivals 0 1 1)[0]? =
      some (0, 7) := by decide
  obtain ⟨del, hentry, hpay, hbefore, hbound, hcons⟩ :=
    trailing_delivery_after_stop timed (show timed.stopAfter 1 = some 1 by decide)
      hsend (by decide)
  change retime lateExecution 1 0 0 < del.recvTime at hbefore
  change del.recvTime - retime lateExecution 1 0 0 ≤ 1 at hbound
  rw [retime_zero] at hbefore hbound
  exact ⟨del, hentry, hpay, hbefore, by simpa using hbound, hcons⟩

example : syncStepDecision wireProtocol timed.inputs timed.stopAfter timed.arrivals 1 100 = none :=
  stopped_no_decision timed (L := 1) (by decide) (by decide)

-- The receive table cannot invent a duplicate after the only physical occurrence.
example : timed.wireDelivery 0 1 1 = none := by
  cases h : timed.wireDelivery 0 1 1 with
  | none => rfl
  | some del =>
    obtain ⟨t, k, hsent⟩ := timed.wire_provenance 0 1 1 del h
    change (sentOnWirePrefix wireProtocol inputs stopped lateArrival 0 1 t)[1]? =
      some (k, del.payload) at hsent
    rw [sends] at hsent
    split at hsent <;> simp at hsent

-- The witness does not use a finite accumulation point to satisfy the deadline.
example (T : ℝ) : ∃ k, T < timed.stepTime 0 k :=
  timed.stepTime_unbounded 0 (by decide) T

#print axioms BoundedFIFOExecution
#print axioms retime_strictMono
#print axioms retime_unbounded
#print axioms retime_send_deadline
#print axioms retimeExecution
#print axioms trailing_delivery_after_stop
#print axioms no_one_stop_bounded_fifo_consensus
#print axioms theorem_25_24

end AsyncStepsBoundedConsensusChecks
