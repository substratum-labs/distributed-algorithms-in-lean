import DistributedAlgorithms.IOA.AsyncDecisionComputability

open DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound
open DistributedAlgorithms.IOA.AsyncDecisionComputability
open DistributedAlgorithms.SharedMemory.SetAgreement (DecisionMapping)
open DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping (DiffersAtOne)

#print axioms fifo_projection
#print axioms fair_fifo_projection
#print axioms compile_solves
#print axioms connected_submapping_of_one_crash_solution
#print axioms BroadcastProtocol.broadcast_queues
#print axioms BroadcastProtocol.broadcast_eventually_delivered
#print axioms connected_submapping_of_broadcast_solution

/-- Copying the distinguished process's input everywhere forces an output jump
in two coordinates when only that process changes its input. -/
private def copyZero : DecisionMapping 2 Bool where
  allowed input output := ∀ i, output i = input 0
  nonempty input := ⟨fun _ => input 0, fun _ => rfl⟩

example {M State : Type} (net : AsyncNetProtocol 2 M Bool State) :
    ¬ Solves copyZero net 1 := by
  intro solution
  obtain ⟨sub, contained, adjacent, _⟩ :=
    connected_submapping_of_one_crash_solution (by decide) solution
  let u : Fin 2 → Bool := fun _ => false
  let u' : Fin 2 → Bool := fun i => i == 0
  have edge : DiffersAtOne u u' := by
    refine ⟨0, by decide, ?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · rfl
  obtain ⟨y, y', hy, hy', same⟩ := adjacent u u' edge
  have distinct (i : Fin 2) : y i ≠ y' i := by
    rw [contained u y hy i, contained u' y' hy' i]
    decide
  rcases same with eq | ⟨i, except⟩
  · exact distinct 0 (congrFun eq 0)
  · fin_cases i
    · exact distinct 1 (except 1 (by decide))
    · exact distinct 0 (except 0 (by decide))

/-- There is no extra self-broadcast exception and equal payloads are retained
as separate FIFO occurrences when two broadcasts use the same payload. -/
private def constantBroadcast : BroadcastProtocol 2 Nat Bool Unit where
  initState _ _ := ()
  onRecv _ _ _ _ := ()
  stepOp _ _ := .broadcast 7 ()

example (src dst : Fin 2) :
    let net := constantBroadcast.toFIFO
    let c := net.initConfig fun _ => false
    ((net.stepConfig (net.stepConfig c (.proc src)) (.proc src)).queues (src, dst)) = [7, 7] := by
  intro net c
  change ((constantBroadcast.toFIFO.stepConfig
    (constantBroadcast.toFIFO.stepConfig c (.proc src)) (.proc src)).queues (src, dst)) = [7, 7]
  have active : c.crashed src = false := rfl
  have stillActive : (constantBroadcast.toFIFO.stepConfig c (.proc src)).crashed src = false := by
    simp [AsyncNetProtocol.stepConfig, BroadcastProtocol.toFIFO, active, constantBroadcast]
  rw [constantBroadcast.broadcast_queues _ _ _ 7 () stillActive rfl,
    constantBroadcast.broadcast_queues _ _ _ 7 () active rfl]
  rfl
