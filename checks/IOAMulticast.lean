import DistributedAlgorithms.IOA.MulticastExamples

open DistributedAlgorithms.IOA
open Multicast Multicast.Examples

example : port (false, true) (.send false {false} false : Label) = none := by
  simp [port]

example : port (false, false) (.send false ∅ false : Label) = none := by
  simp [port]

example : port (true, false) (.send false {false} false : Label) = none := by
  simp [port]

example : (Finset.univ.filter (fun edge : Bool × Bool =>
    (linkQueue (reversedOrders.stateAt 1) edge).length ≠
      (linkQueue (reversedOrders.stateAt 0) edge).length)).card = 2 := by
  have step := reversedOrders_execution.2 0 (broadcast false false)
    (config true false [false] [false] [] []) rfl
  exact submission_fanout endpoints step

example : ∃! j, 0 < j ∧
    (∃ t, reversedOrders.events.get? j = some (.receive false true false, t)) ∧
    deliveryRank reversedOrders false true j = submitRank reversedOrders false true 0 :=
  broadcast_delivered endpoints processTasks reversedOrders reversedOrders_fair
    (show reversedOrders.events.get? 0 = some (broadcast false false,
      config true false [false] [false] [] []) from rfl) true

#print axioms compatible
#print axioms submission_queue_step
#print axioms submission_fanout
#print axioms receipt_has_submission
#print axioms multicast_delivered
#print axioms per_pair_fifo
#print axioms broadcast_delivered
#print axioms different_cross_source_orders

