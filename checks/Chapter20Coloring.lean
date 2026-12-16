import DistributedAlgorithms.IOA.AsyncNetworkColoring

open DistributedAlgorithms.IOA.AsyncNetworkColoring
open DistributedAlgorithms.ResourceAllocation (Needs)
open DistributedAlgorithms.ResourceAllocation.Coloring (NeedOrder ProperColoring)

namespace Chapter20Coloring

theorem first_and_second_client_invoke_then_enter :
    (∃ t > 0, competingExec.act t = .enter 0 ∧
      (competingExec.state (t + 1)).phase 0 = .critical) ∧
    (∃ t > 1, competingExec.act t = .enter 1 ∧
      (competingExec.state (t + 1)).phase 1 = .critical) :=
  ⟨eventual_entry_of_invoke competingExec_fair (by decide),
    eventual_entry_of_invoke competingExec_fair (by decide)⟩

private def emptyNeeds : Needs 1 (Fin 0) := fun _ => ∅

private def emptyColors : Fin 0 → Fin 0 := id

private def emptyOrder : NeedOrder emptyNeeds emptyColors where
  list := fun _ => []
  mem_iff _ r := Fin.elim0 r
  strictlyOrdered _ := .nil

theorem empty_request_needs_no_messages :
    validTraceFrom emptyOrder (initState 1 (Fin 0))
      [.invoke 0, .enter 0, .exit 0, .complete 0, .invoke 0, .enter 0] = true := by
  decide

theorem second_invocation_during_first_attempt_rejected :
    validTraceFrom exOrd (initState 2 (Fin 3)) [.invoke 0, .invoke 0] = false := by
  decide

theorem another_client_may_invoke_while_first_is_acquiring :
    validTraceFrom exOrd (initState 2 (Fin 3)) [.invoke 0, .invoke 1] = true := by
  decide

theorem proper_coloring_admits_network_need_order {n k : Nat} {R : Type}
    (needs : Needs n R) (color : R → Fin k) (h : ProperColoring needs color) :
    Nonempty (NeedOrder needs color) :=
  ⟨NeedOrder.ofProperColoring needs color h⟩

end Chapter20Coloring

#print axioms mutual_exclusion
#print axioms no_mailbox_overwrite
#print axioms step_hasPrefix
#print axioms eventual_entry_of_invoke
#print axioms eventual_cleanup_of_exit
#print axioms competingExec_fair
#print axioms competingExec_milestones
#print axioms neg_premature_enter
#print axioms neg_queue_jumping
#print axioms neg_release_by_nonowner_client
#print axioms neg_release_by_nonowner_manager
#print axioms neg_false_same_color_no_order
#print axioms Chapter20Coloring.first_and_second_client_invoke_then_enter
#print axioms Chapter20Coloring.empty_request_needs_no_messages
#print axioms Chapter20Coloring.second_invocation_during_first_attempt_rejected
#print axioms Chapter20Coloring.another_client_may_invoke_while_first_is_acquiring
#print axioms Chapter20Coloring.proper_coloring_admits_network_need_order
