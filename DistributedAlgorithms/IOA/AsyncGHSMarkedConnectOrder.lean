import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrenceOrder
import DistributedAlgorithms.IOA.AsyncGHSConnectStall

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If an older Connect has been delivered on a port that is non-Basic
when a new packet arrives, it must complete before the new packet reaches
an actual service head, even when the Connect deferred before the mark. -/
theorem marked_connect_completes_before_later_delivery_head
    (run : r.IsExecution (network G)) {d h n e q tag msg t u i labels}
    (oldDelivery : r.events.get? d = some (.receive e (.connect tag),t))
    (newDelivery : r.events.get? h = some (.receive q msg,u))
    (oldHere : G.target e = i) (newHere : G.target q = i)
    (ordered : d < h) (later : h < n)
    (marked : (r.stateAt h (.inl i)).status (G.reverse e) ≠ .basic)
    (head : inboxDeliveryLabels G r i n = h :: labels) :
    ∃ j < n, ConnectCompletedAt G r i (G.reverse e) tag j := by
  rcases received_connect_pending_or_completed run oldDelivery ordered with buffered |
    ⟨j,_,jh,v,tail,service,front,done⟩
  · rw [oldHere,← inbox_occurrences_erase G run i h] at buffered
    obtain ⟨⟨k,p,packet⟩,entry,same⟩ := List.mem_map.mp buffered
    change (p,packet) = (G.reverse e,.connect tag) at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨_,v,received,_⟩ := inbox_occurrence_label_is_delivery G entry
    rw [G.reverse_reverse] at received
    have exactDelivery := connect_receive_index_unique run received oldDelivery
    subst k
    have present : d ∈ inboxDeliveryLabels G r i h :=
      List.mem_map.mpr ⟨_,entry,rfl⟩
    obtain ⟨j,hj,jn,v,rest,service,front⟩ :=
      pending_label_serviced_after_delivery G present newDelivery newHere later head
    cases shape : inboxOccurrences G r i j with
    | nil => simp [inboxDeliveryLabels,shape] at front
    | cons item tail =>
      obtain ⟨k,p,packet⟩ := item
      have index : k = d := by
        simpa [inboxDeliveryLabels,shape] using congrArg List.head? front
      subst k
      obtain ⟨_,w,oldReceipt,_⟩ :=
        inbox_occurrence_label_is_delivery G (shape ▸ List.mem_cons_self ..)
      have action := congrArg Prod.fst (Option.some.inj (oldReceipt.symm.trans oldDelivery))
      obtain ⟨port,payload⟩ := PointToPoint.Action.receive.inj action
      have portEq : p = G.reverse e := by
        rw [← port,G.reverse_reverse]
      subst p
      subst packet
      have actualHead := (inbox_occurrences_erase G run i j).symm
      rw [shape,List.map_cons] at actualHead
      have nonbasic := nonbasic_persists run.2 hj.le marked
      have awake : (r.stateAt j (.inl i)).phase ≠ .asleep := fun sleep =>
        nonbasic ((sleeping_quiet_at run j i sleep).2.2 (G.reverse e))
      exact ⟨j,jn,v,_,service,actualHead,Or.inr (by simpa [wake,awake] using nonbasic)⟩
  · exact ⟨j,jh.trans later, by
      simpa only [oldHere] using (show ConnectCompletedAt G r (G.target e) (G.reverse e) tag j from
        ⟨v,tail,service,front,done⟩)⟩


end DistributedAlgorithms.GHS.Protocol

