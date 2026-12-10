import DistributedAlgorithms.IOA.AsyncGHSReverseConnectCommonAccept

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If the reciprocal Test tag does not match the installed tag used
by the later Connect and ChangeRoot, the requester installed a
settled Initiate while that exact probe was live. The installation
precedes both generating handlers and came through an already
completed link to a different neighbor. -/
theorem ConnectChangeRootAcceptEpoch.test_tag_difference_has_settled_installation
    (run : r.IsExecution (network W.toLinks)) {e a b h tag}
    (epoch : ConnectChangeRootAcceptEpoch W r e a b tag)
    (before : b ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (counts : ∀ j < h, ProbeMessageInvariant W.toLinks (r.stateAt j))
    (different : tag ≠ epoch.exchange.testLevel ∨
      (r.stateAt epoch.routeStage (.inl (W.source e))).core ≠ epoch.exchange.testCore) :
    ∃ j, epoch.exchange.testSend ≤ j ∧ j < epoch.acceptService ∧
      ∃ p level core t tail,
        W.source p = W.source e ∧ W.target p ≠ W.target e ∧
        r.events.get? j = some (.internal (W.source e) (),t) ∧
        (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate level core .settled) :: tail ∧
        ∃ sentAt delivery, sentAt < delivery ∧ delivery < j ∧ ∃ u v,
          r.events.get? sentAt = some (.send (W.reverse p) (.initiate level core .settled),u) ∧
          r.events.get? delivery = some (.receive (W.reverse p) (.initiate level core .settled),v) ∧
          WireOccurrenceMatch r (W.reverse p) sentAt delivery ∧
          (CompletedJoinGraph W r sentAt).Adj (W.source p) (W.target p) := by
  have acceptBeforeRoute := epoch.acceptBeforeConnect.trans epoch.connectStageBeforeRoute
  have acceptBeforeCut := acceptBeforeRoute.trans (epoch.routeBeforeSend.trans_le before)
  obtain ⟨sameCore,sameLevel,_⟩ :=
    metadata_preserved_without_installation run acceptBeforeRoute.le epoch.installationEpoch
  have atAccept : (r.stateAt epoch.acceptService (.inl (W.source e))).level ≠ epoch.exchange.testLevel ∨
      (r.stateAt epoch.acceptService (.inl (W.source e))).core ≠ epoch.exchange.testCore := by
    rw [← sameCore,← sameLevel,epoch.sameLevel]
    exact different
  obtain ⟨j,testBefore,acceptAfter,t,p,level,core,mode,tail,event,head⟩ :=
    epoch.exchange.tag_change_requires_installation run atAccept
  have jh := acceptAfter.trans acceptBeforeCut
  cases mode with
  | searching =>
    have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    have after : ProbeMessageInvariant W.toLinks t :=
      post ▸ counts (j+1) ((show j+1 ≤ epoch.acceptService from acceptAfter).trans_lt acceptBeforeCut)
    exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run event head (counts j jh)).1 after)
      e rfl (epoch.live j testBefore acceptAfter.le)).elim
  | settled =>
    obtain ⟨d,dj,_,v,_,delivered⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨s,sd,u,sent,ordinal⟩ := receive_has_wire_occurrence run delivered
    have sh := sd.trans (dj.trans jh)
    have edge := linked s sh (W.reverse p) _ _ _ _ sent
    rw [W.source_reverse,W.target_reverse] at edge
    have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have other : W.target p ≠ W.target e := by
      intro same
      apply fresh
      simpa only [owner,same] using completed_join_graph_mono W sh.le edge.symm
    exact ⟨j,testBefore,acceptAfter,p,level,core,t,tail,owner,other,event,head,
      s,d,sd,dj,u,v,sent,delivered,ordinal,edge.symm⟩


end DistributedAlgorithms.GHS.Protocol

