import DistributedAlgorithms.IOA.AsyncGHSPhysicalReciprocalRoute

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A saved best hop on an uncompleted link comes from consuming
an actual Accept on that port. A child Report on the port would
require a preceding Initiate across the same uncompleted link. -/
theorem best_hop_on_open_link_has_uninterrupted_accept
    (run : r.IsExecution (network W.toLinks)) {n h e}
    (before : n ≤ h)
    (best : (r.stateAt n (.inl (W.source e))).bestHop = some e)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ a < n, ∃ t tail, r.events.get? a = some (.internal (W.source e) (),t) ∧
      (r.stateAt a (.inl (W.source e))).inbox = (e,.accept) :: tail ∧
      NoInstallation r (W.source e) a n ∧
      (r.stateAt n (.inl (W.source e))).bestWeight = some (W.weight e) ∧
      Nonempty (AcceptExchange W.toLinks r a (W.source e) e) := by
  obtain ⟨a,an,t,tail,event,steady,⟨head,weight⟩ | ⟨value,head,_,_⟩⟩ :=
    best_hop_has_uninterrupted_origin run best
  · exact ⟨a,an,t,tail,event,head,steady,weight,
      buffered_accept_has_exchange run a (head ▸ List.mem_cons_self ..)⟩
  · obtain ⟨d,da,_,u,_,delivered⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨s,sd,v,sent,_⟩ := receive_has_wire_occurrence run delivered
    obtain ⟨installed⟩ := latest_parent_has_precise_initiate run (sent_report_uses_parent run sent)
    have older := installed.sendBeforeInstallation.trans installed.installedBeforeObservation
    have sh := sd.trans (da.trans (an.trans_le before))
    have prior := installed.sent
    rw [W.reverse_reverse] at prior
    have edge := linked installed.sentAt (older.trans sh) _ _ _ _ _ prior
    exact (fresh (completed_join_graph_mono W (older.trans sh).le edge)).elim

/-- An actual routed ChangeRoot on an uncompleted edge takes its
candidate directly from an accepted Test of that edge, in the
same local installation epoch as its generating handler. -/
theorem changeRoot_on_open_link_uses_direct_accept
    (run : r.IsExecution (network W.toLinks)) {e b h t}
    (sent : r.events.get? b = some (.send e .changeRoot,t))
    (before : b ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ stage < b, ∃ state,
      r.events.get? stage = some (.internal (W.source e) (),state) ∧
      (∀ k, stage < k → k ≤ b → (e,Packet.changeRoot) ∈ (r.stateAt k (.inl (W.source e))).outbox) ∧
      (r.stateAt stage (.inl (W.source e))).bestWeight = some (W.weight e) ∧
      ∃ a < stage, ∃ u tail, r.events.get? a = some (.internal (W.source e) (),u) ∧
        (r.stateAt a (.inl (W.source e))).inbox = (e,.accept) :: tail ∧
        NoInstallation r (W.source e) a stage ∧
        Nonempty (AcceptExchange W.toLinks r a (W.source e) e) := by
  obtain ⟨stage,stageBefore,state,_,_,_,event,_,best,_,_,window⟩ :=
    sent_changeRoot_has_staging_window run sent
  obtain ⟨a,as_,u,tail,accept,head,steady,weight,exchange⟩ :=
    best_hop_on_open_link_has_uninterrupted_accept run (stageBefore.le.trans before) best fresh linked
  exact ⟨stage,stageBefore,state,event,window,weight,a,as_,u,tail,accept,head,steady,exchange⟩

/-- The actual reverse ChangeRoot in a reciprocal route therefore
retains an exact accepted probe of the still-uncompleted link. -/
theorem ReciprocalPhysicalRoute.reverse_hop_uses_direct_accept
    (run : r.IsExecution (network W.toLinks)) {q a h}
    (route : ReciprocalPhysicalRoute W r q a) (before : a ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ stage < route.hopSend, ∃ state,
      r.events.get? stage = some (.internal (W.target q) (),state) ∧
      (r.stateAt stage (.inl (W.target q))).bestWeight = some (W.weight q) ∧
      ∃ b < stage, NoInstallation r (W.target q) b stage ∧
        Nonempty (AcceptExchange W.toLinks r b (W.target q) (W.reverse q)) := by
  have otherFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  obtain ⟨stage,sh,t,event,_,weight,b,bs,_,_,_,_,steady,probe⟩ :=
    changeRoot_on_open_link_uses_direct_accept run route.hop.sent (route.hopBeforeStaging.le.trans before)
      otherFresh linked
  rw [W.source_reverse] at event weight steady probe
  rw [W.toLinks.weight_reverse] at weight
  exact ⟨stage,sh,t,event,weight,b,bs,steady,probe⟩


end DistributedAlgorithms.GHS.Protocol

