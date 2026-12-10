import DistributedAlgorithms.IOA.AsyncGHSReciprocalAcceptRankRise

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A stored core names a completed edge in its owner's component
at the chosen observation. -/
structure CompletedCoreAttachment (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (h : Nat) (i : Node) (name : Nat) where
  port : Port
  weight : W.weight port = name
  edge : (CompletedJoinGraph W r h).Adj (W.source port) (W.target port)
  reaches : (CompletedJoinGraph W r h).Reachable i (W.source port)

theorem completed_core_attachment_of_stored
    (run : r.IsExecution (network W.toLinks)) {a h i name}
    (before : a ≤ h)
    (linked : InitiatesUseCompletedLinks W r h)
    (stored : (r.stateAt a (.inl i)).core = some name) :
    Nonempty (CompletedCoreAttachment W r h i name) := by
  obtain ⟨p,weight,edge,reachable,_⟩ :=
    stored_core_in_completed_component W run (fun k ka => linked k (ka.trans_le before)) stored
  have grows := completed_join_graph_mono W (r := r) before
  exact ⟨⟨p,weight,grows edge,reachable.mono grows⟩⟩

omit [DecidableEq Node] in
/-- A distinct-weight graph gives one completed edge per core name. -/
theorem CompletedCoreAttachment.connected_of_same_name
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {h i j name}
    (left : CompletedCoreAttachment W r h i name)
    (right : CompletedCoreAttachment W r h j name) :
    (CompletedJoinGraph W r h).Reachable i j := by
  have inGraph (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
  have same : s(W.source left.port,W.target left.port) = s(W.source right.port,W.target right.port) := by
    apply distinct (inGraph _) (inGraph _)
    simpa only [← W.correct_weight] using left.weight.trans right.weight.symm
  rcases Sym2.eq_iff.mp same with ⟨src,_⟩ | ⟨src,_⟩
  · exact left.reaches.trans (src.symm ▸ right.reaches.symm)
  · exact left.reaches.trans (src.symm ▸ (right.edge.symm.reachable.trans right.reaches.symm))

/-- Retain names and completed attachments for the accepted Test,
its responder at the reply, and the later route in the same epoch. -/
structure AcceptedProbeCoreCut (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) {e a b tag}
    (epoch : ConnectChangeRootAcceptEpoch W r e a b tag) (h : Nat) where
  old : Nat
  oldNamed : epoch.exchange.testCore = some old
  oldSide : CompletedCoreAttachment W r h (W.source e) old
  reply : Nat
  replyNamed : (r.stateAt epoch.exchange.replyService (.inl (W.target e))).core = some reply
  replySide : CompletedCoreAttachment W r h (W.target e) reply
  current : Nat
  currentNamed : (r.stateAt epoch.routeStage (.inl (W.source e))).core = some current
  currentSide : CompletedCoreAttachment W r h (W.source e) current
  oldDiffersFromReply : old ≠ reply
  currentDiffersFromReply : current ≠ reply

/-- The exact accepted Test and installed route cores remain on
their issuing side until the first connecting edge completes.
The reply's named core belongs to the opposite side. -/
theorem ConnectChangeRootAcceptEpoch.has_separate_core_cut
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e a b tag h} (epoch : ConnectChangeRootAcceptEpoch W r e a b tag)
    (before : b ≤ h) (positive : 0 < tag)
    (separate : ¬ (CompletedJoinGraph W r h).Reachable (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    Nonempty (AcceptedProbeCoreCut W r epoch h) := by
  have acceptBefore := epoch.acceptBeforeConnect.trans (epoch.connectStageBeforeRoute.trans (epoch.routeBeforeSend.trans_le before))
  have replyBefore := epoch.exchange.timeSend.trans (epoch.exchange.timeDelivery.trans
    (epoch.exchange.timeBuffered.trans acceptBefore))
  have sendBefore := epoch.exchange.timeTest.trans (epoch.exchange.timeReply.trans replyBefore)
  have source := (sent_test_has_current_metadata run epoch.exchange.testSendEvent).2
  have namedTest : ∃ core, epoch.exchange.testCore = some core := by
    cases eq : epoch.exchange.testCore with
    | none =>
      have empty := coreless_slot_empty run epoch.exchange.testSend (W.source e) (source.trans eq)
      have slot := sent_test_matches_slot run epoch.exchange.testSendEvent
      rw [empty] at slot
      cases slot
    | some core => exact ⟨core,rfl⟩
  obtain ⟨old,oldNamed⟩ := namedTest
  have sent := epoch.exchange.testSendEvent
  rw [oldNamed] at sent
  have oldPositive := (sent_test_has_core_seed run sent).positive_level_and_edge.1
  have replyLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.target e)) (w := W.weight)
    (s := {r.stateAt epoch.exchange.replyService (.inl (W.target e)) with inbox := epoch.exchange.replyTail})
    (fun asleep => coreless_level_invariant.stateAt run epoch.exchange.replyService _
      (sleeping_core_invariant.stateAt run epoch.exchange.replyService _ asleep))
  have ready := epoch.exchange.replyReady
  rw [replyLevel] at ready
  have named_of_positive {k i} (level : 0 < (r.stateAt k (.inl i)).level) :
      ∃ core, (r.stateAt k (.inl i)).core = some core := by
    cases coreEq : (r.stateAt k (.inl i)).core with
    | none =>
      have zero := coreless_level_invariant.stateAt run k i coreEq
      exact (Nat.ne_of_gt level zero).elim
    | some core => exact ⟨core,rfl⟩
  obtain ⟨reply,replyNamed⟩ := named_of_positive (oldPositive.trans_le ready)
  obtain ⟨current,currentNamed⟩ := named_of_positive (epoch.sameLevel.symm ▸ positive)
  obtain ⟨oldSide⟩ := completed_core_attachment_of_stored run sendBefore.le linked (source.trans oldNamed)
  obtain ⟨replySide⟩ := completed_core_attachment_of_stored run replyBefore.le linked replyNamed
  obtain ⟨currentSide⟩ := completed_core_attachment_of_stored run (epoch.routeBeforeSend.le.trans before) linked currentNamed
  refine ⟨⟨old,oldNamed,oldSide,reply,replyNamed,replySide,current,currentNamed,currentSide,?_,?_⟩⟩
  · intro same
    exact separate (oldSide.connected_of_same_name distinct (same.symm ▸ replySide))
  · intro same
    exact separate (currentSide.connected_of_same_name distinct (same.symm ▸ replySide))

/-- If the reverse Test already advertised its final cut rank but
the core name changed before the route, one of the two names has
an earlier exception to certified rank birth. -/
theorem AcceptedProbeCoreCut.changed_core_at_cut_rank_has_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a b tag h} {epoch : ConnectChangeRootAcceptEpoch W r e a b tag}
    (cut : AcceptedProbeCoreCut W r epoch h)
    (before : b ≤ h)
    (atRank : tag = completedLevels W r h (W.source e))
    (advertised : epoch.exchange.testLevel = tag) (changed : cut.old ≠ cut.current)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ j < h, BoundaryCertificate W r j) :
    CoreRankOriginException W r h cut.old tag ∨ CoreRankOriginException W r h cut.current tag := by
  have acceptBefore := epoch.acceptBeforeConnect.trans (epoch.connectStageBeforeRoute.trans (epoch.routeBeforeSend.trans_le before))
  have sendBefore := epoch.exchange.timeTest.trans (epoch.exchange.timeReply.trans (epoch.exchange.timeSend.trans
    (epoch.exchange.timeDelivery.trans (epoch.exchange.timeBuffered.trans acceptBefore))))
  have metadata := sent_test_has_current_metadata run epoch.exchange.testSendEvent
  exact different_stored_cores_at_one_completed_rank_require_prior_exception run distinct onePort sendBefore.le
    (epoch.routeBeforeSend.le.trans before) (metadata.2.trans cut.oldNamed) cut.currentNamed
    (metadata.1.trans advertised) epoch.sameLevel changed (Reachable.refl _) atRank.symm forest earlier

/-- An earlier physical Test whose requester is on the reply side
of the still-separated cut advertises neither the old accepted
core nor the installed route core from the opposite side. -/
theorem AcceptedProbeCoreCut.opposite_probe_has_different_name
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e a b tag h} {epoch : ConnectChangeRootAcceptEpoch W r e a b tag}
    (cut : AcceptedProbeCoreCut W r epoch h)
    {p k l f state} (sent : r.events.get? k = some (.send p (.test l f),state))
    (before : k ≤ h)
    (opposite : (CompletedJoinGraph W r h).Reachable (W.target e) (W.source p))
    (separate : ¬ (CompletedJoinGraph W r h).Reachable (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ name, f = some name ∧ Nonempty (CompletedCoreAttachment W r h (W.source p) name) ∧
      name ≠ cut.old ∧ name ≠ cut.current := by
  have metadata := (sent_test_has_current_metadata run sent).2
  have someName : ∃ name, f = some name := by
    cases found : f with
    | none =>
      have empty := coreless_slot_empty run k (W.source p) (metadata.trans found)
      have slot := sent_test_matches_slot run sent
      rw [empty] at slot
      cases slot
    | some name => exact ⟨name,rfl⟩
  obtain ⟨name,named⟩ := someName
  obtain ⟨attached⟩ :=
    completed_core_attachment_of_stored run before linked (metadata.trans named)
  refine ⟨name,named,⟨attached⟩,?_,?_⟩
  · intro eq
    have path := cut.oldSide.connected_of_same_name distinct (eq ▸ attached)
    exact separate (path.trans opposite.symm)
  · intro eq
    have path := cut.currentSide.connected_of_same_name distinct (eq ▸ attached)
    exact separate (path.trans opposite.symm)

/-- The first connecting cut splits the reciprocal common Accept
into a physical rank-rise case or an equal-rank name comparison,
while retaining both attachments of the Test and the reply. -/
theorem CertifiedOverlapConnect.receiving_winner_has_core_cut_and_rank_cases
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q h} (join : CertifiedOverlapConnect W r q h)
    (positiveSource : 0 < completedLevels W r h (W.source q))
    (positiveReceiver : 0 < completedLevels W r h (W.target q))
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (done : JoinCompletedAt W.toLinks r q h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ a < join.sendAt, FreshConnectStaging W r q join.tag a ∧
      ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
        ((CompletedJoinGraph W r h).Reachable (W.target q) root →
          ∃ route : ReciprocalPhysicalRoute W r q a,
            route.reverseTag = completedLevels W r h (W.target q) ∧
            ∃ epoch : ConnectChangeRootAcceptEpoch W r (W.reverse q)
                route.reverseSend route.hopSend route.reverseTag,
              ∃ cut : AcceptedProbeCoreCut W r epoch h,
                (completedLevels W r h (W.source q) < route.reverseTag →
                  Nonempty (LiveAcceptRankRise W r (W.reverse q) h epoch.exchange.testSend
                    epoch.acceptService route.reverseTag)) ∧
                (epoch.exchange.testLevel = route.reverseTag → cut.old ≠ cut.current →
                  CoreRankOriginException W r h cut.old route.reverseTag ∨
                  CoreRankOriginException W r h cut.current route.reverseTag)) := by
  obtain ⟨a,as_,staged,root,k,ka,winner,receiving⟩ :=
    join.receiving_winner_has_common_accept run distinct onePort positiveSource positiveReceiver
      fresh done forest linked earlier
  have ah := as_.trans (join.beforeDelivery.trans join.beforeService)
  refine ⟨a,as_,staged,root,k,ka,winner,?_⟩
  intro side
  obtain ⟨route,rank,epoch,_⟩ := receiving side
  have before := route.hopBeforeStaging.le.trans ah.le
  have positive := rank.symm ▸ positiveReceiver
  have separate := first_completed_join_connects_distinct_components W run done fresh forest
  have reverseSeparate : ¬ (CompletedJoinGraph W r h).Reachable
      (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun path => separate path.symm
  have reverseFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) :=
    fun edge => reverseSeparate edge.reachable
  obtain ⟨cut⟩ := epoch.has_separate_core_cut run distinct before positive reverseSeparate linked
  have atRank : route.reverseTag = completedLevels W r h (W.source (W.reverse q)) := by
    rwa [W.source_reverse]
  refine ⟨route,rank,epoch,cut,?_,?_⟩
  · intro higher
    apply epoch.higher_cut_rank_has_internal_settled_rise run before atRank _ reverseFresh linked earlier
    rwa [W.target_reverse]
  · intro advertised changed
    exact cut.changed_core_at_cut_rank_has_exception run distinct onePort before atRank advertised changed forest earlier

/-- At the first connecting cut, the common reverse Accept's
core names are distinct from those advertised by the actual crossed
Test on the forward sender's side. Its direction is selected by
reachability in the completed graph before the join. -/
theorem AcceptedProbeCoreCut.first_connection_has_opposite_probe_name
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {q a b tag h} {epoch : ConnectChangeRootAcceptEpoch W r (W.reverse q) a b tag}
    (cut : AcceptedProbeCoreCut W r epoch h)
    {p c d l m f g t u}
    (first : r.events.get? c = some (.send p (.test l f),t))
    (second : r.events.get? d = some (.send (W.reverse p) (.test m g),u))
    (beforeFirst : c ≤ h) (beforeSecond : d ≤ h)
    (separate : ¬ (CompletedJoinGraph W r h).Reachable (W.source p) (W.target p))
    (together : (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p))
    (done : JoinCompletedAt W.toLinks r q h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h) :
    ((CompletedJoinGraph W r h).Reachable (W.source q) (W.source p) ∧
      ∃ name, f = some name ∧ name ≠ cut.old ∧ name ≠ cut.current) ∨
    ((CompletedJoinGraph W r h).Reachable (W.source q) (W.target p) ∧
      ∃ name, g = some name ∧ name ≠ cut.old ∧ name ≠ cut.current) := by
  have apart := first_completed_join_connects_distinct_components W run done fresh forest
  have reverseApart : ¬ (CompletedJoinGraph W r h).Reachable
      (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun path => apart path.symm
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨edge,actual,_,step⟩
  · exact (separate (unchanged ▸ together)).elim
  · rw [completed_join_event_unique actual done] at step
    rcases across_single_edge (step ▸ together) separate with side | side
    · have path : (CompletedJoinGraph W r h).Reachable (W.target (W.reverse q)) (W.source p) := by
        rw [W.target_reverse]
        exact side.1.symm
      obtain ⟨name,named,_,old,current⟩ :=
        cut.opposite_probe_has_different_name run distinct first beforeFirst path reverseApart linked
      exact Or.inl ⟨side.1.symm,name,named,old,current⟩
    · have path : (CompletedJoinGraph W r h).Reachable (W.target (W.reverse q)) (W.source (W.reverse p)) := by
        rw [W.target_reverse,W.source_reverse]
        exact side.2
      obtain ⟨name,named,_,old,current⟩ :=
        cut.opposite_probe_has_different_name run distinct second beforeSecond path reverseApart linked
      exact Or.inr ⟨side.2,name,named,old,current⟩


end DistributedAlgorithms.GHS.Protocol

