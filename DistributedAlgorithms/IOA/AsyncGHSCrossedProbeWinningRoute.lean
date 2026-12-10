import DistributedAlgorithms.IOA.AsyncGHSCrossedProbeLighterJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An actual Test can only be sent from an installed positive level.
The named core comes from an earlier Connect service. -/
private theorem physical_test_level_positive (run : r.IsExecution (network W.toLinks))
    {a e l f t} (sent : r.events.get? a = some (.send e (.test l f),t)) : 0 < l := by
  cases f with
  | some core => exact (sent_test_has_core_seed run sent).positive_level_and_edge.1
  | none =>
    have empty := coreless_slot_empty run a (W.source e) (sent_test_has_current_metadata run sent).2
    have live := sent_test_matches_slot run sent
    rw [empty] at live
    cases live

/-- The generating Connect stage and the earlier winning Report,
with the root-side reachability or the exact incoming cut witness. -/
structure CertifiedWinningConnectRoute (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (q : Port) (tag sendAt : Nat) where
  stage : Nat
  stageBeforeSend : stage < sendAt
  staged : FreshConnectStaging W r q tag stage
  root : Node
  comparison : Nat
  comparisonBeforeStage : comparison ≤ stage
  report : WinningParentReportAt r root comparison
  bound :
    candidateWeight (r.stateAt stage (.inl (W.source q))).bestWeight ≤
      candidateWeight (r.stateAt comparison (.inl root)).bestWeight ∨
    ChangeRootWeightObstruction W.toLinks r stage stage
  route :
    (CompletedJoinGraph W r stage).Reachable (W.source q) root ∨
    ∃ incoming, PendingJoin W.toLinks (r.stateAt stage) incoming ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r stage)
        (W.source incoming) (W.target incoming) ∧
      (CompletedJoinGraph W r stage).Reachable (W.source q) (W.target incoming) ∧
      ¬ (CompletedJoinGraph W r stage).Reachable (W.source q) (W.source incoming)

/-- A positively ranked certified first Connect comes from a
winning Report. Its route either starts in the staging component
or crosses an earlier incoming pending minimum; an outgoing pending
crossing would compete with the certified minimum selected at staging. -/
theorem CertifiedOverlapConnect.positive_tag_has_winning_route
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q h} (join : CertifiedOverlapConnect W r q h)
    (positive : 0 < join.tag)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    Nonempty (CertifiedWinningConnectRoute W r q join.tag join.sendAt) := by
  obtain ⟨a,asend,action,state,event,old,queuedThrough⟩ :=
    sent_connect_has_staging_snapshot run join.sent
  have ah := asend.trans (join.beforeDelivery.trans join.beforeService)
  have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have queued := next ▸ (queuedThrough (a+1) (Nat.lt_succ_self a) asend).1
  have stage : FreshConnectStaging W r q join.tag a :=
    ⟨action,state,event,old,queued,fun edge => fresh (completed_join_graph_mono W ah.le edge)⟩
  have selected := ((earlier a ah).staging q join.tag stage).1
  have winner : WinningConnectAt W r q a := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event old queued with wake | found
    · exact (Nat.ne_of_gt positive wake.2.2).elim
    · exact found
  have supported (k : Nat) (kh : k < h) (e : Port) (tag : Nat) (act : Action Node Port)
      (s : Config Node Port) (actual : r.events.get? k = some (act,s))
      (absent : (e,Packet.connect tag) ∉ (r.stateAt k (.inl (W.source e))).outbox)
      (generated : (e,Packet.connect tag) ∈ (s (.inl (W.source e))).outbox)
      (missing : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :=
    (earlier k kh).staging e tag ⟨act,s,actual,absent,generated,missing⟩
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kh => (earlier k kh).upper) forest linked supported
  have pendingCert (e : Port) (pending : PendingJoin W.toLinks (r.stateAt a) e)
      (notDone : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)) :=
    (pending.certified_from_earlier_staging run distinct notDone
      (fun k ka => supported k (ka.trans ah) e) (fun k ka => previous k (ka.trans ah))).1
  obtain ⟨root,k,ka,comparison,bound,stays | ⟨e,pending,minimum,outgoing | incoming⟩⟩ :=
    winner.route_stays_or_has_certified_pending_exit run distinct onePort selected.2.1 pendingCert
  · exact ⟨⟨a,asend,stage,root,k,ka,comparison,bound,Or.inl stays⟩⟩
  · have eq := minimum_exit_ports_agree distinct onePort selected minimum outgoing.1
    exact ((Nat.ne_of_lt outgoing.2.2) (congrArg W.weight eq.symm)).elim
  · exact ⟨⟨a,asend,stage,root,k,ka,comparison,bound,Or.inr ⟨e,pending,minimum,incoming⟩⟩⟩

/-- If both crossed Tests are already sent before their endpoints'
first lighter connection, both sides of the actual connecting cut
have positive rank. This applies even when neither probed endpoint
is incident to the connecting edge. -/
theorem first_connection_after_crossed_tests_has_positive_cut
    (run : r.IsExecution (network W.toLinks))
    {p q a b h l k f g t u}
    (first : r.events.get? a = some (.send p (.test l f),t))
    (second : r.events.get? b = some (.send (W.reverse p) (.test k g),u))
    (beforeFirst : a < h) (beforeSecond : b < h)
    (separate : ¬ (CompletedJoinGraph W r h).Reachable (W.source p) (W.target p))
    (together : (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p))
    (done : JoinCompletedAt W.toLinks r q h)
    (earlier : ∀ j < h, BoundaryCertificate W r j) :
    0 < completedLevels W r h (W.source q) ∧ 0 < completedLevels W r h (W.target q) := by
  have positive {wire atSend level core state}
      (sent : r.events.get? atSend = some (.send wire (.test level core),state))
      (before : atSend < h) : 0 < completedLevels W r h (W.source wire) := by
    have tag := (sent_test_has_current_metadata run sent).1
    have bound := (earlier atSend before).upper (W.source wire)
    rw [tag] at bound
    exact (physical_test_level_positive run sent).trans_le (bound.trans (completedLevels_mono W before.le _))
  have left := positive first beforeFirst
  have right := positive second beforeSecond
  rw [W.source_reverse] at right
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨e,actual,_,step⟩
  · exact (separate (unchanged ▸ together)).elim
  · rw [completed_join_event_unique actual done] at step
    rcases across_single_edge (step ▸ together) separate with side | side
    · exact ⟨(completedLevels_eq_of_reachable W side.1) ▸ left,
        (completedLevels_eq_of_reachable W side.2).symm ▸ right⟩
    · exact ⟨(completedLevels_eq_of_reachable W side.2).symm ▸ right,
        (completedLevels_eq_of_reachable W side.1) ▸ left⟩

/-- In the actual matching-ready failure, either a physical Test
was sent no earlier than the first lighter connection, or that
connection was selected by an actual winning Report. -/
theorem matching_ready_probe_failure_has_winning_connect_route_or_early_join
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ h < n, ∃ q, W.weight q < W.weight p ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target p)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p) ∧
      ∃ join : CertifiedOverlapConnect W r q h,
        ∃ cutoff < n, ∃ forward : LiveProbeBefore W.toLinks r (W.reverse p) cutoff,
          ∃ backward : LiveProbeBefore W.toLinks r p n,
            (h ≤ forward.sendAt ∨ h ≤ backward.sendAt) ∨
            (forward.sendAt < h ∧ backward.sendAt < h ∧
              Nonempty (CertifiedWinningConnectRoute W r q join.tag join.sendAt)) := by
  obtain ⟨h,hn,q,lighter,separate,together,done,fresh,⟨join⟩⟩ :=
    matching_ready_probe_failure_has_lighter_first_connection run distinct onePort event head awake ready
      same counts linked forest earlier failure
  obtain ⟨cutoff,before,forward,backward,_⟩ :=
    matching_ready_probe_failure_has_both_search_windows run distinct event head awake ready same counts linked failure
  refine ⟨h,hn,q,lighter,separate,together,join,cutoff,before,forward,backward,?_⟩
  by_cases first : forward.sendAt < h
  · by_cases second : backward.sendAt < h
    · have older k (kh : k < h) := earlier k (kh.trans hn)
      have cut := first_connection_after_crossed_tests_has_positive_cut run backward.sent forward.sent
        second first (separate h le_rfl) together done older
      have positive := join.serviceRank.symm ▸ cut.1
      exact Or.inr ⟨first,second,join.positive_tag_has_winning_route run distinct onePort positive fresh
        (forest.anti (branch_graph_mono W run.2 hn.le)) (fun k kh => linked k (kh.trans hn)) older⟩
    · exact Or.inl (Or.inr (Nat.le_of_not_gt second))
  · exact Or.inl (Or.inl (Nat.le_of_not_gt first))


end DistributedAlgorithms.GHS.Protocol

