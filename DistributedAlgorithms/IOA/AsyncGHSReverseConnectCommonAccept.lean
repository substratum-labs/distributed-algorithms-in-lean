import DistributedAlgorithms.IOA.AsyncGHSReverseConnectAcceptEpoch

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A serviced Accept empties the slot. Before any new searching
installation, the same process cannot service another Accept
while the accounting invariant holds. -/
theorem accept_service_excludes_later_accept_in_epoch
    (run : r.IsExecution (network W.toLinks))
    {i a b p q t tail rest} (ordered : a < b)
    (handled : r.events.get? a = some (.internal i (),t))
    (head : (r.stateAt a (.inl i)).inbox = (p,.accept) :: tail)
    (laterHead : (r.stateAt b (.inl i)).inbox = (q,.accept) :: rest)
    (epoch : NoInstallation r i (a+1) b)
    (counts : ∀ k, a < k → k ≤ b → ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    False := by
  have post : r.stateAt (a+1) = t := by simp only [Path.stateAt,handled]
  have empty : (r.stateAt (a+1) (.inl i)).testing = none := by
    rw [post]
    exact (serviced_accept_minimum run.2 handled head).1
  have quiet := probe_slot_stays_empty_until_searching_installation run ordered empty
    (fun k after before => counts k after before.le)
    (fun k after before u e level core rest event input => epoch k after before u e level core .searching rest event input)
  have slot := (buffered_test_reply_matches W.toLinks run b
    (laterHead ▸ List.mem_cons_self ..) rfl (counts b ordered le_rfl)).2
  rw [quiet] at slot
  cases slot

/-- The positive Connect and later ChangeRoot use the very same
accepted Test. The saved hop of the Connect has its own exact
same-epoch origin, and two different Accept services would require
a new searching installation in between. -/
theorem ConnectChangeRootAcceptEpoch.same_accept_supports_both_handlers
    (run : r.IsExecution (network W.toLinks)) {e a b h tag t}
    (epoch : ConnectChangeRootAcceptEpoch W r e a b tag)
    (change : r.events.get? b = some (.send e .changeRoot,t))
    (positive : 0 < tag) (before : b ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (counts : ∀ k < h, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    (r.stateAt epoch.connectStage (.inl (W.source e))).bestWeight = some (W.weight e) ∧
      (r.stateAt epoch.routeStage (.inl (W.source e))).bestWeight = some (W.weight e) ∧
      NoInstallation r (W.source e) epoch.acceptService epoch.connectStage := by
  have endBefore := epoch.routeBeforeSend.trans_le before
  obtain ⟨act,state,event,absent,queued,_⟩ := epoch.stagedConnect
  have best : (r.stateAt epoch.connectStage (.inl (W.source e))).bestHop = some e := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event absent queued with wake | winner
    · exact (Nat.ne_of_gt positive wake.2.2).elim
    · exact winner.1
  have connectBefore : epoch.connectStage ≤ h := (epoch.connectStageBeforeRoute.trans endBefore).le
  obtain ⟨j,jg,w,tail,accept,head,kept,weight,_⟩ :=
    best_hop_on_open_link_has_uninterrupted_accept run connectBefore best fresh linked
  have witness : j = epoch.acceptService := by
    rcases lt_trichotomy j epoch.acceptService with earlier | same | later
    · have noInstall : NoInstallation r (W.source e) (j+1) epoch.acceptService :=
        fun k after prior => kept k (Nat.le_of_lt after) (prior.trans epoch.acceptBeforeConnect)
      exact (accept_service_excludes_later_accept_in_epoch run earlier accept head epoch.acceptHead noInstall
        (fun k _ kn => counts k (kn.trans_lt
          (epoch.acceptBeforeConnect.trans (epoch.connectStageBeforeRoute.trans endBefore))))).elim
    · exact same
    · have noInstall : NoInstallation r (W.source e) (epoch.acceptService+1) j :=
        fun k after prior => epoch.installationEpoch k (Nat.le_of_lt after)
          (prior.trans (jg.trans epoch.connectStageBeforeRoute))
      exact (accept_service_excludes_later_accept_in_epoch run later epoch.accepted epoch.acceptHead head noInstall
        (fun k _ kn => counts k (kn.trans_lt (jg.trans (epoch.connectStageBeforeRoute.trans endBefore))))).elim
  obtain ⟨stage,sb,state,_,_,_,generated,_,routeBest,_,_,routeWindow⟩ :=
    sent_changeRoot_has_staging_window run change
  have drained {k state} (event : r.events.get? k = some (.internal (W.source e) (),state)) :
      (r.stateAt k (.inl (W.source e))).outbox = [] := by
    have participates : Participates (process W.toLinks (W.source e))
        (r.stateAt k (.inl (W.source e))) (.internal (W.source e) ()) (state (.inl (W.source e))) :=
      (run.2 k _ state event).2 (.inl (W.source e))
    have move : localStep W.toLinks (W.source e)
        (r.stateAt k (.inl (W.source e))) (.internal (W.source e) ()) (state (.inl (W.source e))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using participates
    exact move.2.2.2.2.1
  have exactStage : stage = epoch.routeStage := by
    rcases lt_trichotomy stage epoch.routeStage with earlier | equal | later
    · exact (List.not_mem_nil (drained epoch.routed ▸ routeWindow _ earlier epoch.routeBeforeSend.le)).elim
    · exact equal
    · exact (List.not_mem_nil (drained generated ▸ epoch.routeWindow _ later sb.le)).elim
  rw [exactStage] at routeBest
  obtain ⟨_,_,_,_,_,_,_,routeWeight,_⟩ :=
    best_hop_on_open_link_has_uninterrupted_accept run endBefore.le routeBest fresh linked
  exact ⟨weight,routeWeight,witness ▸ kept⟩

/-- When both sides of the first connecting cut have positive rank,
the actual winning Report gives a reciprocal same-Accept certificate
whenever its root lies on the receiving side. -/
theorem CertifiedOverlapConnect.receiving_winner_has_common_accept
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
              (r.stateAt epoch.connectStage (.inl (W.source (W.reverse q)))).bestWeight = some (W.weight (W.reverse q)) ∧
              (r.stateAt epoch.routeStage (.inl (W.source (W.reverse q)))).bestWeight = some (W.weight (W.reverse q)) ∧
              NoInstallation r (W.source (W.reverse q)) epoch.acceptService epoch.connectStage) := by
  obtain ⟨a,as_,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run join.sent
  have ah := as_.trans (join.beforeDelivery.trans join.beforeService)
  have post : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have staged : FreshConnectStaging W r q join.tag a :=
    ⟨action,state,event,absent,post ▸ (window (a+1) (Nat.lt_succ_self a) as_).1,
      fun edge => fresh (completed_join_graph_mono W ah.le edge)⟩
  obtain ⟨root,k,ka,winner,receive⟩ := staged.receiving_winner_has_physical_reciprocal_route run
    onePort (join.serviceRank.symm ▸ positiveSource) ah fresh done forest linked
  refine ⟨a,as_,staged,root,k,ka,winner,?_⟩
  intro side
  obtain ⟨route⟩ := receive side
  have rank := (route.reverse_send_certifies_receiving_rank run distinct onePort ah.le fresh forest linked earlier).1
  have positive := rank.symm ▸ positiveReceiver
  have counts (j : Nat) (jh : j < h) := (earlier j jh).counts
  obtain ⟨epoch⟩ :=
    route.positive_reverse_connect_shares_accept_epoch run distinct positive ah.le fresh done forest linked counts
  have reverseFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have accepted := epoch.same_accept_supports_both_handlers run route.hop.sent positive
    (route.hopBeforeStaging.le.trans ah.le) reverseFresh linked counts
  exact ⟨route,rank,epoch,accepted⟩


end DistributedAlgorithms.GHS.Protocol

