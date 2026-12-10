import DistributedAlgorithms.IOA.AsyncGHSIncidentProbeJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The incident lighter Connect starts with an empty probe slot on
its uncompleted Basic exit. Any ensuing Test has a new searching
installation, strictly after the physical Connect send. Because the
completed rank is still the Connect tag, the new search and Test
have that same tag unless there was a real installed-level drop. -/
theorem IncidentConnectBeforeProbe.search_restarts_at_same_rank_or_after_drop
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e p q n h l f t}
    (prior : IncidentConnectBeforeProbe W r e p n h l f)
    (test : r.events.get? n = some (.send p (.test l f),t))
    (origin : TestSearchOrigin W.toLinks r (W.source p) n)
    (before : n < h)
    (owner : W.source e = W.source p) (orientation : e = q ∨ e = W.reverse q)
    (done : JoinCompletedAt W.toLinks r q h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ a < h, BoundaryCertificate W r a) :
    prior.connectSend < origin.installation ∧
      ((origin.level = prior.tag ∧ l = prior.tag) ∨
        ∃ a, prior.connectSend ≤ a ∧ a < n ∧
          (r.stateAt (a+1) (.inl (W.source p))).level < (r.stateAt a (.inl (W.source p))).level) := by
  have stageBeforeTest := prior.stageBeforeSend.trans (prior.sendBeforeProbe.trans prior.probeBeforeSend)
  have beforeTest := prior.sendBeforeProbe.trans prior.probeBeforeSend
  have stageBeforeJoin := stageBeforeTest.trans before
  have reject := first_completed_edge_cannot_have_prior_rejection W run distinct stageBeforeJoin.le
    done fresh forest linked
  have notRejected : (r.stateAt prior.connectStage (.inl (W.source e))).status e ≠ .rejected := by
    rcases orientation with rfl | rfl
    · exact reject.1
    · rw [W.source_reverse]
      exact reject.2
  have basic : (r.stateAt prior.connectStage (.inl (W.source e))).status e = .basic := by
    have unmarked := prior.winner.2.1
    change (r.stateAt prior.connectStage (.inl (W.source e))).status e ≠ .branch at unmarked
    cases mark : (r.stateAt prior.connectStage (.inl (W.source e))).status e with
    | basic => rfl
    | branch => exact (unmarked mark).elim
    | rejected => exact (notRejected mark).elim
  have quiet := best_basic_quiet_from_prefix_count run prior.connectStage
    (fun a earlierStage => (earlier a (earlierStage.trans stageBeforeJoin)).counts) (W.source e)
      e prior.winner.1 basic
  rw [owner] at quiet
  have counts (a : Nat) (an : a < n) : ProbeMessageInvariant W.toLinks (r.stateAt a) :=
    (earlier a (an.trans before)).counts
  have stageLeSearch : prior.connectStage ≤ origin.installation := by
    apply Nat.le_of_not_gt
    intro earlierSearch
    exact origin.slot_nonempty_through_test_send run test counts earlierSearch stageBeforeTest.le quiet
  obtain ⟨action,state,generated,notQueued,queued,_⟩ := prior.staging
  have stageLtSearch : prior.connectStage < origin.installation := by
    apply lt_of_le_of_ne stageLeSearch
    intro same
    rcases actual_connect_generation run generated notQueued queued with ⟨invoked,_⟩ |
      ⟨port,packet,tail,_,head,cause⟩
    · rw [same,invoked] at generated
      have clash := congrArg Prod.fst (Option.some.inj (generated.symm.trans origin.installed))
      cases clash
    · rw [same,owner,origin.head] at head
      have clash := congrArg Prod.snd (List.cons.inj head).1
      cases cause <;> cases clash
  have sendLtSearch : prior.connectSend < origin.installation := by
    by_contra! searchBySend
    have post : r.stateAt (prior.connectStage+1) = state := by simp only [Path.stateAt,generated]
    have startQueued : (e,Packet.connect prior.tag) ∈
        (r.stateAt (prior.connectStage+1) (.inl (W.source e))).outbox := post ▸ queued
    have part : Participates (process W.toLinks (W.source p))
        (r.stateAt origin.installation (.inl (W.source p))) (.internal (W.source p) ())
        (origin.installedState (.inl (W.source p))) :=
      (run.2 _ _ _ origin.installed).2 (.inl (W.source p))
    have move : localStep W.toLinks (W.source p)
        (r.stateAt origin.installation (.inl (W.source p))) (.internal (W.source p) ())
        (origin.installedState (.inl (W.source p))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    have drained : (e,Packet.connect prior.tag) ∉
        (r.stateAt origin.installation (.inl (W.source e))).outbox := by
      rw [owner,move.2.2.2.2.1]
      exact List.not_mem_nil
    obtain ⟨a,_,aBefore,u,sent⟩ :=
      outgoing_disappearance_has_send run (show prior.connectStage+1 ≤ _ from stageLtSearch)
        startQueued drained
    exact (Nat.not_lt_of_ge searchBySend) ((connect_send_index_unique run prior.sent sent).symm ▸ aBefore)
  refine ⟨sendLtSearch,?_⟩
  by_cases drop : ∃ a, prior.connectSend ≤ a ∧ a < n ∧
      (r.stateAt (a+1) (.inl (W.source p))).level < (r.stateAt a (.inl (W.source p))).level
  · exact Or.inr drop
  · have levelAtSend := sent_connect_advertises_level run prior.sent
    rw [owner] at levelAtSend
    have levelAtSearch : (r.stateAt (origin.installation+1) (.inl (W.source p))).level = origin.level := by
      have post : r.stateAt (origin.installation+1) = origin.installedState := by
        simp only [Path.stateAt,origin.installed]
      rw [post, service_head_effect run.2 origin.installed origin.head,dispatch_initiate_sets_level]
    have lower {k : Nat} (sk : prior.connectSend ≤ k) (kn : k ≤ n) :
        prior.tag ≤ (r.stateAt k (.inl (W.source p))).level := by
      induction sk with
      | refl => exact levelAtSend.le
      | @step a sa ih =>
        exact (ih (Nat.le_of_succ_le kn)).trans (Nat.le_of_not_gt
          (fun smaller => drop ⟨a,sa,Nat.lt_of_succ_le kn,smaller⟩))
    have levelBound {k : Nat} (kh : k < h) :
        (r.stateAt k (.inl (W.source p))).level ≤ prior.tag := by
      rw [← owner, prior.tagAtJoin]
      exact ((earlier k kh).upper _).trans (completedLevels_mono W kh.le _)
    have atSearch := levelBound ((show origin.installation+1 ≤ n from origin.installationBeforeTest).trans_lt before)
    have atTest := levelBound before
    have testLevel := (sent_test_has_current_metadata run test).1
    exact Or.inl ⟨le_antisymm (levelAtSearch ▸ atSearch)
      (levelAtSearch ▸ lower (Nat.le_succ_of_le sendLtSearch.le) origin.installationBeforeTest),
      le_antisymm (testLevel ▸ atTest) (testLevel ▸ lower beforeTest.le le_rfl)⟩


end DistributedAlgorithms.GHS.Protocol

