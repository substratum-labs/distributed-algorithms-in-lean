import DistributedAlgorithms.IOA.AsyncGHSPendingChangeRootAccept
import DistributedAlgorithms.IOA.AsyncGHSPhysicalReciprocalThreshold

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The accepted probe supporting a pending-direction ChangeRoot
was handled before the positive Connect was staged. Its choice and
both later handlers belong to the same local installation epoch. -/
structure ConnectChangeRootAcceptEpoch (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (a b tag : Nat) where
  connectStage : Nat
  connectBeforeSend : connectStage < a
  stagedConnect : FreshConnectStaging W r e tag connectStage
  routeStage : Nat
  connectStageBeforeRoute : connectStage < routeStage
  routeBeforeSend : routeStage < b
  routeState : Config Node Port
  routed : r.events.get? routeStage = some (.internal (W.source e) (),routeState)
  routeWindow : ∀ k, routeStage < k → k ≤ b →
    (e,Packet.changeRoot) ∈ (r.stateAt k (.inl (W.source e))).outbox
  acceptService : Nat
  acceptBeforeConnect : acceptService < connectStage
  acceptState : Config Node Port
  acceptTail : List (Port × Packet)
  accepted : r.events.get? acceptService = some (.internal (W.source e) (),acceptState)
  acceptHead : (r.stateAt acceptService (.inl (W.source e))).inbox = (e,.accept) :: acceptTail
  exchange : AcceptExchange W.toLinks r acceptService (W.source e) e
  live : ∀ k, exchange.testSend ≤ k → k ≤ acceptService →
    (r.stateAt k (.inl (W.source e))).testing = some e
  installationEpoch : NoInstallation r (W.source e) acceptService routeStage
  sameLevel : (r.stateAt routeStage (.inl (W.source e))).level = tag
  sameCore : (r.stateAt routeStage (.inl (W.source e))).core =
    (r.stateAt connectStage (.inl (W.source e))).core

/-- While a port is still uncompleted and unrejected, the positive
Connect starts on its quiet Basic best hop. Its later Branch status
precludes a new Test. Thus the later ChangeRoot uses an Accept whose
service predates the Connect staging. -/
theorem positive_connect_and_later_changeRoot_share_accept_epoch
    (run : r.IsExecution (network W.toLinks))
    {e a b h tag t u}
    (connect : r.events.get? a = some (.send e (.connect tag),t))
    (change : r.events.get? b = some (.send e .changeRoot,u))
    (positive : 0 < tag) (ordered : a < b) (before : b ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (counts : ∀ k < h, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (unrejected : ∀ k < h, (r.stateAt k (.inl (W.source e))).status e ≠ .rejected) :
    Nonempty (ConnectChangeRootAcceptEpoch W r e a b tag) := by
  obtain ⟨g,ga,action,state,event,absent,window⟩ :=
    sent_connect_has_staging_snapshot run connect
  have gh := ga.trans (ordered.trans_le before)
  have next : r.stateAt (g+1) = state := by simp only [Path.stateAt,event]
  have queued := next ▸ (window (g+1) (Nat.lt_succ_self g) ga).1
  have staged : FreshConnectStaging W r e tag g :=
    ⟨action,state,event,absent,queued,fun edge => fresh (completed_join_graph_mono W gh.le edge)⟩
  have winner : WinningConnectAt W r e g := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event absent queued with wake | won
    · exact (Nat.ne_of_gt positive wake.2.2).elim
    · exact won
  have basic : (r.stateAt g (.inl (W.source e))).status e = .basic := by
    cases mark : (r.stateAt g (.inl (W.source e))).status e with
    | basic => rfl
    | branch => exact (winner.2.1 mark).elim
    | rejected => exact (unrejected g gh mark).elim
  have quiet := best_basic_quiet_from_prefix_count run g
    (fun k kg => counts k (kg.trans gh)) (W.source e) e winner.1 basic
  have afterBranch : HasBranch (r.stateAt (g+1)) (W.source e) e :=
    network_connect_sound.stateAt run (g+1) (W.source e) e tag (next.symm ▸ queued)
  obtain ⟨k,kb,v,_,_,_,generated,_,best,branch,_,routeWindow⟩ :=
    sent_changeRoot_has_staging_window run change
  have gk : g < k := by
    apply Nat.lt_of_not_ge
    intro kg
    have impossible := branch_persists run.2 kg branch
    exact winner.2.1 impossible
  obtain ⟨j,jk,s,tail,accepted,head,noInstall,_,_⟩ :=
    best_hop_on_open_link_has_uninterrupted_accept run (kb.le.trans before) best fresh linked
  have jh := jk.trans (kb.trans_le before)
  obtain ⟨exchange,_,live,_⟩ := buffered_unrejected_accept_has_live_exchange run
    (head ▸ List.mem_cons_self ..) (fun m mj => unrejected m (mj.trans_lt jh))
    (fun m mj => counts m (mj.trans_lt jh))
  have testBefore : exchange.testSend ≤ g := by
    apply Nat.le_of_not_gt
    intro tooLate
    have marked := branch_persists run.2 (show g+1 ≤ _ from tooLate) afterBranch
    have testBasic := sent_test_uses_basic run exchange.testSendEvent
    change (r.stateAt exchange.testSend (.inl (W.source e))).status e = .branch at marked
    rw [testBasic] at marked
    cases marked
  have jg : j < g := by
    apply Nat.lt_of_not_ge
    intro gj
    have busy := live g testBefore gj
    rw [quiet] at busy
    cases busy
  have ⟨sameCore,sameLevel,_⟩ := metadata_preserved_without_installation run gk.le
    (fun m gm mk => noInstall m (jg.le.trans gm) mk)
  have current := staged.positive_advertises_current_level run positive
  exact ⟨⟨g,ga,staged,k,gk,kb,v,generated,routeWindow,j,jg,s,tail,accepted,head,exchange,live,
    noInstall,sameLevel.trans current.symm,sameCore⟩⟩

/-- Instantiating the epoch on the actual reciprocal route needs
no extra nonrejection assumption. First completion excludes any
earlier rejection of that undirected edge. -/
theorem ReciprocalPhysicalRoute.positive_reverse_connect_shares_accept_epoch
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {q a h} (route : ReciprocalPhysicalRoute W r q a)
    (positive : 0 < route.reverseTag) (before : a ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (done : JoinCompletedAt W.toLinks r q h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (counts : ∀ k < h, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    Nonempty (ConnectChangeRootAcceptEpoch W r (W.reverse q) route.reverseSend route.hopSend route.reverseTag) := by
  have otherFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have noRejection (k : Nat) (kh : k < h) :
      (r.stateAt k (.inl (W.source (W.reverse q)))).status (W.reverse q) ≠ .rejected := by
    rw [W.source_reverse]
    exact (first_completed_edge_cannot_have_prior_rejection W run distinct kh.le done fresh forest linked).2
  exact positive_connect_and_later_changeRoot_share_accept_epoch run route.reverseSent route.hop.sent
    positive (route.sendBeforeHopStage.trans route.hop.stageBeforeSend) (route.hopBeforeStaging.le.trans before)
    otherFresh linked counts noRejection


end DistributedAlgorithms.GHS.Protocol

