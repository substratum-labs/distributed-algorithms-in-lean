import DistributedAlgorithms.IOA.AsyncGHSReciprocalAcceptRankRise
import DistributedAlgorithms.IOA.AsyncGHSEarliestDropOverlap

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An exact live probe that reaches the Connect's certified rank
before its Accept service does so on a completed off-cut link. The
strict absorption that supplies the settled wave is inside the
requester's component at the cut. -/
private theorem live_accept_reaches_certified_rank_inside_cut
    (run : r.IsExecution (network W.toLinks)) {e h accept tag}
    (tagRank : tag = completedLevels W r h (W.source e))
    (exchange : AcceptExchange W.toLinks r accept (W.source e) e)
    (acceptBeforeCut : accept < h)
    (low : exchange.testLevel < tag)
    (atAccept : tag ≤ (r.stateAt accept (.inl (W.source e))).level)
    (live : ∀ k, exchange.testSend ≤ k → k ≤ accept →
      (r.stateAt k (.inl (W.source e))).testing = some e)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    Nonempty (LiveAcceptRankRise W r e h exchange.testSend accept tag) := by
  have testBeforeAccept := exchange.timeTest.trans (exchange.timeReply.trans
    (exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered)))
  have startsLower : (r.stateAt exchange.testSend (.inl (W.source e))).level < tag :=
    (sent_test_has_current_metadata run exchange.testSendEvent).1.symm ▸ low
  obtain ⟨j,testBefore,jAccept,lower,t,p,l,core,mode,tail,service,head,level,raised⟩ :=
    level_threshold_crossing_has_initiate run testBeforeAccept.le startsLower atAccept
  have strict : exchange.testSend < j := by
    apply lt_of_le_of_ne testBefore
    intro same
    subst j
    have clash := congrArg Prod.fst (Option.some.inj (exchange.testSendEvent.symm.trans service))
    cases clash
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,service]
  have jh := jAccept.trans acceptBeforeCut
  have postBound : j+1 < h := (show j+1 ≤ _ from jAccept).trans_lt acceptBeforeCut
  have bound := (earlier (j+1) postBound).upper (W.source e)
  rw [post,level] at bound
  have exactLevel : l = tag :=
    le_antisymm (bound.trans ((completedLevels_mono W postBound.le _).trans tagRank.symm.le)) raised
  rw [exactLevel] at head
  cases mode with
  | searching =>
    have after := post ▸ (earlier (j+1) postBound).counts
    exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run service head (earlier j jh).counts).1
      after) e rfl (live j testBefore jAccept.le)).elim
  | settled =>
    obtain ⟨owner,_,_,_,_⟩ := inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
    obtain ⟨receipt,beforeReceipt,_,_,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨sendAt,sd,v,sent,_⟩ := receive_has_wire_occurrence run received
    have sh := sd.trans (beforeReceipt.trans jh)
    have link := (earlier sendAt sh).completedInitiate _ _ _ _ _ sent
    rw [W.source_reverse,W.target_reverse] at link
    have other : W.target p ≠ W.target e := by
      intro same
      apply fresh
      simpa only [owner,same] using completed_join_graph_mono W sh.le link.symm
    have linked : InitiatesUseCompletedLinks W r h := fun a ah => (earlier a ah).completedInitiate
    have chain := sent_settled_initiate_has_chain run sendAt sent rfl
    obtain ⟨root,stage,stageBefore,⟨absorption⟩,path⟩ := chain.connected_root run sh
    rw [W.target_reverse,owner] at path
    have rootSide := (linked.reachable le_rfl path).symm
    have rootCompletion : JoinCompletedAt W.toLinks r (W.reverse root) stage := by
      refine ⟨absorption.incomingLevel,?_⟩
      simpa only [W.toLinks.target_reverse,W.toLinks.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source root) root absorption.incomingLevel stage from
          ⟨absorption.afterStage,absorption.tail,absorption.service,absorption.head,
            Or.inl (absorption.wokenLevel.symm ▸ absorption.lower)⟩)
    have rootEdge : (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) :=
      Or.inr ⟨W.reverse root,W.source_reverse root,W.target_reverse root,stage,
        stageBefore.trans sh,rootCompletion⟩
    exact ⟨⟨j,strict,jAccept,lower,p,owner,other,core,t,tail,service,head,sendAt,receipt,sd,
      beforeReceipt,chain,link.symm,root,stage,stageBefore,absorption,rootSide,
      rootSide.trans rootEdge.reachable⟩⟩

/-- A prior physical Connect crossing an open cut needs an exact older
live Test whenever its certified tag exceeds the far endpoint's
installed level before the first drop. -/
theorem overhigh_physical_connect_has_live_rank_rise
    (run : r.IsExecution (network W.toLinks))
    {e h a tag tx} (sent : r.events.get? a = some (.send e (.connect tag),tx))
    (before : a < h)
    (tagRank : tag = completedLevels W r h (W.source e))
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (noReject : ∀ k ≤ h, (r.stateAt k (.inl (W.source e))).status e ≠ .rejected)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (noDrop : ∀ k < h, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level)
    (overhigh : (r.stateAt h (.inl (W.target e))).level < tag) :
    ∃ stage < a, ∃ action state,
      r.events.get? stage = some (action,state) ∧
      (e, .connect tag) ∈ (state (.inl (W.source e))).outbox ∧
      ∃ accept < stage, ∃ t tail,
        r.events.get? accept = some (.internal (W.source e) (),t) ∧
        (r.stateAt accept (.inl (W.source e))).inbox = (e,.accept) :: tail ∧
        NoInstallation r (W.source e) accept stage ∧
        ∃ exchange : AcceptExchange W.toLinks r accept (W.source e) e,
          exchange.testLevel ≤ (r.stateAt h (.inl (W.target e))).level ∧
          Nonempty (LiveAcceptRankRise W r e h exchange.testSend accept tag) := by
  obtain ⟨stage,sa,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have sh := sa.trans before
  have post : r.stateAt (stage+1) = state := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (stage+1) (Nat.lt_succ_self stage) sa).1
  have positive : 0 < tag := (Nat.zero_le _).trans_lt overhigh
  have ready := actual_connect_generation run event absent queued
  have route : (r.stateAt stage (.inl (W.source e))).bestHop = some e ∧
      (r.stateAt stage (.inl (W.source e))).status e ≠ .branch ∧
      tag = (r.stateAt stage (.inl (W.source e))).level := by
    rcases ready with ⟨_,wake⟩ | ⟨p,msg,tail,_,head,origin⟩
    · exact (positive.ne' wake.2.2).elim
    · cases origin with
      | wakingConnect wake | wakingTest wake => exact (positive.ne' wake.2.2).elim
      | parentReport route | changeRoot route => exact route
  have basic : (r.stateAt stage (.inl (W.source e))).status e = .basic := by
    cases status : (r.stateAt stage (.inl (W.source e))).status e with
    | basic => rfl
    | branch => exact (route.2.1 status).elim
    | rejected => exact (noReject stage sh.le status).elim
  obtain ⟨accept,as',t,tail,serviced,stable,origin⟩ :=
    best_hop_has_uninterrupted_origin run route.1
  rcases origin with ⟨head,_⟩ | ⟨value,head,_,_⟩
  · have mem := head ▸ List.mem_cons_self ..
    have atAcceptBasic : (r.stateAt accept (.inl (W.source e))).status e = .basic := by
      by_contra other
      exact (nonbasic_persists run.2 as'.le other) basic
    obtain ⟨exchange,_,live,_⟩ := buffered_basic_accept_has_live_exchange run mem atAcceptBasic
      (fun k ka => (earlier k (ka.trans_lt (as'.trans sh))).counts)
    have tagAtAccept := route.2.2.trans
      (metadata_preserved_without_installation run as'.le stable).2.1
    have replyBefore := exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered)
    have replyLevel := wake_keeps_level_of_sleep_zero (ports := W.incident (W.target e))
      (w := W.weight) (s := {r.stateAt exchange.replyService (.inl (W.target e)) with inbox := exchange.replyTail})
      (fun sleeping => coreless_level_invariant.stateAt run exchange.replyService (W.target e)
        (sleeping_core_invariant.stateAt run exchange.replyService (W.target e) sleeping))
    have testAtReply : exchange.testLevel ≤ (r.stateAt exchange.replyService (.inl (W.target e))).level :=
      replyLevel ▸ exchange.replyReady
    have ordered {k m} (bound : m ≤ h) (km : k ≤ m) :
        (r.stateAt k (.inl (W.target e))).level ≤ (r.stateAt m (.inl (W.target e))).level := by
      induction km with
      | refl => exact le_rfl
      | @step j prev ih =>
        exact (ih (Nat.le_of_succ_le bound)).trans (noDrop j (Nat.lt_of_succ_le bound) _)
    have testAtCut := testAtReply.trans (ordered le_rfl (replyBefore.trans (as'.trans sh)).le)
    exact ⟨stage,sa,action,state,event,queued,accept,as',t,tail,serviced,head,stable,exchange,
      testAtCut,live_accept_reaches_certified_rank_inside_cut run tagRank exchange (as'.trans sh)
        (testAtCut.trans_lt overhigh) tagAtAccept.le live fresh earlier⟩
  · have nonbasic := inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)
    exact ((nonbasic_persists run.2 as'.le nonbasic) basic).elim

/-- Before the first installed-level drop, a certified Connect whose
tag exceeds the receiving level selects its edge using an actual
earlier Accept. Its live Test survived the exact rise to the sent tag
inside the source component before the cut was connected. -/
theorem CertifiedOverlapConnect.overhigh_before_drop_has_live_rank_rise
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e h} (join : CertifiedOverlapConnect W r e h)
    (completed : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (noDrop : ∀ k < h, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level)
    (overhigh : (r.stateAt h (.inl (W.target e))).level < join.tag) :
    ∃ stage < join.sendAt, ∃ action state,
      r.events.get? stage = some (action,state) ∧
      (e, .connect join.tag) ∈ (state (.inl (W.source e))).outbox ∧
      ∃ accept < stage, ∃ t tail,
        r.events.get? accept = some (.internal (W.source e) (),t) ∧
        (r.stateAt accept (.inl (W.source e))).inbox = (e,.accept) :: tail ∧
        NoInstallation r (W.source e) accept stage ∧
        ∃ exchange : AcceptExchange W.toLinks r accept (W.source e) e,
          exchange.testLevel ≤ (r.stateAt h (.inl (W.target e))).level ∧
          Nonempty (LiveAcceptRankRise W r e h exchange.testSend accept join.tag) := by
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  exact overhigh_physical_connect_has_live_rank_rise run join.sent
    (join.beforeDelivery.trans join.beforeService) join.serviceRank fresh
    (fun k kh => (first_completed_edge_cannot_have_prior_rejection W run distinct kh
      completed fresh forest linked).1) earlier noDrop overhigh

/-- A no-drop live rise changes the core name and has its own
strictly earlier core-overlap join inside the selecting component. -/
theorem LiveAcceptRankRise.has_earlier_overlap_between_distinct_cores
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h accept level}
    (exchange : AcceptExchange W.toLinks r accept (W.source e) e)
    (rise : LiveAcceptRankRise W r e h exchange.testSend accept level)
    (acceptBefore : accept < h) (low : exchange.testLevel < level)
    (linked : InitiatesUseCompletedLinks W r h)
    (noDrop : ∀ k < h, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic) :
    ∃ previous, exchange.testCore = some previous ∧ previous ≠ rise.core ∧
      ∃ p q, W.weight p = previous ∧ W.weight q = rise.core ∧
        ∃ overlap : FirstCoreOverlap W r p q (rise.installation+1),
          overlap.service < h ∧
          (CompletedJoinGraph W r h).Reachable (W.source e) (W.source overlap.port) ∧
          (CompletedJoinGraph W r h).Reachable (W.source e) (W.target overlap.port) := by
  have present := sent_test_has_name run exchange.testSend e exchange.testLevel exchange.testCore
    exchange.afterTestSend exchange.testSendEvent
  obtain ⟨old,oldName⟩ := Option.ne_none_iff_exists.mp present
  have oldStored := (sent_test_has_current_metadata run exchange.testSendEvent).2.trans oldName.symm
  have oldLevel := (sent_test_has_current_metadata run exchange.testSendEvent).1
  have testToPost := rise.afterTest.le.trans (Nat.le_succ rise.installation)
  have postBefore : rise.installation+1 < h :=
    (show rise.installation+1 ≤ accept from rise.beforeAccept).trans_lt acceptBefore
  have post : r.stateAt (rise.installation+1) = rise.state := by
    simp only [Path.stateAt,rise.handled]
  have newStored : (r.stateAt (rise.installation+1) (.inl (W.source e))).core = some rise.core := by
    rw [post,service_head_effect run.2 rise.handled rise.head,dispatch_initiate_stores_core]
  have newLevel : (r.stateAt (rise.installation+1) (.inl (W.source e))).level = level := by
    rw [post,service_head_effect run.2 rise.handled rise.head,dispatch_initiate_sets_level]
  have different : old ≠ rise.core := by
    intro same
    have previous := oldLevel ▸ stored_core_has_seed run oldStored
    obtain ⟨oldSeed,seedBefore,origin⟩ := previous
    have lifted : CoreSeedBefore W.toLinks r (rise.installation+1) exchange.testLevel old :=
      ⟨oldSeed,seedBefore.trans_le testToPost,origin⟩
    have new := newLevel ▸ stored_core_has_seed run newStored
    rw [same] at lifted
    exact low.ne (lifted.level_unique_before_first_drop W run distinct onePort new
      (forest.anti (branch_graph_mono W run.2 postBefore.le))
      (fun k kp => linked k (kp.trans postBefore))
      (fun k kp => noDrop k (kp.trans postBefore)))
  obtain ⟨p,pName,pEdge,pFrom,_⟩ := stored_core_in_completed_component W run
    (fun k prior => linked k (prior.trans_le (testToPost.trans postBefore.le))) oldStored
  obtain ⟨q,qName,qEdge,qFrom,_⟩ := stored_core_in_completed_component W run
    (fun k prior => linked k (prior.trans postBefore)) newStored
  have pReach := pFrom.mono (completed_join_graph_mono W testToPost)
  obtain ⟨overlap⟩ := first_core_overlap_has_connect_completion W run
    (forest.anti (branch_graph_mono W run.2 postBefore.le))
    ⟨completed_join_graph_mono W testToPost pEdge,qEdge,pReach.symm.trans qFrom⟩
  have earlier := overlap.before.trans postBefore
  have oldGraph := completed_join_graph_mono W (r := r) earlier.le
  have edgeGraph : (CompletedJoinGraph W r h).Adj (W.source overlap.port) (W.target overlap.port) :=
    Or.inl ⟨overlap.port,rfl,rfl,overlap.service,earlier,overlap.completed⟩
  have togetherWithPort : (CompletedJoinGraph W r h).Reachable (W.source e) (W.source overlap.port) := by
    rcases overlap.split with missing | missing | ⟨_,_,_,left | right⟩
    · rcases Sym2.eq_iff.mp missing.2 with ⟨atSource,_⟩ | ⟨atTarget,_⟩
      · exact atSource ▸ pReach.mono (completed_join_graph_mono W postBefore.le)
      · exact (atTarget ▸ pReach.mono (completed_join_graph_mono W postBefore.le)).trans edgeGraph.symm.reachable
    · rcases Sym2.eq_iff.mp missing.2 with ⟨atSource,_⟩ | ⟨atTarget,_⟩
      · exact atSource ▸ qFrom.mono (completed_join_graph_mono W postBefore.le)
      · exact (atTarget ▸ qFrom.mono (completed_join_graph_mono W postBefore.le)).trans edgeGraph.symm.reachable
    · exact (pReach.mono (completed_join_graph_mono W postBefore.le)).trans (left.1.mono oldGraph)
    · exact ((pReach.mono (completed_join_graph_mono W postBefore.le)).trans (right.1.mono oldGraph)).trans
        edgeGraph.symm.reachable
  exact ⟨old,oldName.symm,different,p,q,pName,qName,overlap,earlier,togetherWithPort,
    togetherWithPort.trans edgeGraph.reachable⟩

/-- The earliest drop in the certified prefix has a certified prior
core-overlap Connect. If that Connect advertises above the receiving
level, the exact settled increase on its sender predates both the
overlap service and the first level drop. -/
theorem drop_before_boundary_has_certified_overlap_and_rank_rise
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n k i} (earlierDrop : k < n)
    (drop : (r.stateAt (k+1) (.inl i)).level < (r.stateAt k (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ first ≤ k, ∃ node, ∃ opening : LevelDropInstallations W.toLinks r node first,
      (∀ j < first, ∀ p, (r.stateAt j (.inl p)).level ≤ (r.stateAt (j+1) (.inl p)).level) ∧
      ∃ h ≤ first, ∃ name, (r.stateAt h (.inl node)).core = some name ∧
        name ≠ opening.incoming.core ∧
        ∃ high low, W.weight high = name ∧ W.weight low = opening.incoming.core ∧
          ∃ overlap : FirstCoreOverlap W r high low h,
            (opening.incoming.sentAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source low) (W.target low)) ∧
            ∃ join : CertifiedOverlapConnect W r overlap.port overlap.service,
              (join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level ∨
                ∃ stage < join.sendAt, ∃ accept < stage,
                  ∃ exchange : AcceptExchange W.toLinks r accept (W.source overlap.port) overlap.port,
                    exchange.testLevel ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level ∧
                    ∃ rise : LiveAcceptRankRise W r overlap.port overlap.service
                      exchange.testSend accept join.tag,
                      ∃ previous, exchange.testCore = some previous ∧ previous ≠ rise.core ∧
                        ∃ p q, W.weight p = previous ∧ W.weight q = rise.core ∧
                          ∃ inner : FirstCoreOverlap W r p q (rise.installation+1),
                            inner.service < overlap.service ∧
                            (CompletedJoinGraph W r overlap.service).Reachable (W.source overlap.port)
                              (W.source inner.port) ∧
                            (CompletedJoinGraph W r overlap.service).Reachable (W.source overlap.port)
                              (W.target inner.port)) := by
  obtain ⟨first,fk,node,opening,noDrop,h,hfirst,name,named,different,
    high,low,highName,lowName,overlap,ofirst,lowAtOverlap⟩ :=
    drop_before_boundary_has_earlier_core_join run distinct onePort earlierDrop drop forest
      (fun a an => (earlier a an).completedInitiate)
  have hn := hfirst.trans_lt (fk.trans_lt earlierDrop)
  have on := overlap.before.trans hn
  have localForest := forest.anti (branch_graph_mono W run.2 on.le)
  obtain ⟨join⟩ := overlap.certified_physical_connect run distinct onePort
    (forest.anti (branch_graph_mono W run.2 hn.le)) (fun j jh => earlier j (jh.trans hn))
  refine ⟨first,fk,node,opening,noDrop,h,hfirst,name,named,different,high,low,highName,lowName,
    overlap,lowAtOverlap,join,?_⟩
  by_cases fits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level
  · exact Or.inl fits
  · obtain ⟨stage,stageBefore,_,_,_,_,accept,acceptBefore,_,_,_,_,_,exchange,bound,⟨rise⟩⟩ :=
      join.overhigh_before_drop_has_live_rank_rise run distinct overlap.completed overlap.fresh
        localForest (fun j jo => earlier j (jo.trans on))
        (fun j jo => noDrop j (jo.trans ofirst)) (Nat.lt_of_not_ge fits)
    have before := acceptBefore.trans
      (stageBefore.trans (join.beforeDelivery.trans join.beforeService))
    have nested := rise.has_earlier_overlap_between_distinct_cores run distinct onePort exchange before
      (bound.trans_lt (Nat.lt_of_not_ge fits))
      (fun j jo => (earlier j (jo.trans on)).completedInitiate)
      (fun j jo => noDrop j (jo.trans ofirst)) localForest
    exact Or.inr ⟨stage,stageBefore,accept,acceptBefore,exchange,bound,rise,nested⟩


end DistributedAlgorithms.GHS.Protocol

