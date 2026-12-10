import DistributedAlgorithms.IOA.AsyncGHSAcceptEpochSettledChange

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A physical Accept is sent in reply to a Test whose advertised
level was already supported at the responding endpoint. -/
theorem AcceptExchange.test_level_le_responding_cut_rank
    (run : r.IsExecution (network W.toLinks)) {e n i h}
    (exchange : AcceptExchange W.toLinks r n i e) (before : n ≤ h)
    (earlier : ∀ j < h, BoundaryCertificate W r j) :
    exchange.testLevel ≤ completedLevels W r h (W.target e) := by
  have replyBefore := exchange.timeSend.trans (exchange.timeDelivery.trans (exchange.timeBuffered.trans_le before))
  have level := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.target e)) (w := W.weight)
    (s := {r.stateAt exchange.replyService (.inl (W.target e)) with inbox := exchange.replyTail})
    (fun asleep => coreless_level_invariant.stateAt run exchange.replyService _
      (sleeping_core_invariant.stateAt run exchange.replyService _ asleep))
  have ready := exchange.replyReady
  rw [level] at ready
  exact ready.trans ((earlier exchange.replyService replyBefore).upper _ |>.trans
    (completedLevels_mono W replyBefore.le _))

/-- The witnessed upward installation while the original probe was
live, including the actual internal settled absorption that drove it.
Both endpoints of that absorption are on the probe source's side
before the connecting edge completes. -/
structure LiveAcceptRankRise (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (h start finish level : Nat) where
  installation : Nat
  afterTest : start < installation
  beforeAccept : installation < finish
  lower : (r.stateAt installation (.inl (W.source e))).level < level
  input : Port
  inputOwner : W.source input = W.source e
  otherNeighbor : W.target input ≠ W.target e
  core : Nat
  state : Config Node Port
  tail : List (Port × Packet)
  handled : r.events.get? installation = some (.internal (W.source e) (),state)
  head : (r.stateAt installation (.inl (W.source e))).inbox = (input,.initiate level core .settled) :: tail
  sendAt : Nat
  delivery : Nat
  sendBeforeDelivery : sendAt < delivery
  deliveryBeforeInstallation : delivery < installation
  chain : SettledInitiateChain W.toLinks r level core (W.reverse input) sendAt
  inputCompleted : (CompletedJoinGraph W r sendAt).Adj (W.source input) (W.target input)
  root : Port
  rootStage : Nat
  absorptionBeforeSend : rootStage < sendAt
  absorption : SettledAbsorption W.toLinks r root rootStage level core
  rootOnSide : (CompletedJoinGraph W r h).Reachable (W.source e) (W.source root)
  donorOnSide : (CompletedJoinGraph W r h).Reachable (W.source e) (W.target root)

/-- If the eventual Connect tag equals the source component's rank
and strictly exceeds the responding component's rank, the exact
accepted Test advertised a lower level. Its matching probe survived
a real exact-level settled installation before Accept service.
The absorption responsible for the wave stayed within the source
side of the still-uncompleted cut. -/
theorem ConnectChangeRootAcceptEpoch.higher_cut_rank_has_internal_settled_rise
    (run : r.IsExecution (network W.toLinks)) {e a b tag h}
    (epoch : ConnectChangeRootAcceptEpoch W r e a b tag)
    (before : b ≤ h)
    (atRank : tag = completedLevels W r h (W.source e))
    (higher : completedLevels W r h (W.target e) < tag)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ j < h, BoundaryCertificate W r j) :
    Nonempty (LiveAcceptRankRise W r e h epoch.exchange.testSend epoch.acceptService tag) := by
  have acceptsBeforeRoute := epoch.acceptBeforeConnect.trans epoch.connectStageBeforeRoute
  have acceptsBeforeCut := acceptsBeforeRoute.trans (epoch.routeBeforeSend.trans_le before)
  have exchangeBefore := epoch.exchange.timeTest.trans (epoch.exchange.timeReply.trans
    (epoch.exchange.timeSend.trans (epoch.exchange.timeDelivery.trans epoch.exchange.timeBuffered)))
  have testBound := epoch.exchange.test_level_le_responding_cut_rank run acceptsBeforeCut.le earlier
  have startsLower : (r.stateAt epoch.exchange.testSend (.inl (W.source e))).level < tag := by
    rw [(sent_test_has_current_metadata run epoch.exchange.testSendEvent).1]
    exact testBound.trans_lt higher
  have acceptLevel := (metadata_preserved_without_installation run acceptsBeforeRoute.le
    epoch.installationEpoch).2.1.symm.trans epoch.sameLevel
  obtain ⟨j,testBefore,jAccept,lower,t,p,l,core,mode,tail,service,head,level,raised⟩ :=
    level_threshold_crossing_has_initiate run exchangeBefore.le startsLower acceptLevel.ge
  have strict : epoch.exchange.testSend < j := by
    apply lt_of_le_of_ne testBefore
    intro same
    subst j
    have clash := congrArg Prod.fst (Option.some.inj (epoch.exchange.testSendEvent.symm.trans service))
    cases clash
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,service]
  have jh := jAccept.trans acceptsBeforeCut
  have postBound : j+1 < h := (show j+1 ≤ _ from jAccept).trans_lt acceptsBeforeCut
  have bound := (earlier (j+1) postBound).upper (W.source e)
  rw [post,level] at bound
  have exactLevel : l = tag :=
    le_antisymm (bound.trans ((completedLevels_mono W postBound.le _).trans atRank.symm.le)) raised
  rw [exactLevel] at head
  cases mode with
  | searching =>
    have after : ProbeMessageInvariant W.toLinks t := post ▸ (earlier (j+1) postBound).counts
    exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run service head (earlier j jh).counts).1
      after) e rfl (epoch.live j testBefore jAccept.le)).elim
  | settled =>
    obtain ⟨owner,s,d,sd,dj,chain,_,_⟩ := settled_installation_has_chain run service head
    obtain ⟨v,sent⟩ := chain.final_send
    have sj := sd.trans dj
    have input := linked s (sj.trans jh) (W.reverse p) _ _ _ _ sent
    rw [W.source_reverse,W.target_reverse] at input
    have other : W.target p ≠ W.target e := by
      intro same
      apply fresh
      simpa only [owner,same] using completed_join_graph_mono W (sj.trans jh).le input.symm
    obtain ⟨root,stage,stageBefore,⟨absorption⟩,path⟩ := chain.connected_root run (sj.trans jh)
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
        stageBefore.trans (sj.trans jh),rootCompletion⟩
    exact ⟨⟨j,strict,jAccept,lower,p,owner,other,core,t,tail,service,head,s,d,sd,dj,chain,input.symm,
      root,stage,stageBefore,absorption,rootSide,rootSide.trans rootEdge.reachable⟩⟩


end DistributedAlgorithms.GHS.Protocol

