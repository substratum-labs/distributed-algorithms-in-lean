import DistributedAlgorithms.IOA.AsyncGHSProbeRankBirth
import DistributedAlgorithms.IOA.AsyncGHSCompletedLevelLineage
import DistributedAlgorithms.IOA.AsyncGHSRelayRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The destination side of successive physical Initiate sends shrinks
along a settled wave in the final completed forest. In particular no
relay takes the wave back across the root edge. -/
theorem SettledInitiateChain.root_contains_final_destination_side
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {l f e n k} (chain : SettledInitiateChain W.toLinks r l f e n) (before : n < k)
    (linked : InitiatesUseCompletedLinks W r k)
    (forest : (CompletedJoinGraph W r k).IsAcyclic) :
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      relaySourceSide (CompletedJoinGraph W r k) (W.target e) (W.source e) ⊆
        relaySourceSide (CompletedJoinGraph W r k) (W.target root) (W.source root) := by
  let H := CompletedJoinGraph W r k
  have edgeOf {j q t} (prior : j < k)
      (sent : r.events.get? j = some (.send q (.initiate l f .settled),t)) :
      H.Adj (W.source q) (W.target q) :=
    completed_join_graph_mono W prior.le (linked j prior q l f .settled t sent)
  induction chain with
  | absorb earlier absorption sent => exact ⟨_,_,earlier,⟨absorption⟩,fun _ => id⟩
  | @relay e p n b d prior tail u v t previous sentBefore receivedBefore serviceBefore
      different branch received service head sent ih =>
    have pathOrder := sentBefore.trans (receivedBefore.trans serviceBefore)
    obtain ⟨root,stage,early,absorption,subset⟩ := ih (pathOrder.trans before)
    have owner : W.source p = W.source e :=
      (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    have reverseEnds : W.target (W.reverse p) = W.source e :=
      (W.target_reverse p).trans owner
    have noBacktrack : W.target e ≠ W.source (W.reverse p) := by
      intro same
      exact different (onePort owner.symm (same.trans (W.source_reverse p)))
    have finalLink := edgeOf before sent
    obtain ⟨previousAfter,previousSend⟩ := previous.final_send
    have previousLink := edgeOf (pathOrder.trans before) previousSend
    have step := relaySourceSide_ssubset H forest finalLink.symm
      (show H.Adj (W.source e) (W.source (W.reverse p)) from reverseEnds ▸ previousLink.symm)
      noBacktrack
    have contained : relaySourceSide H (W.target e) (W.source e) ⊆
        relaySourceSide H (W.target (W.reverse p)) (W.source (W.reverse p)) := by
      rw [reverseEnds]
      exact step.1
    exact ⟨root,stage,early.trans pathOrder,absorption,contained.trans subset⟩

/-- When the probe attained the rank of the wave at an equal-rank
birth and held that logical rank through installation, the wave's
root absorbs on a link that was already completed. A fresh root
completion would put the recipient on the lower donor side at that
event, contradicting the recipient's prior rank. -/
theorem ProbeRankCrossing.retained_birth_forces_reciprocal_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag core} (crossing : ProbeRankCrossing W r e a k tag)
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (named : W.weight crossing.port = core)
    (incoming : entry.level = tag+1)
    (retained : completedLevels W r k (W.source e) = tag+1)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    ∃ root stage, crossing.service < stage ∧ stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      ∃ first < stage, JoinCompletedAt W.toLinks r root first ∧
        ¬ (CompletedJoinGraph W r first).Adj (W.source root) (W.target root) := by
  have linked : InitiatesUseCompletedLinks W r k := fun h hk => (earlier h hk).completedInitiate
  have sendBefore := entry.beforeDelivery.trans entry.beforeInstallation
  have completedForest := forest.anti (completed_join_graph_le_branch W run k)
  obtain ⟨root,stage,early,⟨absorption⟩,contained⟩ :=
    entry.chain.root_contains_final_destination_side run onePort sendBefore linked completedForest
  have before := early.trans sendBefore
  have owner : W.target (W.reverse entry.input) = W.source e :=
    (W.target_reverse entry.input).trans entry.inputOwner
  have onDonor : ((CompletedJoinGraph W r k).deleteEdges {s(W.target root,W.source root)}).Reachable
      (W.source e) (W.target root) := by
    have self : W.target (W.reverse entry.input) ∈ relaySourceSide (CompletedJoinGraph W r k)
        (W.target (W.reverse entry.input)) (W.source (W.reverse entry.input)) := Reachable.refl _
    have side := contained self
    rw [owner] at side
    exact side.symm
  have awake : (r.stateAt stage (.inl (W.source root))).phase ≠ .asleep := by
    rw [(absorption.settled_and_reciprocal run).1]
    decide
  have coreAtRoot : (r.stateAt stage (.inl (W.source root))).core = some core := by
    simpa [wake, awake] using absorption.wokenCore
  have rootAfter := birth.before_stored_core run distinct named
    (fun h hs => linked h (hs.trans before)) coreAtRoot
  refine ⟨root,stage,rootAfter,early,⟨absorption⟩,?_⟩
  have present : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root) := by
    by_contra fresh
    let q := W.reverse root
    have qSource : W.source q = W.target root := W.source_reverse root
    have qTarget : W.target q = W.source root := W.target_reverse root
    have completed : JoinCompletedAt W.toLinks r q stage := by
      refine ⟨absorption.incomingLevel,?_⟩
      simpa only [q, W.toLinks.target_reverse, W.toLinks.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source root) root absorption.incomingLevel stage from
          ⟨absorption.afterStage,absorption.tail,absorption.service,absorption.head,
            Or.inl (absorption.wokenLevel.symm ▸ absorption.lower)⟩)
    have freshQ : ¬ (CompletedJoinGraph W r stage).Adj (W.source q) (W.target q) := by
      rw [qSource,qTarget]
      exact fun link => fresh link.symm
    have donor : ((CompletedJoinGraph W r k).deleteEdges {s(W.source q,W.target q)}).Reachable
        (W.source e) (W.source q) := by simpa only [qSource,qTarget] using onDonor
    have rootBound : tag+1 ≤ completedLevels W r stage (W.target q) := by
      rw [qTarget, ← incoming, ← absorption.root_level run]
      exact (earlier stage before).upper _
    have rootHere : (CompletedJoinGraph W r k).Reachable (W.source e) (W.target q) := by
      have edge : (CompletedJoinGraph W r k).Adj (W.source q) (W.target q) :=
        Or.inl ⟨q,rfl,rfl,stage,before,completed⟩
      exact (donor.mono (deleteEdges_le _)).trans edge.reachable
    have rootExact : completedLevels W r k (W.target q) ≤ tag+1 :=
      ((completedLevels_eq_of_reachable W rootHere).symm.trans retained).le
    have low := completed_level_below_on_old_sending_side W run before completed freshQ forest
      rootBound rootExact (W.source e) donor
    have already := (Nat.succ_le_of_lt crossing.newRank).trans
      (completedLevels_mono W (Nat.succ_le_of_lt rootAfter) (W.source e))
    exact (Nat.not_lt_of_ge already) low
  obtain ⟨first,prior,fresh,completed | completed⟩ := completed_edge_has_first_service onePort present
  · exact ⟨first,prior,completed,fresh⟩
  · change ∃ tag, ConnectCompletedAt W.toLinks r (W.toLinks.target (W.reverse root))
      (W.toLinks.reverse (W.reverse root)) tag first at completed
    rw [W.toLinks.target_reverse,W.toLinks.reverse_reverse] at completed
    obtain ⟨tag,packet,rest,event,head,done⟩ := completed
    have eq := completed_connect_index_unique run event head done
      absorption.service absorption.head (Or.inl (absorption.wokenLevel.symm ▸ absorption.lower))
    exact (prior.ne eq).elim



end DistributedAlgorithms.GHS.Protocol

