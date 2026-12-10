import DistributedAlgorithms.IOA.AsyncGHSHaltCoreAbsorptionThreshold
import DistributedAlgorithms.IOA.AsyncGHSSettledReciprocalParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A settled installation across the active core cannot be an
ordinary fresh-absorption relay. It either exposes its own parent
exception or a prior exception at the core absorber's threshold
installation. -/
theorem ParentInstallation.settled_core_edge_requires_parent_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p core birth} (installed : ParentInstallation W.toLinks r n p)
    (settled : installed.mode = .settled)
    (atRank : (r.stateAt n (.inl (W.source p))).level =
      completedLevels W r installed.installation (W.source p))
    (logical : LogicalParticipationCore W r installed.installation (W.source p) core birth)
    (coreEdge : s(W.source p,W.target p) = s(W.source core,W.target core))
    (forest : (BranchGraph W (r.stateAt (installed.installation+1))).IsAcyclic)
    (certified : ∀ k ≤ installed.installation, BoundaryCertificate W r k) :
    installed.HasParentException ∨
      ∃ j < installed.installation, ∃ q,
        ∃ prior : ParentInstallation W.toLinks r (j+1) q,
          prior.installation = j ∧ prior.HasParentException := by
  obtain ⟨t,_,_,_,_,event,_⟩ := installed.actual
  have raw := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
  rw [installed.installedHead,List.map_cons,settled] at raw
  rcases current_rank_initiate_installs_logical_core_or_exception run distinct onePort
      event raw logical atRank forest (fun k before => certified k (Nat.le_of_lt_succ before)) with
    named | exception
  swap
  · exact Or.inl (Or.inl exception)
  let H := CompletedJoinGraph W r installed.installation
  have earlier := installed.sendBeforeInstallation
  have linked : InitiatesUseCompletedLinks W r installed.installation :=
    fun k ki => (certified k ki.le).completedInitiate
  have preForest := forest.anti (branch_graph_mono W run.2 (Nat.le_succ _))
  have completedForest := preForest.anti (completed_join_graph_le_branch W run installed.installation)
  have chain := sent_settled_initiate_has_chain run installed.sentAt installed.sent settled
  have across : H.Adj (W.source (W.reverse p)) (W.target (W.reverse p)) :=
    completed_join_graph_mono W earlier.le (linked _ earlier _ _ _ _ _ installed.sent)
  have senderAttached : H.Reachable (W.source (W.reverse p)) (W.source p) := by
    rw [← W.target_reverse p]
    exact across.reachable
  obtain ⟨root,stage,stageBefore,⟨absorption⟩,subset,freshCase⟩ :=
    chain.logical_parent_of_fresh_absorption run distinct onePort earlier linked completedForest
  have stageEarly := stageBefore.trans earlier
  by_cases already : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root)
  swap
  · have child := freshCase already core birth (logical.along_component senderAttached) named
    rcases child with step | step <;> {
      have kept := (deleteEdges_adj.mp step.1).2
      rw [W.source_reverse,W.target_reverse] at kept
      exact (kept (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans coreEdge))).elim }
  have far : (H.deleteEdges {s(W.target root,W.source root)}).Reachable
      (W.target root) (W.target (W.reverse p)) :=
    subset (show _ from Reachable.refl _)
  have attached := far.mono (deleteEdges_le _)
  rw [W.target_reverse] at attached
  have rootAttached : H.Reachable (W.source root) (W.source p) :=
    (completed_join_graph_mono W stageEarly.le already).reachable.trans attached
  have atRoot := logical.along_component rootAttached
  by_cases rootNamed : W.weight root = W.weight core
  · have edgeIn (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨q,rfl,rfl⟩
    have sameEdge := distinct (edgeIn root) (edgeIn core)
      (by simpa only [← W.correct_weight] using rootNamed)
    have rootRank : completedLevels W r stage (W.source root) =
        (r.stateAt n (.inl (W.source p))).level := by
      apply le_antisymm
      · exact (completedLevels_mono W stageEarly.le _).trans_eq
          ((completedLevels_eq_of_reachable W rootAttached).trans atRank.symm)
      · rw [← absorption.root_level run]
        exact (certified stage stageEarly.le).upper _
    have origin : CompletedRankOrigin W r core birth (r.stateAt n (.inl (W.source p))).level :=
      atRank.symm ▸ logical.origin
    obtain ⟨j,_,js,q,_,prior,exactStep,exceptional⟩ :=
      absorption.current_core_requires_prior_parent_exception run distinct onePort origin sameEdge
        rootRank (preForest.anti (branch_graph_mono W run.2 stageEarly.le))
        (fun k ks => certified k (ks.trans stageEarly.le))
    exact Or.inr ⟨j,js.trans stageEarly,q,prior,exactStep,exceptional⟩
  · obtain ⟨j,js,completed,fresh,older⟩ :=
      absorption.off_core_reciprocal_has_rank_rise_or_obstruction run distinct onePort
        already stageEarly atRoot rootNamed preForest (fun k ki => certified k ki.le)
    exact Or.inl (Or.inr ⟨root,stage,j,js,stageEarly,
      fun eq => rootNamed (eq.trans named.symm),completed,fresh,Or.inl ⟨settled,⟨absorption⟩⟩,older⟩)

/-- A parent exception at the actual installation, or at an earlier
physical installation found by tracing that parent. -/
def ParentInstallation.HasExceptionInHistory
    {n p} (installed : ParentInstallation W.toLinks r n p) : Prop :=
  installed.HasParentException ∨
    ∃ j < installed.installation, ∃ q,
      ∃ prior : ParentInstallation W.toLinks r (j+1) q,
        prior.installation = j ∧ prior.HasParentException

private theorem ParentInstallation.aligned_settled_core_edge_has_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p h core birth} (installed : ParentInstallation W.toLinks r n p)
    (settled : installed.mode = .settled)
    (before : installed.installation+1 ≤ h)
    (aligned : (r.stateAt n (.inl (W.source p))).level = completedLevels W r h (W.source p))
    (origin : CompletedRankOrigin W r core birth (completedLevels W r h (W.source p)))
    (coreEdge : s(W.source p,W.target p) = s(W.source core,W.target core))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k) :
    installed.HasExceptionInHistory := by
  have nextUpper := (certified _ before).upper (W.source p)
  have tag := installed.tag_eq_rank_at_handler run ((Nat.le_succ _).trans before) aligned nextUpper
  have sentBefore : installed.sentAt ≤ h :=
    installed.sendBeforeInstallation.le.trans ((Nat.le_succ installed.installation).trans before)
  have physical := (certified _ sentBefore).completedInitiate _ _ _ _ _ installed.sent
  have completes := completed_join_graph_mono W installed.sendBeforeInstallation.le physical
  rw [W.source_reverse,W.target_reverse] at completes
  have edge := (adj_congr_of_sym2 _ coreEdge).mp completes.symm
  have earlier := origin.stage_before_present edge
  have attached : (CompletedJoinGraph W r installed.installation).Reachable
      (W.source p) (W.source core) := by
    rcases Sym2.eq_iff.mp coreEdge with ⟨source,_⟩ | ⟨source,_⟩
    · rw [source]
    · rw [source]
      exact edge.symm.reachable
  have active : LogicalParticipationCore W r installed.installation (W.source p) core birth :=
    ⟨earlier,(aligned.symm.trans tag) ▸ origin,attached⟩
  exact installed.settled_core_edge_requires_parent_exception run distinct onePort settled tag active
    coreEdge (forest.anti (branch_graph_mono W run.2 before))
    (fun k ki => certified k (ki.trans ((Nat.le_succ _).trans before)))

/-- In a halt with both tags aligned to its completed rank, a
settled parent on either side entails an actual parent exception.
The remaining case has two searching parent installations. -/
theorem HaltReportTrace.aligned_halt_searches_on_both_sides_or_has_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k)
    (localAligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (peerAligned : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      completedLevels W r h (W.target trace.parent)) :
    (trace.localInstall.mode = .searching ∧ trace.peerInstall.mode = .searching) ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory := by
  rcases trace.aligned_halt_uses_core_or_installation_history run distinct onePort forest certified
      localAligned peerAligned with left | right | ⟨core,birth,logical,coreEdge⟩
  · exact Or.inr (Or.inl (Or.inl left))
  · exact Or.inr (Or.inr (Or.inl right))
  have localBefore : trace.localInstall.installation+1 ≤ h :=
    trace.localInstall.installedBeforeObservation
  have peerBefore : trace.peerInstall.installation+1 ≤ h :=
    (Nat.succ_le_of_lt trace.peerInstall.installedBeforeObservation).trans
      (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  have original := logical.origin
  cases lm : trace.localInstall.mode with
  | settled =>
    rw [← trace.owner] at original localAligned
    have localEdge := (congrArg (fun x => s(x,W.target trace.parent)) trace.owner).trans coreEdge
    exact Or.inr (Or.inl (trace.localInstall.aligned_settled_core_edge_has_exception
      run distinct onePort lm localBefore localAligned original localEdge forest certified))
  | searching =>
    cases rm : trace.peerInstall.mode with
    | searching => exact Or.inl ⟨rfl,rfl⟩
    | settled =>
      have edgeAtHalt := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
        (trace.localInstall.completed_parent_link (fun k kh => (certified k kh.le).completedInitiate))
      rw [trace.owner] at edgeAtHalt
      have rank := completedLevels_eq_of_reachable W edgeAtHalt.reachable
      rw [rank] at original
      have peerOrigin : CompletedRankOrigin W r core birth
          (completedLevels W r h (W.source (W.reverse trace.parent))) := by
        rwa [W.source_reverse]
      have aligned : (r.stateAt trace.sendAt (.inl (W.source (W.reverse trace.parent)))).level =
          completedLevels W r h (W.source (W.reverse trace.parent)) := by rwa [W.source_reverse]
      have peerEdge : s(W.source (W.reverse trace.parent),W.target (W.reverse trace.parent)) =
          s(W.source core,W.target core) := by
        rw [W.source_reverse,W.target_reverse,trace.owner]
        exact Sym2.eq_swap.trans coreEdge
      exact Or.inr (Or.inr (trace.peerInstall.aligned_settled_core_edge_has_exception
        run distinct onePort rm peerBefore aligned peerOrigin peerEdge forest certified))


end DistributedAlgorithms.GHS.Protocol

