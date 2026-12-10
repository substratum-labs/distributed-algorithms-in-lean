import DistributedAlgorithms.IOA.AsyncGHSHaltCanonicalParent
import DistributedAlgorithms.IOA.AsyncGHSCurrentRankParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The exact installed tag and its immediate upper bound can be
read at the Initiate handler because that handler cannot join an edge. -/
theorem ParentInstallation.tag_le_rank_at_handler
    (run : r.IsExecution (network W.toLinks)) {n p}
    (installed : ParentInstallation W.toLinks r n p)
    (upper : (r.stateAt (installed.installation+1) (.inl (W.source p))).level ≤
      completedLevels W r (installed.installation+1) (W.source p)) :
    (r.stateAt n (.inl (W.source p))).level ≤ completedLevels W r installed.installation (W.source p) := by
  obtain ⟨t,_,_,_,_,event,_⟩ := installed.actual
  have raw := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
  rw [installed.installedHead,List.map_cons] at raw
  have post : r.stateAt (installed.installation+1) = t := by simp only [Path.stateAt,event]
  have tag : (r.stateAt (installed.installation+1) (.inl (W.source p))).level =
      (r.stateAt n (.inl (W.source p))).level := by
    rw [post,service_head_effect run.2 event raw]
    exact dispatch_initiate_sets_level ..
  have ranks := completedLevels_at_unchanged_graph W
    (completed_graph_unchanged_at_initiate_installation event raw)
  rwa [tag,ranks] at upper

/-- Alignment at a later observation therefore fixes the logical
rank at the installation as well. -/
theorem ParentInstallation.tag_eq_rank_at_handler
    (run : r.IsExecution (network W.toLinks)) {n m p}
    (installed : ParentInstallation W.toLinks r n p)
    (observed : installed.installation ≤ m)
    (aligned : (r.stateAt n (.inl (W.source p))).level = completedLevels W r m (W.source p))
    (upper : (r.stateAt (installed.installation+1) (.inl (W.source p))).level ≤
      completedLevels W r (installed.installation+1) (W.source p)) :
    (r.stateAt n (.inl (W.source p))).level = completedLevels W r installed.installation (W.source p) := by
  apply le_antisymm (installed.tag_le_rank_at_handler run upper)
  rw [aligned]
  exact completedLevels_mono W observed _

/-- The two alternatives to a canonical physical parent given by the
current-rank handler theorem, retaining the exact older root and its
protocol evidence. -/
def ParentInstallation.HasParentException
    {n p} (installed : ParentInstallation W.toLinks r n p) : Prop :=
  let l := (r.stateAt n (.inl (W.source p))).level
  let f := installed.core
  CoreRankOriginException W r (installed.installation+1) f l ∨
    ∃ root stage h, h < stage ∧ stage < installed.installation ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
      ((installed.mode = .settled ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f)) ∨
        (installed.mode = .searching ∧ ∃ last, stage < last ∧ last < installed.installation ∧
          SearchingWaveRoot W r root stage l f last)) ∧
      (completedLevels W r (h+1) (W.source root) <
        completedLevels W r installed.installation (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root h, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j h)

/-- Apply the current-rank theorem to the exact retained physical
installation, with the logical core computed from the join graph. -/
theorem ParentInstallation.canonical_parent_or_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p} (installed : ParentInstallation W.toLinks r n p)
    (atRank : (r.stateAt n (.inl (W.source p))).level =
      completedLevels W r installed.installation (W.source p))
    (forest : (BranchGraph W (r.stateAt (installed.installation+1))).IsAcyclic)
    (earlier : ∀ k < installed.installation+1, BoundaryCertificate W r k) :
    installed.HasParentException ∨
      ∃ core birth, LogicalParticipationCore W r installed.installation (W.source p) core birth ∧
        (logicalCoreChild (CompletedJoinGraph W r installed.installation)
          (W.source core) (W.target core) (W.target p) (W.source p) ∨
          s(W.source p,W.target p) = s(W.source core,W.target core)) := by
  have positive := (sent_initiate_has_seed run installed.sent).positive_level_and_edge.1
  rw [atRank] at positive
  obtain ⟨core,birth,logical⟩ := positive_rank_has_logical_participation_core positive
  obtain ⟨t,_,_,_,_,event,_⟩ := installed.actual
  have raw := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
  rw [installed.installedHead,List.map_cons] at raw
  rcases (current_rank_initiate_parent_or_protocol_history run distinct onePort
      event raw logical atRank forest earlier).2 with child | corePeer | older
  · exact Or.inr ⟨core,birth,logical,.inl child⟩
  · exact Or.inr ⟨core,birth,logical,.inr (Sym2.eq_swap.trans corePeer)⟩
  · exact Or.inl older

/-- If both report endpoints carry the halted component's current
logical rank, their exact parent installations either witness an
older protocol exception or lie on the same actual core edge. -/
theorem HaltReportTrace.aligned_halt_uses_core_or_installation_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k)
    (localAligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (peerAligned : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      completedLevels W r h (W.target trace.parent)) :
    trace.localInstall.HasParentException ∨ trace.peerInstall.HasParentException ∨
      ∃ core birth, LogicalParticipationCore W r h i core birth ∧
        s(i,W.target trace.parent) = s(W.source core,W.target core) := by
  have localBefore : trace.localInstall.installation + 1 ≤ h :=
    trace.localInstall.installedBeforeObservation
  have peerBefore : trace.peerInstall.installation + 1 ≤ h :=
    (Nat.succ_le_of_lt trace.peerInstall.installedBeforeObservation).trans
      (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  have lhs : (r.stateAt h (.inl (W.source trace.parent))).level =
      completedLevels W r h (W.source trace.parent) := by rwa [trace.owner]
  have rhs : (r.stateAt trace.sendAt (.inl (W.source (W.reverse trace.parent)))).level =
      completedLevels W r h (W.source (W.reverse trace.parent)) := by
    rwa [W.toLinks.source_reverse]
  have localRank := trace.localInstall.tag_eq_rank_at_handler run
    ((Nat.le_succ _).trans localBefore) lhs ((certified _ localBefore).upper _)
  have peerRank := trace.peerInstall.tag_eq_rank_at_handler run
    ((Nat.le_succ _).trans peerBefore) rhs ((certified _ peerBefore).upper _)
  rcases trace.localInstall.canonical_parent_or_history run distinct onePort localRank
      (forest.anti (branch_graph_mono W run.2 localBefore))
      (fun k before => certified k (before.le.trans localBefore)) with
    exceptional | ⟨localCore,localBirth,localLogical,localParent⟩
  · exact Or.inl exceptional
  rcases trace.peerInstall.canonical_parent_or_history run distinct onePort peerRank
      (forest.anti (branch_graph_mono W run.2 peerBefore))
      (fun k before => certified k (before.le.trans peerBefore)) with
    exceptional | ⟨peerCore,peerBirth,peerLogical,peerParent⟩
  · exact Or.inr (Or.inl exceptional)
  have leftRetained := lhs.symm.trans localRank
  have rightRetained := rhs.symm.trans peerRank
  rw [trace.owner] at localLogical localParent leftRetained
  rw [W.toLinks.source_reverse,W.toLinks.target_reverse,trace.owner] at peerParent
  rw [W.toLinks.source_reverse] at peerLogical rightRetained
  have rightParent :
      logicalCoreChild (CompletedJoinGraph W r trace.peerInstall.installation)
        (W.source peerCore) (W.target peerCore) i (W.target trace.parent) ∨
      s(i,W.target trace.parent) = s(W.source peerCore,W.target peerCore) :=
    peerParent.elim Or.inl (fun same => Or.inr (Sym2.eq_swap.trans same))
  have ⟨_,_,edge⟩ := trace.retained_canonical_parents_use_same_core run forest
    (fun k before => (certified k before.le).completedInitiate) localLogical peerLogical
    leftRetained rightRetained localParent rightParent
  exact Or.inr (Or.inr ⟨localCore,localBirth,
    localLogical.persist_of_rank_eq trace.localInstall.installedBeforeObservation.le leftRetained,edge⟩)


end DistributedAlgorithms.GHS.Protocol

