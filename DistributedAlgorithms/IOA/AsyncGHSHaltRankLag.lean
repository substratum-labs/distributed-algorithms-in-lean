import DistributedAlgorithms.IOA.AsyncGHSHaltParentHistory
import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankRiseEvent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The observed parent tag is already old when installed, or the
logical component grows past that tag at a specific later join. -/
def ParentInstallation.HasRankLag
    {n p} (installed : ParentInstallation W.toLinks r n p) (finish : Nat) : Prop :=
  let i := W.source p
  let tag := (r.stateAt n (.inl i)).level
  tag < completedLevels W r installed.installation i ∨
    ∃ j, installed.installation < j ∧ j < finish ∧
      (∀ k, installed.installation ≤ k → k ≤ j → completedLevels W r k i = tag) ∧
      tag < completedLevels W r (j+1) i ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
          (CompletedJoinGraph W r j).Reachable (W.target e) i)

theorem ParentInstallation.rank_lag_has_physical_history
    (run : r.IsExecution (network W.toLinks)) {n p finish}
    (installed : ParentInstallation W.toLinks r n p)
    (observed : installed.installation + 1 ≤ finish)
    (upper : (r.stateAt (installed.installation+1) (.inl (W.source p))).level ≤
      completedLevels W r (installed.installation+1) (W.source p))
    (lag : (r.stateAt n (.inl (W.source p))).level < completedLevels W r finish (W.source p)) :
    installed.HasRankLag finish := by
  have bound := installed.tag_le_rank_at_handler run upper
  rcases lt_or_eq_of_le bound with late | aligned
  · exact Or.inl late
  · obtain ⟨t,_,_,_,_,event,_⟩ := installed.actual
    have raw := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
    rw [installed.installedHead,List.map_cons] at raw
    have ranks := completedLevels_at_unchanged_graph W
      (completed_graph_unchanged_at_initiate_installation event raw)
    have startAligned : completedLevels W r (installed.installation+1) (W.source p) =
        (r.stateAt n (.inl (W.source p))).level := by rw [ranks,aligned]
    have increased := startAligned.symm ▸ lag
    obtain ⟨j,ij,jf,steady,growth,joined⟩ :=
      first_completed_rank_rise_has_join observed increased
    refine Or.inr ⟨j,ij,jf,?_ ,by simpa only [startAligned] using growth,joined⟩
    intro k after before
    rcases after.eq_or_lt with equal | later
    · simpa only [← equal] using aligned.symm
    · exact (steady k later before).trans startAligned

/-- A certified halt can be reduced to actual rank lag, exact older
orientation exceptions, or the active core edge. The observed tags
need not be assumed aligned. -/
theorem HaltReportTrace.halt_uses_core_or_has_rank_or_parent_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k) :
    trace.localInstall.HasRankLag h ∨ trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasParentException ∨ trace.peerInstall.HasParentException ∨
      ∃ core birth, LogicalParticipationCore W r h i core birth ∧
        s(i,W.target trace.parent) = s(W.source core,W.target core) := by
  have localBefore : trace.localInstall.installation + 1 ≤ h :=
    trace.localInstall.installedBeforeObservation
  have peerSend := (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  have peerBefore : trace.peerInstall.installation + 1 ≤ h :=
    (Nat.succ_le_of_lt trace.peerInstall.installedBeforeObservation).trans peerSend
  have localUpper := (certified h le_rfl).upper i
  have peerUpper := ((certified trace.sendAt peerSend).upper (W.target trace.parent)).trans
    (completedLevels_mono W peerSend _)
  rcases lt_or_eq_of_le localUpper with lag | localAligned
  · have older := trace.localInstall.rank_lag_has_physical_history run localBefore
      ((certified _ localBefore).upper _) (by rwa [trace.owner])
    exact Or.inl older
  rcases lt_or_eq_of_le peerUpper with lag | peerAligned
  · have older := trace.peerInstall.rank_lag_has_physical_history run peerBefore
      ((certified _ peerBefore).upper _) (by rwa [W.toLinks.source_reverse])
    exact Or.inr (Or.inl older)
  exact Or.inr (Or.inr (trace.aligned_halt_uses_core_or_installation_history run distinct onePort
    forest certified localAligned peerAligned))


end DistributedAlgorithms.GHS.Protocol

