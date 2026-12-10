import DistributedAlgorithms.IOA.AsyncGHSHaltStalePeerRise
import DistributedAlgorithms.IOA.AsyncGHSCurrentRankParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- At the exact threshold-crossing `Initiate` installation `m` of a
stale-Report peer rise, `completedLevels W r m peer = hi > 0` supplies
an active `LogicalParticipationCore`, and `current_rank_initiate_parent_or_protocol_history`
pins `(u (.inl peer)).parent = some q` and classifies `q`. -/
theorem HaltReportTrace.stale_peer_rise_install_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (reached : (r.stateAt h (.inl i)).level ≤
      (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ m, trace.sendAt < m ∧ m < trace.localInstall.sentAt ∧
      ∃ q f mode u tail core birth,
        r.events.get? m = some (.internal (W.target trace.parent) (),u) ∧
        (r.stateAt m (.inl (W.target trace.parent))).inbox =
          (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail ∧
        LogicalParticipationCore W r m (W.target trace.parent) core birth ∧
        (u (.inl (W.target trace.parent))).parent = some q ∧
        (logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
            (W.target q) (W.target trace.parent) ∨
          s(W.target q,W.target trace.parent) = s(W.source core,W.target core) ∨
          CoreRankOriginException W r (m+1) f (r.stateAt h (.inl i)).level ∨
          ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
            JoinCompletedAt W.toLinks r root r0 ∧
            ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
            ((mode = .settled ∧
                Nonempty (SettledAbsorption W.toLinks r root stage
                  (r.stateAt h (.inl i)).level f)) ∨
              (mode = .searching ∧
                ∃ last, stage < last ∧ last < m ∧
                  SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level f last)) ∧
            (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
              ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
                JoinLevelObstruction W.toLinks r root cert.tag j r0)) := by
  let peer := W.target trace.parent
  let hi := (r.stateAt h (.inl i)).level
  obtain ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,mEvent,mHead,_,_,rankM⟩ :=
    trace.stale_report_peer_rise_has_exact_installation run older lower reached aligned earlier
  have posRank : 0 < completedLevels W r m peer := by
    rw [rankM]
    exact Nat.zero_lt_of_lt lower
  obtain ⟨core,birth,logical⟩ := positive_rank_has_logical_participation_core posRank
  have mSuccLeH : m + 1 ≤ h := Nat.succ_le_of_lt
    (mLtLocal.trans (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation))
  have forestMSucc : (BranchGraph W (r.stateAt (m+1))).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 mSuccLeH)
  have earlierMSucc : ∀ k < m+1, BoundaryCertificate W r k :=
    fun k km => earlier k (km.trans_le mSuccLeH)
  obtain ⟨parentEq,classified⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
    mEvent mHead logical rankM.symm forestMSucc earlierMSucc
  exact ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,core,birth,mEvent,mHead,logical,parentEq,classified⟩

/-- When the active logical core at `m` is the halt edge itself
(`s(i, peer) = s(W.source core, W.target core)`), `peer` is a core
endpoint and cannot have a `logicalCoreChild` parent. Consequently, the
threshold-crossing `Initiate` at `m` must arrive directly from `i` on
`W.reverse trace.parent`, or expose a `CoreRankOriginException` or an
earlier off-core reciprocal wave. -/
theorem HaltReportTrace.stale_peer_rise_on_core_forces_parent_port_or_exception
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h m q f mode tail core birth} (trace : HaltReportTrace W r i h)
    (mBeforeH : m < h)
    (mHead : (r.stateAt m (.inl (W.target trace.parent))).inbox =
      (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail)
    (logical : LogicalParticipationCore W r m (W.target trace.parent) core birth)
    (onCore : s(i,W.target trace.parent) = s(W.source core,W.target core))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (classified :
      logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
          (W.target q) (W.target trace.parent) ∨
        s(W.target q,W.target trace.parent) = s(W.source core,W.target core) ∨
        CoreRankOriginException W r (m+1) f (r.stateAt h (.inl i)).level ∨
        ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
          JoinCompletedAt W.toLinks r root r0 ∧
          ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
          ((mode = .settled ∧
              Nonempty (SettledAbsorption W.toLinks r root stage
                (r.stateAt h (.inl i)).level f)) ∨
            (mode = .searching ∧
              ∃ last, stage < last ∧ last < m ∧
                SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level f last)) ∧
          (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
            ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
              JoinLevelObstruction W.toLinks r root cert.tag j r0)) :
    q = W.reverse trace.parent ∨
      CoreRankOriginException W r (m+1) f (r.stateAt h (.inl i)).level ∨
      ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
        JoinCompletedAt W.toLinks r root r0 ∧
        ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
        ((mode = .settled ∧
            Nonempty (SettledAbsorption W.toLinks r root stage
              (r.stateAt h (.inl i)).level f)) ∨
          (mode = .searching ∧
            ∃ last, stage < last ∧ last < m ∧
              SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level f last)) ∧
        (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
          ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
            JoinLevelObstruction W.toLinks r root cert.tag j r0) := by
  let peer := W.target trace.parent
  rcases classified with child | corePeer | exc | wave
  · have forestM : (CompletedJoinGraph W r m).IsAcyclic :=
      (forest.anti (branch_graph_mono W run.2 mBeforeH.le)).anti
        (completed_join_graph_le_branch W run m)
    have noRoot := (logical.child_roots_and_unique_parent forestM).1 (W.target q)
    have peerMem : peer = W.source core ∨ peer = W.target core := by
      have mem : peer ∈ s(i,peer) := Sym2.mem_mk_right i peer
      rw [onCore] at mem
      exact Sym2.mem_iff.mp mem
    change logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core) (W.target q) peer at child
    rcases peerMem with hEq | hEq
    · rw [hEq] at child
      exact (noRoot.1 child).elim
    · rw [hEq] at child
      exact (noRoot.2 child).elim
  · have eqSym : s(W.target q,peer) = s(i,peer) := corePeer.trans onCore.symm
    have targetEq : W.target q = i := by
      rcases Sym2.eq_iff.mp eqSym with ⟨h1,_⟩ | ⟨h1,h2⟩
      · exact h1
      · exact h1.trans h2
    have sourceQ : W.source q = peer :=
      (inbox_packet_has_receive run m (mHead ▸ List.mem_cons_self ..)).1
    have portEq : q = W.reverse trace.parent :=
      onePort (sourceQ.trans (W.source_reverse trace.parent).symm)
        (targetEq.trans ((W.target_reverse trace.parent).trans trace.owner).symm)
    exact Or.inl portEq
  · exact Or.inr (Or.inl exc)
  · exact Or.inr (Or.inr wave)


end DistributedAlgorithms.GHS.Protocol

