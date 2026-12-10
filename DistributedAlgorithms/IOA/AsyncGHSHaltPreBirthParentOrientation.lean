import DistributedAlgorithms.IOA.AsyncGHSHaltUnifiedPeerSpanning
import DistributedAlgorithms.IOA.AsyncGHSCurrentRankParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- At a pre-birth exact-rank off-port relay (`k < birth < h`) naming
an older `LogicalParticipationCore`, applying the current-rank parent
theorem pins `(u (.inl i)).parent = some q` and classifies `q` as
either the canonical logical child predecessor or core peer in the
older core's search tree, an earlier `CoreRankOriginException`, or an
actual off-core wave rooted on a prior reciprocal completion with
either later completed-rank growth or an earlier routing obstruction. -/
theorem HaltReportTrace.prebirth_same_level_relay_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h birth k q u tail core oldBirth} (trace : HaltReportTrace W r i h)
    (kBeforeBirth : k < birth)
    (birthBeforeH : birth < h)
    (kRankEq : completedLevels W r k i =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level)
    (event : r.events.get? k = some (.internal i (),u))
    (head : (r.stateAt k (.inl i)).inbox = (q,.initiate
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
      trace.peerInstall.core trace.peerInstall.mode) :: tail)
    (logical : LogicalParticipationCore W r k i core oldBirth)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ m < h, BoundaryCertificate W r m) :
    (u (.inl i)).parent = some q ∧
      (logicalCoreChild (CompletedJoinGraph W r k) (W.source core) (W.target core) (W.target q) i ∨
        s(W.target q,i) = s(W.source core,W.target core) ∨
        CoreRankOriginException W r (k+1) trace.peerInstall.core
          (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∨
        ∃ root stage r0, r0 < stage ∧ stage < k ∧ W.weight root ≠ trace.peerInstall.core ∧
          JoinCompletedAt W.toLinks r root r0 ∧
          ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
          ((trace.peerInstall.mode = .settled ∧
              Nonempty (SettledAbsorption W.toLinks r root stage
                (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
                trace.peerInstall.core)) ∨
            (trace.peerInstall.mode = .searching ∧
              ∃ last, stage < last ∧ last < k ∧
                SearchingWaveRoot W r root stage
                  (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
                  trace.peerInstall.core last)) ∧
          (completedLevels W r (r0+1) (W.source root) < completedLevels W r k (W.source root) ∨
            ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
              JoinLevelObstruction W.toLinks r root cert.tag j r0)) := by
  have kSuccLeH : k + 1 ≤ h := Nat.succ_le_of_lt (kBeforeBirth.trans birthBeforeH)
  have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 kSuccLeH)
  have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
    fun m mk => earlier m (mk.trans_le kSuccLeH)
  exact current_rank_initiate_parent_or_protocol_history run distinct onePort
    event head logical kRankEq.symm forestKSucc earlierKSucc


end DistributedAlgorithms.GHS.Protocol

