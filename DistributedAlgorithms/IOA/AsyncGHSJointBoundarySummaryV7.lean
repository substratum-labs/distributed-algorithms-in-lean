import DistributedAlgorithms.IOA.AsyncGHSJointBoundarySummaryV6
import DistributedAlgorithms.IOA.AsyncGHSSearchingLiveSlotEpoch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `first_joint_boundary_failure_classified_drop` by
applying `live_slot_lag_reduces_to_settled_stale_or_mid_search_join`
to Disjunct 7 (the searching-`Initiate` live-slot lag arm):
- any intervening `.settled` `Initiate` between the latest searching epoch `s`
  and `k` folds directly into Disjunct 3 (`SettledAbsorption < a`),
- leaving Disjunct 7 with all original V6 fields at `k` (`k + 1 = a`) plus the
  exact latest searching epoch `s < k`, `NoInstallation r i (s + 1) k`,
  constant `level = l_s` and continuous `testing ≠ none` on `(s, k]`, and
  either a stale search start (`l_s < completedLevels W r s i`) or a
  mid-search fresh completed join `j ∈ (s, k)` touching `i`'s component. -/
theorem first_joint_boundary_failure_classified_live_slot [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ BoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧ (∀ b < a, BoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ c d limit, limit < a ∧
         ∃ terminal : FirstCoreOverlap W r c d limit,
           ∃ fitted : CertifiedOverlapConnect W r terminal.port terminal.service,
             CompletedRankOrigin W r terminal.port terminal.service (fitted.tag + 1)) ∨
       (∃ b < a, ∃ q0 tag f u' tail',
         r.events.get? b = some (.internal (W.source q0) (), u') ∧
         (r.stateAt b (.inl (W.source q0))).inbox = (q0, .connect tag) :: tail' ∧
         (r.stateAt b (.inl (W.source q0))).phase = .searching ∧
         (r.stateAt b (.inl (W.source q0))).core = some f ∧
         tag < (r.stateAt b (.inl (W.source q0))).level) ∨
       (∃ root absorbed l f, absorbed < a ∧
         Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
       (∃ m < a, ∃ l f root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
         JoinCompletedAt W.toLinks r root r0 ∧
         ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
         ∃ last, stage < last ∧ last < m ∧
           SearchingWaveRoot W r root stage l f last ∧
         completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) ∨
       (∃ root h j b, h < j ∧ j < b ∧ b < a ∧
         JoinCompletedAt W.toLinks r root h ∧
         ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
         (∀ m, h+1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
           completedLevels W r (h+1) (W.source root)) ∧
         completedLevels W r (h+1) (W.source root) < completedLevels W r (j+1) (W.source root) ∧
         ∃ e, JoinCompletedAt W.toLinks r e j ∧
           ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
           completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
           let cut := (CompletedJoinGraph W r (j+1)).deleteEdges {s(W.source root,W.target root)}
           (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
           (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) ∨
       (∃ e tag, FreshConnectStaging W r e tag a ∧
         WinningConnectAt W r e a ∧ (r.stateAt a (.inl (W.source e))).level = tag ∧
         (tag < completedLevels W r a (W.source e) ∨
           (¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
             (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
               ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∧
             ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
               (candidateWeight (r.stateAt a (.inl (W.source e))).bestWeight ≤
                 candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
                 ChangeRootWeightObstruction W.toLinks r a a) ∧
               ((CompletedJoinGraph W r a).Reachable (W.source e) root ∨
                 ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                   MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
                   (((CompletedJoinGraph W r a).Reachable (W.source e) (W.source p) ∧
                       ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧ W.weight p < W.weight e) ∨
                    ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧
                       ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.source p))))) ∨
           ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
             ¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic))) ∨
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
         r.events.get? k = some (.internal i (), u) ∧
         (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
         (r.stateAt k (.inl i)).testing ≠ none ∧
         (r.stateAt k (.inl i)).level < completedLevels W r k i ∧
         (r.stateAt k (.inl i)).level ≤ l ∧ l ≤ completedLevels W r k i ∧
         ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
           r.events.get? s = some (.internal i (), t_s) ∧
           (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
           NoInstallation r i (s + 1) k ∧
           (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
           (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).testing ≠ none) ∧
           (l_s < completedLevels W r s i ∨
            ∃ j e, s < j ∧ j < k ∧
              JoinCompletedAt W.toLinks r e j ∧
              ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
              completedLevels W r j i = l_s ∧
              l_s < completedLevels W r (j + 1) i ∧
              ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
               (CompletedJoinGraph W r j).Reachable (W.target e) i))) ∨
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
         let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port,W.target debit.port)}
         ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
           ∃ q, W.source q = i ∧ q ≠ debit.port ∧
             ∃ replacement : ParentInstallation W.toLinks r a q,
               cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
               ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                 epoch.requestSend < replacement.installation))) := by
  obtain ⟨a, aPos, aLeN, earlier, inTree, cases⟩ :=
    first_joint_boundary_failure_classified_drop run minimum distinct onePort fails
  refine ⟨a, aPos, aLeN, earlier, inTree, ?_⟩
  rcases cases with d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8
  · exact Or.inl d1
  · exact Or.inr (Or.inl d2)
  · exact Or.inr (Or.inr (Or.inl d3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl d4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d6)))))
  · obtain ⟨k, hka, i, p, l, f, u, tail, evK, headK, liveK, lagK, leIn, leRank⟩ := d7
    have earlierK : ∀ m < k + 1, BoundaryCertificate W r m := by
      intro m hm
      exact earlier m (by omega)
    rcases live_slot_lag_reduces_to_settled_stale_or_mid_search_join run liveK lagK earlierK with
      ⟨root, absorbed, lAbs, fAbs, hAbsLt, hAbs⟩ | hEpoch
    · exact Or.inr (Or.inr (Or.inl ⟨root, absorbed, lAbs, fAbs, by omega, hAbs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, hka, i, p, l, f, u, tail, evK, headK, liveK, lagK, leIn, leRank, hEpoch⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d8))))))


end DistributedAlgorithms.GHS.Protocol

