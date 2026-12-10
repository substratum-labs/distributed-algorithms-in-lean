import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryMasterV4
import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryUpper

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `first_extended_boundary_failure_v4` by wiring
`extended_boundary_upper_failure_classified` into Component 1
(`upper`): Component 1 now reduces purely to an earlier installed-level drop
strictly before `a` or the bounded off-core reciprocal completed-rank-rise join
(with ZERO `SettledAbsorption` bailouts on Components 1, 4, and 5, while
Component 6 retains only its positive-incoming `WinningParentReportAt` arm). -/
theorem first_extended_boundary_failure_v5 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ ExtendedBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, ExtendedBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      (((∃ z < a, ∃ x, (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
        ∃ root h j b, h < j ∧ j < b ∧ b + 1 < a ∧
          JoinCompletedAt W.toLinks r root h ∧
          ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
          (∀ m, h + 1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
            completedLevels W r (h + 1) (W.source root)) ∧
          completedLevels W r (h + 1) (W.source root) < completedLevels W r (j + 1) (W.source root) ∧
          ∃ e, JoinCompletedAt W.toLinks r e j ∧
            ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
            completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
            let cut := (CompletedJoinGraph W r (j + 1)).deleteEdges {s(W.source root, W.target root)}
            (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
            (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) ∨
       (∃ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode), t) ∧
         ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) ∨
       (∃ e tag, FreshConnectStaging W r e tag a ∧
         ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
           tag = completedLevels W r a (W.source e))) ∨
       ((∃ k, k + 1 = a ∧ ∃ i, (r.stateAt (k + 1) (.inl i)).level < (r.stateAt k (.inl i)).level) ∨
        ∃ k, k + 1 = a ∧ ∃ i p l f u tail,
          r.events.get? k = some (.internal i (), u) ∧
          (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
          ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
            0 < l_s ∧
            r.events.get? s = some (.internal i (), t_s) ∧
            (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
            NoInstallation r i (s + 1) k ∧
            (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
            (∀ h, s < h → h ≤ k →
              (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching) ∧
            ((l = l_s ∧ l_s = completedLevels W r k i) ∨
             l_s < completedLevels W r s i ∨
             ∃ j e, s < j ∧ j < k ∧
               JoinCompletedAt W.toLinks r e j ∧
               ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
               completedLevels W r j i = l_s ∧
               l_s < completedLevels W r (j + 1) i ∧
               ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
                (CompletedJoinGraph W r j).Reachable (W.target e) i))) ∨
       (∃ i,
         (∃ h < a, ∃ v, (r.stateAt (h + 1) (.inl v)).level < (r.stateAt h (.inl v)).level) ∨
         ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
           let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
           ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
             ∃ q, W.source q = i ∧ q ≠ debit.port ∧
               ∃ replacement : ParentInstallation W.toLinks r a q,
                 cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                 ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                   epoch.requestSend < replacement.installation)) ∨
       (∃ i p l f u tail,
         r.events.get? a = some (.internal i (), u) ∧
         (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
         (r.stateAt a (.inl i)).phase = .searching ∧
         ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) ∧
         ∃ root stage, stage < a ∧
           ∃ abs : SettledAbsorption W.toLinks r root stage l f,
             0 < abs.incomingLevel ∧
             ∃ j_c < abs.connectSend,
               (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
               ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
               ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                 (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hInTree, hCases⟩ :=
    first_extended_boundary_failure_v4 run minimum distinct onePort fails
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with ⟨i, hExcess⟩ | d2 | d3 | d4 | d5 | d6
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt haPos)
    rcases extended_boundary_upper_failure_classified run distinct onePort minimum hEarlier hExcess with
      ⟨z, hzk, x, hDrop⟩ | ⟨root, h, j, b, hj, jb, bk, rest⟩
    · exact Or.inl (Or.inl ⟨z, hzk.trans (Nat.lt_succ_self k), x, hDrop⟩)
    · exact Or.inl (Or.inr ⟨root, h, j, b, hj, jb, Nat.succ_lt_succ bk, rest⟩)
  · exact Or.inr (Or.inl d2)
  · exact Or.inr (Or.inr (Or.inl d3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl d4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d6))))


end DistributedAlgorithms.GHS.Protocol

