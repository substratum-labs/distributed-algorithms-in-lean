import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryCounts

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `first_extended_boundary_failure` by wiring
`extended_boundary_counts_failure_classified` into Component 4
(`counts`):
- any Component 4 `upper` violation (`completedLevels W r a i < level(a, i)`)
  folds directly into Disjunct 1 (`upper`),
- any Component 4 level drop at `k` (`k + 1 = a`) folds cleanly into Disjunct 4
  alongside the 3-way latest-searching-epoch classification (`aligned same-level
  searching reinstallation ∨ stale start ∨ mid-search fresh join`),
- with ZERO bare `SettledAbsorption` bailouts across Components 4 and 5. -/
theorem first_extended_boundary_failure_v2 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ ExtendedBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, ExtendedBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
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
             (CompletedJoinGraph W r a).Reachable (W.source root) i ∧
             ((abs.incomingLevel = 0 ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).core = none ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).testing = none ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).reportsDue = 0 ∧
               (∀ q, HasBranch (r.stateAt abs.connectSend) (W.target root) q → q = W.reverse root)) ∨
              (0 < abs.incomingLevel ∧
               ∃ j_c < abs.connectSend,
                 (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
                 ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
                 ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                   (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hInTree, hCases⟩ :=
    first_extended_boundary_failure run minimum distinct onePort fails
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with d1 | d2 | d3 | ⟨k, hka, i, p, l, f, u, tail, evK, headK, liveK⟩ | d5 | d6
  · exact Or.inl d1
  · exact Or.inr (Or.inl d2)
  · exact Or.inr (Or.inr (Or.inl d3))
  · have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic :=
      minimum.1.2.isAcyclic.anti hInTree
    have hForestsBefore : ∀ m < a, (BranchGraph W (r.stateAt m)).IsAcyclic :=
      fun m hm => hForestA.anti (branch_graph_mono W run.2 hm.le)
    by_cases hCountsA : ProbeMessageInvariant W.toLinks (r.stateAt a)
    · -- Even if `ProbeMessageInvariant` held at `a`, `evK` + `headK` + `liveK` directly gives `False`
      -- via `searching_initiate_preserves_iff_no_owned_slot` + `test_slot_owner_invariant`!
      exfalso
      have postK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, evK]
      have hAfter : ProbeMessageInvariant W.toLinks u := by
        rw [← postK, hka]; exact hCountsA
      have hBefore := (hEarlier k (by omega)).boundary.counts
      cases hTestK : (r.stateAt k (.inl i)).testing with
      | none => exact liveK hTestK
      | some q =>
        have hOwner : W.toLinks.source q = i := test_slot_owner_invariant.stateAt run k i q hTestK
        exact (searching_initiate_preserves_iff_no_owned_slot W.toLinks run evK headK hBefore).1
          hAfter q hOwner hTestK
    · rcases extended_boundary_counts_failure_classified run distinct onePort hForestsBefore hEarlier hCountsA with
        hDrop | hUpper | hEpoch
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hDrop))))
      · exact Or.inl hUpper
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hEpoch))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d6))))

end DistributedAlgorithms.GHS.Protocol

