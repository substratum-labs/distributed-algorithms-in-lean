import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryMasterV5
import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryPremature
import DistributedAlgorithms.IOA.AsyncGHSFirstDropQuietWave

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `first_extended_boundary_failure_v5` by wiring BOTH:
1. `extended_boundary_premature_initiate_classified` into Component 2
   (`completedInitiate`), eliminating all `JoinLevelObstruction`-sourced
   `SettledAbsorption` bailouts from Component 2, and
2. `first_level_drop_direct_fitting_overlap_of_quiet_settled_wave`
   across ALL installed-level drop arms of Components 1, 2, 4, and 5, unifying
   them into a single top-level direct `FirstCoreOverlap` disjunct (bypassing
   over-high descent). -/
theorem first_extended_boundary_failure_v6 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ ExtendedBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, ExtendedBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      -- Arm 0: unified direct first-drop fitting overlap (from Components 1, 2, 4, 5)
      ((∃ high low h, h < a ∧
          ∃ overlap : FirstCoreOverlap W r high low h,
            ∃ fitted : CertifiedOverlapConnect W r overlap.port overlap.service,
              CompletedRankOrigin W r overlap.port overlap.service (fitted.tag + 1) ∨
              (∃ tag u tail f,
                r.events.get? overlap.service = some (.internal (W.target overlap.port) (), u) ∧
                (r.stateAt overlap.service (.inl (W.target overlap.port))).inbox =
                  (W.reverse overlap.port, .connect tag) :: tail ∧
                (r.stateAt overlap.service (.inl (W.target overlap.port))).phase = .searching ∧
                (r.stateAt overlap.service (.inl (W.target overlap.port))).core = some f ∧
                tag < (r.stateAt overlap.service (.inl (W.target overlap.port))).level) ∨
              (∃ l f, Nonempty (SettledAbsorption W.toLinks r (W.reverse overlap.port) overlap.service l f))) ∨
       -- Arm 1: Component 1/2 bounded off-core reciprocal completed-rank-rise join
       (∃ root h j b, h < j ∧ j < b ∧ b + 1 < a ∧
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
       -- Arm 2: Component 2 non-drop residuals (low-tag Connect, direct SettledAbsorption, off-core SearchingWaveRoot)
       ((∃ b < a, ∃ q0 tag u' tail',
          r.events.get? b = some (.internal (W.source q0) (), u') ∧
          (r.stateAt b (.inl (W.source q0))).inbox = (q0, .connect tag) :: tail' ∧
          tag < (r.stateAt b (.inl (W.source q0))).level) ∨
        (∃ l f root absorbed, absorbed < a ∧ Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
        (∃ l f m, m < a ∧ ∃ root stage, ∃ r0 < stage, stage < m ∧ W.weight root ≠ f ∧
          JoinCompletedAt W.toLinks r root r0 ∧
          ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
          ∃ last, stage < last ∧ last < m ∧
            SearchingWaveRoot W r root stage l f last ∧
            completedLevels W r (r0 + 1) (W.source root) < completedLevels W r m (W.source root))) ∨
       -- Arm 3: Component 3 (FreshConnectStaging)
       (∃ e tag, FreshConnectStaging W r e tag a ∧
         ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
           tag = completedLevels W r a (W.source e))) ∨
       -- Arm 4: Component 4 (counts — 3-way latest searching epoch, zero drop / zero SettledAbsorption)
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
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
       -- Arm 5: Component 5 (origins — cut-side replacement parent, zero drop / zero SettledAbsorption)
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
         let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
         ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
           ∃ q, W.source q = i ∧ q ≠ debit.port ∧
             ∃ replacement : ParentInstallation W.toLinks r a q,
               cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
               ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                 epoch.requestSend < replacement.installation)) ∨
       -- Arm 6: Component 6 (QuietSettledWaveAt — positive-incoming WinningParentReportAt arm only)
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
    first_extended_boundary_failure_v5 run minimum distinct onePort fails
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
  have hDropLift : ∀ z < a, ∀ x,
      (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level →
      ∃ high low h, h < a ∧
        ∃ overlap : FirstCoreOverlap W r high low h,
          ∃ fitted : CertifiedOverlapConnect W r overlap.port overlap.service,
            CompletedRankOrigin W r overlap.port overlap.service (fitted.tag + 1) ∨
            (∃ tag u tail f,
              r.events.get? overlap.service = some (.internal (W.target overlap.port) (), u) ∧
              (r.stateAt overlap.service (.inl (W.target overlap.port))).inbox =
                (W.reverse overlap.port, .connect tag) :: tail ∧
              (r.stateAt overlap.service (.inl (W.target overlap.port))).phase = .searching ∧
              (r.stateAt overlap.service (.inl (W.target overlap.port))).core = some f ∧
              tag < (r.stateAt overlap.service (.inl (W.target overlap.port))).level) ∨
            (∃ l f, Nonempty (SettledAbsorption W.toLinks r (W.reverse overlap.port) overlap.service l f)) :=
    fun z hz x hDec =>
      first_level_drop_direct_fitting_overlap_of_quiet_settled_wave run distinct onePort hEarlier hForestA hz hDec
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with (⟨z, hza, x, hDrop⟩ | hOffCore1) |
      ⟨p, l, f, mode, t, hSent, hUncomp⟩ | d3 |
      (⟨k, hkEq, i, hDrop⟩ | hCounts) |
      ⟨i, ⟨h, hha, v, hDrop⟩ | hOrig⟩ | d6
  · exact Or.inl (hDropLift z hza x hDrop)
  · exact Or.inr (Or.inl hOffCore1)
  · rcases extended_boundary_premature_initiate_classified run haPos minimum distinct onePort
        hEarlier hInTree hSent hUncomp with
      ⟨z, hza, x, hDrop⟩ | hOffCore2 | hLow | ⟨root, absorbed, hAbsLt, hAbs⟩ | ⟨m, hma, rest⟩
    · exact Or.inl (hDropLift z hza x hDrop)
    · exact Or.inr (Or.inl hOffCore2)
    · exact Or.inr (Or.inr (Or.inl (Or.inl hLow)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨l, f, root, absorbed, hAbsLt, hAbs⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨l, f, m, hma, rest⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl d3)))
  · exact Or.inl (hDropLift k (by omega) i hDrop)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCounts))))
  · exact Or.inl (hDropLift h hha v hDrop)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hOrig⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d6)))))


end DistributedAlgorithms.GHS.Protocol

