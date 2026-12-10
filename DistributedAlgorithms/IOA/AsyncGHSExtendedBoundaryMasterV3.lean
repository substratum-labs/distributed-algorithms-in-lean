import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryMaster
import DistributedAlgorithms.IOA.AsyncGHSZeroIncomingChainObstruction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `first_extended_boundary_failure_v2` by wiring
`nonquiet_zero_incoming_settled_chain_has_two_root_initiates` into
Component 6 (`QuietSettledWaveAt r a`): in the `abs.incomingLevel = 0` arm of
Component 6, the non-quiet `.settled` installation forces TWO strictly ordered
physical `Initiate` sends `k0 < k1 < obs ≤ a` on `root` itself (with `k0`
serviced at `m ∈ [abs.connectSend, obs)` while `W.target root` is coreless,
followed by `(root, .initiate l f .settled)` at `k1`). -/
theorem first_extended_boundary_failure_v3 [Fintype Node]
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
             ((abs.incomingLevel = 0 ∧
               ∃ obs m k0 k1 l' f' mode' v0 v1,
                 abs.connectSend ≤ m ∧ m < obs ∧ obs ≤ a ∧
                 k0 < k1 ∧ k1 < obs ∧
                 (r.stateAt m (.inl (W.target root))).core = none ∧
                 r.events.get? k0 = some (.send root (.initiate l' f' mode'), v0) ∧
                 r.events.get? k1 = some (.send root (.initiate l f .settled), v1)) ∨
              (0 < abs.incomingLevel ∧
               ∃ j_c < abs.connectSend,
                 (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
                 ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
                 ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                   (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hInTree, hCases⟩ :=
    first_extended_boundary_failure_v2 run minimum distinct onePort fails
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with d1 | d2 | d3 | d4 | d5 |
      ⟨i, p, l, f, u, tail, evA, headA, hSearch, hNonQuiet, _, _, _, _, _, _⟩
  · exact Or.inl d1
  · exact Or.inr (Or.inl d2)
  · exact Or.inr (Or.inr (Or.inl d3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl d4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d5))))
  · have hLinkedA : InitiatesUseCompletedLinks W r a :=
      fun m hm p' l' f' mode' t' sent' => (hEarlier m hm).boundary.completedInitiate p' l' f' mode' t' sent'
    obtain ⟨hpSrc, sendAt, d, hsd, hda, chain, _, _⟩ :=
      settled_installation_has_chain run evA headA
    obtain ⟨root, stage, abs, hStageLt, hZeroFn⟩ :=
      nonquiet_zero_incoming_settled_chain_has_two_root_initiates run onePort
        evA headA hpSrc (Nat.lt_trans hsd hda) chain hLinkedA hNonQuiet
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, p, l, f, u, tail, evA, headA, hSearch, hNonQuiet, root, stage, hStageLt, abs, ?_⟩))))
    rcases settled_absorption_zero_or_winning_component run abs with ⟨hZero, _⟩ | hPos
    · exact Or.inl ⟨hZero, hZeroFn hZero⟩
    · exact Or.inr hPos

end DistributedAlgorithms.GHS.Protocol

