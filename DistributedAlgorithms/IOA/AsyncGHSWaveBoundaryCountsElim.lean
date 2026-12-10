import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryTriggerMaster
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryOriginsEarly

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Unconditional refutation of Component 4 (`counts`) of `WaveBoundaryCertificate`
under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and acyclic
`BranchGraph W (r.stateAt a)`: a searching node `i` at positive level `l_s` cannot
install a new `Initiate` at `k` (`k + 1 = a`), because earlier GHS + earlier GHS give an
earlier `Connect l_s` send in `(l_s, some f_s)` before `k`, earlier GHS traces it to a
`WinningParentReportAt` at `k_w < k` in `(l_s, some f_s)`, and earlier GHS excludes
`i` being `.searching` in `(l_s, some f_s)` at `k ≥ k_w`. -/
theorem wave_boundary_counts_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k s l f l_s f_s : Nat} {i : Node} {p p_s : Port} {u t_s : Config Node Port}
    {tail tail_s : List (Port × Packet)}
    (hka : k + 1 = a) (hsLt : s < k) (hlPos : 0 < l_s)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hEvK : r.events.get? k = some (.internal i (), u))
    (hHdK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail)
    (hEvS : r.events.get? s = some (.internal i (), t_s))
    (hHdS : (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s)
    (hNoInstSK : NoInstallation r i (s + 1) k)
    (hLevK : (r.stateAt k (.inl i)).level = l_s)
    (hSearchK : (r.stateAt k (.inl i)).phase = .searching) : False := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDouble : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRPar : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFresh : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hPostS : r.stateAt (s + 1) = t_s := by simp only [Path.stateAt, hEvS]
  have hCoreS1 : (r.stateAt (s + 1) (.inl i)).core = some f_s := by
    rw [hPostS, service_head_effect run.2 hEvS hHdS]
    exact dispatch_initiate_stores_core _ _ _ _ _ _ _
  have hCoreK : (r.stateAt k (.inl i)).core = some f_s :=
    (metadata_preserved_without_installation run (by omega : s + 1 ≤ k) hNoInstSK).1.trans hCoreS1
  obtain ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLtMin, hSrcMin, hSendC, hCoreC⟩ :=
    wave_boundary_fragment_exit_at_connect run distinct onePort (le_refl a) (by omega : k < a) hlPos
      hEarlier forestA hNoDouble hCRPar hFresh hLevK hCoreK hEvK hHdK
  obtain ⟨k_w, hkwLt, x_w, hWinW, hLevW, hCoreW⟩ :=
    wave_boundary_connect_has_earlier_winning_report run (le_refl a) (by omega : s_c < a) hlPos
      hEarlier hCRPar hSendC (by rwa [hSrcMin])
  exact wave_boundary_winning_report_excludes_searching run distinct onePort (le_refl a)
    (by omega : k_w < a) hlPos hEarlier forestA hNoDouble hCRPar hFresh hWinW hLevW hCoreW
    (by omega : k_w ≤ k) (by omega : k < a) hLevK hCoreK hSearchK

/-- Upgraded wave-boundary failure classification (`first_wave_boundary_failure_v5`):
eliminates Component 4 (`counts`) unconditionally via `wave_boundary_counts_impossible`,
leaving only 4 lossless arms: Component 3 (`staging`), Component 5 (`origins` Case 2),
Component 6 (`quietWave`), and Component 7 (`StrictInitiateWave`). -/
theorem first_wave_boundary_failure_v5 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ e' tag', FreshConnectStaging W r e' tag' a ∧
          WinningConnectAt W r e' a ∧
          (r.stateAt a (.inl (W.source e'))).level = tag' ∧
          (tag' < completedLevels W r a (W.source e') ∨
            ((r.stateAt a (.inl (W.source e'))).status e' = .basic ∧
              ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target e') ∧
              (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e') (W.source q) ∧
                ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target q) ∧
                W.weight q < W.weight e') ∧
              ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
                (candidateWeight (r.stateAt a (.inl (W.source e'))).bestWeight ≤
                  candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
                  ChangeRootWeightObstruction W.toLinks r a a) ∧
                ((CompletedJoinGraph W r a).Reachable (W.source e') root ∨
                  ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
                      (W.source p) (W.target p) ∧
                    (((CompletedJoinGraph W r a).Reachable (W.source e') (W.source p) ∧
                        ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                        W.weight p < W.weight e') ∨
                     ((CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                        ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p))))))) ∨
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
          let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
            ∃ q, W.source q = i ∧ q ≠ debit.port ∧
              ∃ replacement : ParentInstallation W.toLinks r a q,
                cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                epoch.requestSend < replacement.installation) ∨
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
                  (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root)) ∨
       (∃ k, k + 1 = a ∧ ∃ i t p m tail,
          r.events.get? k = some (.internal i (), t) ∧
          (r.stateAt k (.inl i)).inbox = (p, m) :: tail ∧
          ∃ e l f mode,
            W.source e = i ∧
            InitiateOrigin (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode ∧
            (e, Packet.initiate l f mode) ∈ (r.stateAt a (.inl i)).outbox ∧
            (l ≤ (r.stateAt a (.inl (W.target e))).level ∨
              (∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') ∨
              (∃ e' l' f' m', e' ≠ e ∧ W.target e' = W.target e ∧
                Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt a) e')))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hSubT, hArms⟩ :=
    first_wave_boundary_failure_v4 run minimum distinct onePort fails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hSubT
  refine ⟨a, haPos, haLe, hEarlier, hSubT, ?_⟩
  rcases hArms with hC3 | hC4 | hC5 | hC6 | hC7
  · exact Or.inl hC3
  · exfalso
    obtain ⟨k, hka, i, p, l, f, u, tail, hEvK, hHdK,
      s, hsLt, t_s, p_s, l_s, f_s, tail_s, hlPos, hEvS, hHdS, hNoInstSK, hLevWin, hSearchWin, _⟩ := hC4
    exact wave_boundary_counts_impossible run distinct onePort hka hsLt hlPos hEarlier forestA
      hEvK hHdK hEvS hHdS hNoInstSK (hLevWin k hsLt (le_refl k)) (hSearchWin k hsLt (le_refl k)).2
  · exact Or.inr (Or.inl hC5)
  · exact Or.inr (Or.inr (Or.inl hC6))
  · exact Or.inr (Or.inr (Or.inr hC7))


end DistributedAlgorithms.GHS.Protocol

