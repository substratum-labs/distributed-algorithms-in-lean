import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryMaster
import DistributedAlgorithms.IOA.AsyncGHSInstalledLogicalCoreMatch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ b < a, WaveBoundaryCertificate W r b`, `upper` at `a`, and acyclic
`BranchGraph W (r.stateAt a)`, any `Initiate` service at `j < a` at process `i`
with `(r.stateAt j (.inl i)).status e = .branch` (`W.source e = i`) already has
`(CompletedJoinGraph W r j).Adj i (W.target e)`. -/
theorem wave_boundary_forward_uses_completed_link
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j i e p l f mode u tail}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hja : j < a)
    (hSrc : W.source e = i)
    (evJ : r.events.get? j = some (.internal i (), u))
    (headJ : (r.stateAt j (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hBranch : (r.stateAt j (.inl i)).status e = .branch) :
    (CompletedJoinGraph W r j).Adj i (W.target e) := by
  by_contra hNotAdj
  have hEarlierBnd : ∀ b < a, BoundaryCertificate W r b := fun b hb => (hEarlier b hb).ext.boundary
  have staged : ∀ b < a, ∀ q tag action state, r.events.get? b = some (action, state) →
      (q, Packet.connect tag) ∉ (r.stateAt b (.inl (W.source q))).outbox →
      (q, Packet.connect tag) ∈ (state (.inl (W.source q))).outbox →
      ¬ (CompletedJoinGraph W r b).Adj (W.source q) (W.target q) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source q) (W.target q) ∧
        tag = completedLevels W r b (W.source q) :=
    fun b hb q tag action state ev abs que fr =>
      (hEarlierBnd b hb).staging q tag ⟨action, state, ev, abs, que, fr⟩
  have hJoined : ∀ m < a, ∀ q, JoinCompletedAt W.toLinks r q m →
      ¬ (CompletedJoinGraph W r m).Adj (W.source q) (W.target q) →
      CompletedJoinCertificate W r m q :=
    completed_join_certificates_of_certified_connect_staging run distinct onePort
      (fun b hb => (hEarlierBnd b hb).upper) forestA
      (fun b hb => (hEarlierBnd b hb).completedInitiate) staged
  -- Extract an earlier physical `send e packet` (`BranchControl packet`) at `c < j`.
  obtain ⟨c, hcj, pkt, v, hCtrl, hSendC⟩ :=
    forward_initiate_has_earlier_control run evJ hBranch
  have hca : c < a := hcj.trans hja
  -- `pkt` cannot be `.initiate` (else Component 2 at `c < a` would already give `Adj` at `j`).
  cases pkt with
  | initiate l' f' m' =>
    have hAdjC : (CompletedJoinGraph W r c).Adj (W.source e) (W.target e) :=
      (hEarlierBnd c hca).completedInitiate e l' f' m' v hSendC
    have hAdjJ : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) :=
      completed_join_graph_mono W hcj.le hAdjC
    rw [hSrc] at hAdjJ
    exact hNotAdj hAdjJ
  | test _ _ | accept | reject | report _ | changeRoot =>
    cases hCtrl
  | connect tag =>
    have hNotAdjE : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) := by
      rwa [hSrc]
    have hNotAdjC : ¬ (CompletedJoinGraph W r c).Adj (W.source e) (W.target e) :=
      fun hAdj => hNotAdjE (completed_join_graph_mono W hcj.le hAdj)
    obtain ⟨hMinC, hTagEqC⟩ := physical_connect_certified_from_earlier_staging run distinct
      hSendC hNotAdjC
      (fun m hm label act st ev abs que fr => staged m (hm.trans hca) e label act st ev abs que fr)
      (fun m hm q hjc hfr => hJoined m (hm.trans hca) q hjc hfr)
    have hLevC : tag = (r.stateAt c (.inl (W.source e))).level :=
      sent_connect_advertises_level run hSendC
    have hSameC : (r.stateAt c (.inl (W.source e))).level = completedLevels W r c (W.source e) :=
      hLevC.symm.trans hTagEqC
    have hRankJ : completedLevels W r j (W.source e) = tag :=
      (pending_connect_retains_certified_exit_and_tag run hSendC hcj.le distinct hMinC hSameC
        hNotAdjE (fun m _ hmj q hjc hfr => hJoined m (hmj.trans hja) q hjc hfr)).2
    -- `level` is nondecreasing on `[c, j]` via `StrictInitiateWave`.
    have hMonoCJ : ∀ d, c + d ≤ j →
        (r.stateAt c (.inl i)).level ≤ (r.stateAt (c + d) (.inl i)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih =>
        intro hd
        have hStep := strict_initiate_wave_no_level_drop run (hEarlier (c + d) (by omega)).wave i
        exact (ih (by omega)).trans hStep
    have hTagLeJ : tag ≤ (r.stateAt j (.inl i)).level := by
      have h1 := hMonoCJ (j - c) (by omega)
      have hSub : c + (j - c) = j := by omega
      rw [hSub] at h1
      rw [hLevC, hSrc]
      exact h1
    -- Strict level increase on `Initiate` installation at `j`.
    have hStrictJ : (r.stateAt j (.inl i)).level < l :=
      strict_initiate_wave_strict_install run (hEarlier j hja).wave headJ
    have hPostLev : (r.stateAt (j + 1) (.inl i)).level = l := by
      have hPost : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
      rw [hPost, service_head_effect run.2 evJ headJ]
      exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hUpperJ1 : (r.stateAt (j + 1) (.inl i)).level ≤ completedLevels W r (j + 1) i := by
      by_cases hj1 : j + 1 < a
      · exact (hEarlierBnd (j + 1) hj1).upper i
      · have heq : j + 1 = a := by omega
        rw [heq]; exact hUpperA i
    have hGraphEq : CompletedJoinGraph W r (j + 1) = CompletedJoinGraph W r j :=
      completed_graph_unchanged_at_initiate_installation evJ headJ
    have hRankEq : completedLevels W r (j + 1) i = completedLevels W r j i :=
      congrFun (completedLevels_at_unchanged_graph W hGraphEq) i
    rw [hSrc] at hRankJ
    omega

/-- Under `∀ b < a, WaveBoundaryCertificate W r b`, `upper` at `a`, and acyclic
`BranchGraph W (r.stateAt a)`, Component 2 (`completedInitiate`) CANNOT fail at `a`:
every physical `send e (.initiate l f mode)` at `a` already uses a completed link
in `CompletedJoinGraph W r a`. -/
theorem wave_boundary_completed_initiate_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a e l f mode t}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hSent : r.events.get? a = some (.send e (.initiate l f mode), t)) :
    (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) := by
  obtain ⟨j, hja, u, p, pkt, tail, evJ, headJ, hOrig⟩ := sent_initiate_has_origin run hSent
  cases hOrig with
  | forward _ hBranch _ =>
    have hAdjJ := wave_boundary_forward_uses_completed_link run distinct onePort
      hEarlier hUpperA forestA hja rfl evJ headJ hBranch
    exact completed_join_graph_mono W hja.le hAdjJ
  | absorb hLower _ =>
    rename_i k_c _
    refine Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, j, hja, k_c, ?_⟩
    simpa only [W.target_reverse, W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source e) e k_c j from ⟨u, tail, evJ, headJ, Or.inl hLower⟩)
  | announce _ hMarked =>
    rename_i k_c _
    refine Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, j, hja, k_c, ?_⟩
    simpa only [W.target_reverse, W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source e) e k_c j from ⟨u, tail, evJ, headJ, Or.inr hMarked⟩)

/-- Upgrades `first_wave_boundary_failure` by unconditionally
eliminating Component 2 (`completedInitiate`) via
`wave_boundary_completed_initiate_impossible`, leaving 6 lossless, genuinely
refutable arms (Components 1, 3, 4, 5, 6, 7). -/
theorem first_wave_boundary_failure_v2 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      -- Component 1 (`upper`, lossless)
      ((∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
       -- Component 3 (`staging`, lossless)
       (∃ e tag, FreshConnectStaging W r e tag a ∧
          ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
            tag = completedLevels W r a (W.source e))) ∨
       -- Component 4 (`counts`, 2-way searching epoch — drop & `l = l_s` eliminated)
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
            (l_s < completedLevels W r s i ∨
             ∃ j e, s < j ∧ j < k ∧
               JoinCompletedAt W.toLinks r e j ∧
               ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
               completedLevels W r j i = l_s ∧
               l_s < completedLevels W r (j + 1) i ∧
               ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
                (CompletedJoinGraph W r j).Reachable (W.target e) i))) ∨
       -- Component 5 (`origins`, cut-side replacement parent — drop eliminated)
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
          let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
            ∃ q, W.source q = i ∧ q ≠ debit.port ∧
              ∃ replacement : ParentInstallation W.toLinks r a q,
                cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                  epoch.requestSend < replacement.installation)) ∨
       -- Component 6 (`quietWave`, positive-incoming `WinningParentReportAt` arm)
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
       -- Component 7 (`StrictInitiateWave`, newly staged `InitiateOrigin` violation at `k + 1 = a`)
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
  obtain ⟨a, haPos, haLe, hEarlier, hInTree, hCases⟩ :=
    first_wave_boundary_failure run minimum distinct onePort fails
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  by_cases hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x
  · rcases hCases with h1 | ⟨e, l, f, mode, t, hSent, hNotAdj⟩ | h3 | h4 | h5 | h6 | h7
    · exact Or.inl h1
    · exact (hNotAdj (wave_boundary_completed_initiate_impossible run distinct onePort
        hEarlier hUpperA hForestA hSent)).elim
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))
  · push Not at hUpperA
    exact Or.inl hUpperA


end DistributedAlgorithms.GHS.Protocol

