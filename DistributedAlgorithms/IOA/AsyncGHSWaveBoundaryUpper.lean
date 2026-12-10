import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryCompletedInitiate
import DistributedAlgorithms.IOA.AsyncGHSUpperFailureInstallation
import DistributedAlgorithms.IOA.AsyncGHSHighInitiateAnnouncement
import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag
import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `0 < a`, `∀ b < a, WaveBoundaryCertificate W r b`, and acyclic
`BranchGraph W (r.stateAt a)`, Component 1 (`upper`) CANNOT fail at `a`:
every process `i` satisfies `(r.stateAt a (.inl i)).level ≤ completedLevels W r a i`. -/
theorem wave_boundary_upper_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a} (haPos : 0 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) (i : Node) :
    (r.stateAt a (.inl i)).level ≤ completedLevels W r a i := by
  by_contra hNotLe
  have hExcess : completedLevels W r a i < (r.stateAt a (.inl i)).level := Nat.lt_of_not_ge hNotLe
  obtain ⟨k, hka⟩ := Nat.exists_eq_add_of_le haPos
  have hk1 : k + 1 = a := by omega
  have hkaLt : k < a := by omega
  rw [← hk1] at hExcess
  -- Step 1: Extract the high `Initiate` installation at `k` (`k + 1 = a`).
  obtain ⟨p, l, f, m, tail, t, _evK, headK, _postLev, highK, _graphEq⟩ :=
    next_rank_upper_failure_has_high_initiate run
      ((hEarlier k hkaLt).ext.boundary.upper i) hExcess
  -- Step 2: Reduce to reciprocal retained-rank announcement on `e := W.reverse p`.
  have hForestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 (by omega))
  have hEarlierBndK : ∀ z < k, BoundaryCertificate W r z :=
    fun z hz => (hEarlier z (hz.trans hkaLt)).ext.boundary
  obtain ⟨_hf, _hm, h, j, s, d, hhj, hjs, hsd, hdk,
      hFirst, hFresh, _hAnn, _hNoInst, _hWireMatch,
      tag, a_c, b_c, state_j, rx, tx, inboxLabels, rest,
      hacbc, hbcj, _evJ, _headJ, _hLabels, hSendAc, _hRecvBc,
      _hMatchC, hLowerRank, _hlEq, _hConst⟩ :=
    high_initiate_has_reciprocal_retained_rank run distinct onePort headK hForestK hEarlierBndK highK
  set e : Port := W.reverse p
  -- Step 3: Locate staging of `(W.reverse e, .connect tag)` at `q_stage ≤ h`.
  have hja : j < a := by omega
  have hForestJ : (BranchGraph W (r.stateAt j)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hja.le)
  have hEarlierBndJ : ∀ z < j, BoundaryCertificate W r z :=
    fun z hz => (hEarlier z (hz.trans hja)).ext.boundary
  obtain ⟨q_stage, hqh, hStaged, _hRankTgt⟩ :=
    reciprocal_send_tag_at_first_completion run distinct onePort hSendAc (hacbc.trans hbcj)
      hFirst hhj hFresh hForestJ hEarlierBndJ
  obtain ⟨actQ, stQ, evQ, hAbsQ, hQueQ, _hFreshQ⟩ := hStaged
  -- Step 4: `(W.reverse e)` must be `.basic` at `q_stage`.
  have hha : h < a := by omega
  have hForestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hha.le)
  have hLinkedH : InitiatesUseCompletedLinks W r h :=
    fun z hz p' l' f' mode' t' sent' => (hEarlier z (hz.trans hha)).ext.boundary.completedInitiate p' l' f' mode' t' sent'
  have hNotBranch : (r.stateAt q_stage (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .branch :=
    connect_generation_requires_unselected run evQ hAbsQ hQueQ
  have hNotRej : (r.stateAt q_stage (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .rejected := by
    have hRej := (first_completed_edge_cannot_have_prior_rejection W run distinct hqh
      hFirst hFresh hForestH hLinkedH).2
    rw [W.source_reverse]
    exact hRej
  have hBasic : (r.stateAt q_stage (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
    cases hSt : (r.stateAt q_stage (.inl (W.source (W.reverse e)))).status (W.reverse e) with
    | basic => rfl
    | branch => exact (hNotBranch hSt).elim
    | rejected => exact (hNotRej hSt).elim
  -- Step 5: Apply `staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave` at `n := h`.
  have hCountsQ : ∀ z ≤ q_stage, ProbeMessageInvariant W.toLinks (r.stateAt z) :=
    fun z hz => (hEarlier z (by omega)).ext.boundary.counts
  have hQuietQ : ∀ z < q_stage, QuietSettledWaveAt r z :=
    fun z hz => (hEarlier z (by omega)).ext.quietWave
  rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqh
      evQ hAbsQ hQueQ hBasic hCountsQ hQuietQ with
    hTagLe | ⟨_jEx, _hjEx, _x, d_drop, _hdGe, hdLt, hDrop⟩
  · -- Step 6: Contradict `upper` at `h < a`.
    have hTagLeSrc : tag ≤ (r.stateAt h (.inl (W.source e))).level := by
      rw [W.target_reverse] at hTagLe
      exact hTagLe
    have hUpperH : (r.stateAt h (.inl (W.source e))).level ≤ completedLevels W r h (W.source e) :=
      (hEarlier h hha).ext.boundary.upper (W.source e)
    omega
  · -- Drop arm strictly before `h < a` contradicts `StrictInitiateWave`.
    have hNoDrop := strict_initiate_wave_no_level_drop run (hEarlier d_drop (by omega)).wave
      (W.target (W.reverse e))
    omega

/-- Upgrades `first_wave_boundary_failure_v2` by unconditionally
eliminating Component 1 (`upper`) via `wave_boundary_upper_impossible`, leaving
ONLY 5 lossless, genuinely refutable arms (Components 3, 4, 5, 6, 7). -/
theorem first_wave_boundary_failure_v3 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      -- Component 3 (`staging`, lossless)
      ((∃ e tag, FreshConnectStaging W r e tag a ∧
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
    first_wave_boundary_failure_v2 run minimum distinct onePort fails
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with ⟨i, hExcess⟩ | h3 | h4 | h5 | h6 | h7
  · exact absurd hExcess (Nat.not_lt.mpr (wave_boundary_upper_impossible run distinct onePort haPos hEarlier hForestA i))
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h7)))


end DistributedAlgorithms.GHS.Protocol

