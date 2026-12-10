import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStagingReduction
import DistributedAlgorithms.IOA.AsyncGHSSuccessorParentChronology
import DistributedAlgorithms.IOA.AsyncGHSReplyStagingOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- For an execution `run` with distinct edge weights (`distinct`) and unique
oriented ports (`onePort`), under `∀ b < a, WaveBoundaryCertificate W r b` and
acyclic `BranchGraph W (r.stateAt a)`, given `debit : ReportDebitOccurrence W.toLinks r i a`,
`epoch : DebitRequestEpoch debit`, `a0 < epoch.requestSend` with
`CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level`, and
`replacement : ParentInstallation W.toLinks r a q` (`W.source q = i`),
`replacement.installation < a0` is impossible (`False`). -/
theorem wave_boundary_origins_early_replacement_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (debit : ReportDebitOccurrence W.toLinks r i a)
    (epoch : DebitRequestEpoch debit)
    {a0} (ha0Lt : a0 < epoch.requestSend)
    (hAnnA0 : CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level)
    {q} (hqSrc : W.source q = i)
    (replacement : ParentInstallation W.toLinks r a q)
    (hRepLtA0 : replacement.installation < a0) : False := by
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 ≤ a →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
    intro m1 m2 x h12 h2a
    have hInd : ∀ d, m1 + d ≤ a → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun z hz => (hEarlier z hz).ext.boundary.completedInitiate
  have hReqLtA : epoch.requestSend < a :=
    epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
      (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
  have hInstLtA : epoch.installation < a :=
    epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)
  have ha0LtA : a0 < a := ha0Lt.trans hReqLtA
  have hRepLtA : replacement.installation < a := replacement.installedBeforeObservation
  have hEraseDeb := (inbox_occurrences_erase W.toLinks run i a).symm
  rw [debit.head, List.map_cons] at hEraseDeb
  have hSrcDebit : W.source debit.port = i :=
    (inbox_packet_has_receive run a (hEraseDeb ▸ List.mem_cons_self ..)).1
  -- `replacement.epoch` keeps `level` constant on `[replacement.installation + 1, a]`.
  have hNoInstRep : NoInstallation r i (replacement.installation + 1) a := by
    rw [← hqSrc]; exact replacement.epoch
  have hLevConstRep : ∀ m, replacement.installation + 1 ≤ m → m ≤ a →
      (r.stateAt m (.inl i)).level = (r.stateAt a (.inl i)).level := by
    intro m hmLo hmHi
    have hInd : ∀ d, m + d ≤ a → (r.stateAt (m + d) (.inl i)).level = (r.stateAt m (.inl i)).level := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hStepEq : (r.stateAt (m + d + 1) (.inl i)).level = (r.stateAt (m + d) (.inl i)).level := by
          cases hEv : r.events.get? (m + d) with
          | none => simp [Path.stateAt, hEv]
          | some next =>
            obtain ⟨act, u⟩ := next
            have hPost : r.stateAt (m + d + 1) = u := by simp only [Path.stateAt, hEv]
            rw [hPost]
            have hP := (run.2 (m + d) act u hEv).2 (.inl i)
            unfold Participates at hP
            split at hP
            · rw [← hP]
            · rcases local_level_cases hP
                  (sleeping_core_invariant.stateAt run (m + d) i)
                  (coreless_level_invariant.stateAt run (m + d) i) with
                hEq | ⟨p_in, c_in, m_in, tl_in, rfl, hHd⟩
              · exact hEq
              · exact (hNoInstRep (m + d) (by omega) (by omega) u p_in _ c_in m_in tl_in hEv hHd).elim
        exact hStepEq.trans (ih (by omega))
    have hRes := hInd (a - m) (by omega)
    have hSub : m + (a - m) = a := by omega
    rw [hSub] at hRes
    exact hRes.symm
  -- From `hAnnA0`, extract `(debit.port, .connect k_0)` at `a0` and derive `hSuccessor`.
  obtain ⟨k_0, tail0, after0, evA0, headA0, _hMarked0, hLeK0, hEpochLev0⟩ := hAnnA0
  have hWakeLev0 : (wake (W.incident (W.source debit.port)) W.weight
      {r.stateAt a0 (.inl (W.source debit.port)) with inbox := tail0}).level =
      (r.stateAt a0 (.inl (W.source debit.port))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run a0 (W.source debit.port)
        (sleeping_core_invariant.stateAt run a0 (W.source debit.port) hAsl))
  rw [hWakeLev0] at hLeK0 hEpochLev0
  have hLevA0EqA : (r.stateAt a0 (.inl i)).level = (r.stateAt a (.inl i)).level :=
    hLevConstRep a0 (Nat.succ_le_of_lt hRepLtA0) ha0LtA.le
  have hLevReqEqA : (r.stateAt epoch.requestSend (.inl i)).level = (r.stateAt a (.inl i)).level :=
    hLevConstRep epoch.requestSend (by omega) hReqLtA.le
  have hLevA0Src : (r.stateAt a0 (.inl (W.source debit.port))).level =
      (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level := by
    rw [hSrcDebit]; exact hLevA0EqA.trans hLevReqEqA.symm
  have hSuccessor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1 :=
    hEpochLev0.trans (congrArg (· + 1) hLevA0Src)
  -- Apply `successor_debit_has_parent_cut_and_chronology`.
  obtain ⟨a0', ha0'Lt, hAnnA0', b, hbLt, l, f, mode, vB, hSendB,
      d, j, tJ, tailJ, _hbd, _hdd, _hdj, evJ, headJ,
      q', hq'Src, _hq'Ne, rep', hjLtRep', _hTiming', _hCutAdj, _hCutNotReach⟩ :=
    debit.successor_debit_has_parent_cut_and_chronology W run distinct onePort epoch forestA hLinkedA hSuccessor
  -- Both `replacement` and `rep'` are the last installation at `i` before `a`, so `rep'.installation = replacement.installation`.
  have hRepEq : rep'.installation = replacement.installation := by
    have h1 : ¬ replacement.installation < rep'.installation := by
      intro hLt
      obtain ⟨u', l', f', m', tl', ev', hd'⟩ := rep'.actual
      rw [hq'Src] at ev' hd'
      exact hNoInstRep rep'.installation (Nat.succ_le_of_lt hLt) rep'.installedBeforeObservation
        u' q' l' f' m' tl' ev' hd'
    have h2 : ¬ rep'.installation < replacement.installation := by
      intro hLt
      obtain ⟨u', l', f', m', tl', ev', hd'⟩ := replacement.actual
      rw [hqSrc] at ev' hd'
      have hNoInstRep' : NoInstallation r i (rep'.installation + 1) a := by
        rw [← hq'Src]; exact rep'.epoch
      exact hNoInstRep' replacement.installation (Nat.succ_le_of_lt hLt) hRepLtA
        u' q l' f' m' tl' ev' hd'
    omega
  have hjLtRep : j < replacement.installation := hRepEq ▸ hjLtRep'
  -- `l = level(j + 1, i) ≤ level(replacement.installation, i) < level(a, i)`.
  have hPostJ : (r.stateAt (j + 1) (.inl i)).level = l := by
    have hP : r.stateAt (j + 1) = tJ := by simp only [Path.stateAt, evJ]
    rw [hP, service_head_effect run.2 evJ headJ]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have hLleRep : l ≤ (r.stateAt replacement.installation (.inl i)).level := by
    rw [← hPostJ]
    exact hMono i (Nat.succ_le_of_lt hjLtRep) hRepLtA.le
  have hRepErase := (inbox_occurrences_erase W.toLinks run (W.source q) replacement.installation).symm
  rw [replacement.installedHead, List.map_cons] at hRepErase
  have hStrictRep := strict_initiate_wave_strict_install run (hEarlier replacement.installation hRepLtA).wave hRepErase
  rw [hqSrc] at hStrictRep
  have hLLtA : l < (r.stateAt a (.inl i)).level := lt_of_le_of_lt hLleRep hStrictRep
  -- By `inbox_connect_has_level_witness` on `headA0`, `W.target debit.port` sent `.connect k_0` at `c_v < a0`.
  obtain ⟨_, c_v, hcvLt, _u_cv, hSendCv, hLevCv, _⟩ :=
    inbox_connect_has_level_witness run (headA0 ▸ List.mem_cons_self ..)
  have hcvLtA : c_v < a := hcvLt.trans ha0LtA
  have hbLtA : b < a := hbLt.trans hInstLtA
  have hLLtK0 : l < k_0 := by
    rw [hSrcDebit] at hLeK0
    omega
  -- Split `sent_initiate_has_sender_level_or_successor` on `hSendB`!
  rcases sent_initiate_has_sender_level_or_successor run hSendB with hExact | hSuccB
  · have hcvLtB : c_v < b := ordinary_initiate_requires_earlier_connect run hSendB hExact hSendCv
    have hMonoCvB := hMono (W.target debit.port) hcvLtB.le hbLtA.le
    rw [W.source_reverse] at hExact
    omega
  · obtain ⟨b0, hb0LtB, hAnnB0⟩ := successor_initiate_send_has_actual_announcement run hSendB hSuccB
    have hNeLev : l ≠ epoch.level := by
      rw [hSrcDebit] at hEpochLev0
      omega
    obtain ⟨h_drop, hhDropLt, x_drop, hDrop⟩ :=
      unequal_reciprocal_announcements_require_level_drop W run distinct onePort
        hAnnA0' hAnnB0 (ha0'Lt.trans hReqLtA) (hb0LtB.trans hbLtA) hNeLev.symm forestA hLinkedA
    exact absurd hDrop (Nat.not_lt.mpr (hNoDrop h_drop hhDropLt x_drop))

/-- Upgrades `first_wave_boundary_failure_v3` by wiring BOTH:
1. `wave_boundary_staging_failure_classified` into Component 3
   (`staging`: rank lag or `.basic`-port crossing cut with lighter exit `q`), and
2. `wave_boundary_origins_early_replacement_impossible` into
   Component 5 (`origins`: eliminating `replacement.installation < a0`, leaving
   only `epoch.requestSend < replacement.installation`). -/
theorem first_wave_boundary_failure_v4 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      -- Component 3 (`staging`, classified via the preceding GHS lemma: rank lag or `.basic`-port crossing cut)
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
       -- Component 5 (`origins`, late cut-side replacement parent only: `epoch.requestSend < replacement.installation`)
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
          let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
            ∃ q, W.source q = i ∧ q ≠ debit.port ∧
              ∃ replacement : ParentInstallation W.toLinks r a q,
                cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                epoch.requestSend < replacement.installation) ∨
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
    first_wave_boundary_failure_v3 run minimum distinct onePort fails
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  rcases hCases with ⟨e, tag, hStg, hUnsup⟩ | h4 | ⟨i, debit, epoch, a0, ha0Lt, hAnnA0, q, hqSrc, hqNe, rep, hAdj, hNotR, hTim⟩ | h6 | h7
  · exact Or.inl (wave_boundary_staging_failure_classified run haPos minimum distinct onePort hEarlier hInTree hStg hUnsup)
  · exact Or.inr (Or.inl h4)
  · rcases hTim with ⟨hRepLtA0, _⟩ | hLate
    · exact (wave_boundary_origins_early_replacement_impossible run distinct onePort
        hEarlier hForestA debit epoch ha0Lt hAnnA0 hqSrc rep hRepLtA0).elim
    · exact Or.inr (Or.inr (Or.inl ⟨i, debit, epoch, a0, ha0Lt, hAnnA0, q, hqSrc, hqNe, rep, hAdj, hNotR, hLate⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h7)))


end DistributedAlgorithms.GHS.Protocol

