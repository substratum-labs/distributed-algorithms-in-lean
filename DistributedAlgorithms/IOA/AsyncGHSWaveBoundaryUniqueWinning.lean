import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryNoDoubleTriggerStep
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryWinningSearch
import DistributedAlgorithms.IOA.AsyncGHSConnectTagUpperOfQuiet
import DistributedAlgorithms.IOA.AsyncGHSReportReopen

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Helper: under `∀ b < a, WaveBoundaryCertificate W r b`, if `s_rep < k < a`
is a physical `(p, .report v)` send by `i = W.source p` with
`NoInstallation r i (s_rep + 1) k`, then `(r.stateAt k (.inl i)).bestWeight = v`. -/
private theorem reported_minimum_eq_of_wave_boundary
    (run : r.IsExecution (network W.toLinks)) {a s_rep k p v t}
    (hkLe : k ≤ a) (hle : s_rep ≤ k)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSend : r.events.get? s_rep = some (.send p (.report v), t))
    (hNoInst : NoInstallation r (W.source p) (s_rep + 1) k) :
    (r.stateAt k (.inl (W.source p))).bestWeight = v := by
  rcases reported_minimum_retained_or_restart run hSend hle
    (fun z hz1 hz2 => (hEarlier z (hz2.trans_le hkLe)).ext.boundary.counts) with hEq |
    ⟨z, hz1, hz2, u_z, e_z, msg_z, tl_z, hEvZ, hHeadZ, hRestZ, hZeroZ, _⟩
  · exact hEq
  · exfalso
    cases msg_z with
    | initiate l f mode => exact hNoInst z hz1 hz2 u_z e_z l f mode tl_z hEvZ hHeadZ
    | report v' =>
      have hDebZ : ChildReportDebit r (W.source p) z :=
        ⟨e_z, v', u_z, tl_z, hEvZ, hHeadZ, hRestZ⟩
      have hPosZ := counted_origins_exclude_zero_debit run
        (fun w hw => (hEarlier w (hw.trans (hz2.trans_le hkLe))).ext.boundary.counts)
        (fun actor w hw deb => (hEarlier w (by omega)).ext.boundary.origins actor deb) hDebZ
      omega
    | _ => exact hRestZ.elim

/-- Helper: when an `internal y ()` event at `c` services a head `(q, .connect tag)`
and keeps an outgoing packet in `y`'s outbox through `s > c`, no installation can
occur on `y` during `[c + 1, s)` and `y`'s level at `s` equals its level at `c`. -/
private theorem connect_outbox_window_keeps_level
    (run : r.IsExecution (network W.toLinks)) {c s : Nat} {y : Node} {u : Config Node Port}
    {q : Port} {tag : Nat} {tl : List (Port × Packet)} {pkt : Port × Packet}
    (hcLt : c < s)
    (hEv : r.events.get? c = some (.internal y (), u))
    (hHead : (r.stateAt c (.inl y)).inbox = (q, .connect tag) :: tl)
    (hWin : ∀ m, c < m → m ≤ s → pkt ∈ (r.stateAt m (.inl y)).outbox) :
    (r.stateAt s (.inl y)).level = (r.stateAt c (.inl y)).level := by
  have hWakeLev : (wake (W.incident y) W.weight {r.stateAt c (.inl y) with inbox := tl}).level =
      (r.stateAt c (.inl y)).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run c y (sleeping_core_invariant.stateAt run c y hAsl))
  have hNoInst : NoInstallation r y (c + 1) s := by
    intro z hz1 hz2 t q' l' f' mode' tl' hEvZ _
    have hStepZ := run.2 z _ t hEvZ
    have hLocalZ : localStep W.toLinks y (r.stateAt z (.inl y)) (.internal y ()) (t (.inl y)) := by
      have hP := hStepZ.2 (.inl y)
      unfold Participates at hP; split at hP
      · rename_i hAbs
        simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
      · exact hP
    have hInOut := hWin z (by omega) hz2.le
    rw [hLocalZ.2.2.2.2.1] at hInOut; cases hInOut
  have hPost : r.stateAt (c + 1) = u := by simp only [Path.stateAt, hEv]
  have hLev1 : (r.stateAt (c + 1) (.inl y)).level = (r.stateAt c (.inl y)).level := by
    rw [hPost, service_head_effect run.2 hEv hHead]
    simp only [dispatch, receiveConnect]
    split
    · split
      · exact hWakeLev
      · split <;> exact hWakeLev
    · split <;> exact hWakeLev
  have hMeta := (metadata_preserved_without_installation run (by omega : c + 1 ≤ s) hNoInst).2.1
  rw [hMeta, hLev1]

/-- Helper: under `∀ b < a, WaveBoundaryCertificate W r b` and
`FreshWinningPeerReportAt W r k` (`k < a`), `trace.localInstall.sent` cannot arise
from `forward`; it must arise from a `CompletedConnect` (`absorb` or `announce`) at
`y = W.target trace.parent` on `W.reverse trace.parent`. -/
private theorem winning_report_local_send_connect_completion
    (run : r.IsExecution (network W.toLinks)) {a root k} (hkLe : k ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hFreshK : FreshWinningPeerReportAt W r k)
    (trace : WinningComparisonReportTrace W r root k) :
    ∃ c_y < trace.localInstall.sentAt, ∃ u_cy tag_x tl_cy,
      r.events.get? c_y = some (.internal (W.target trace.parent) (), u_cy) ∧
      (∀ m, c_y < m → m ≤ trace.localInstall.sentAt →
        (W.reverse trace.parent,
          Packet.initiate (r.stateAt k (.inl (W.source trace.parent))).level
            trace.localInstall.core trace.localInstall.mode) ∈
          (r.stateAt m (.inl (W.target trace.parent))).outbox) ∧
      (r.stateAt c_y (.inl (W.target trace.parent))).inbox =
        (W.reverse trace.parent, .connect tag_x) :: tl_cy ∧
      CompletedConnect (W.incident (W.target trace.parent)) W.weight
        {r.stateAt c_y (.inl (W.target trace.parent)) with inbox := tl_cy}
        (W.reverse trace.parent) tag_x ∧
      ((tag_x < (r.stateAt c_y (.inl (W.target trace.parent))).level ∧
          (r.stateAt k (.inl (W.source trace.parent))).level =
            (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level) ∨
        ((r.stateAt c_y (.inl (W.target trace.parent))).level ≤ tag_x ∧
          (r.stateAt k (.inl (W.source trace.parent))).level =
            (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level + 1 ∧
          trace.localInstall.core = W.weight (W.reverse trace.parent) ∧
          trace.localInstall.mode = .searching)) := by
  set p := trace.parent
  set x := W.source p
  set y := W.target p
  set l := (r.stateAt k (.inl x)).level
  set l_y := (r.stateAt trace.peerSend (.inl y)).level
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 ≤ a →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) v)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  have hFresh : trace.localInstall.sentAt < trace.peerSend := hFreshK root trace
  have hPeerSendLtK : trace.peerSend < k := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
  have hPeerInstLtK : trace.peerInstall.installation < k :=
    trace.peerInstall.installedBeforeObservation.trans hPeerSendLtK
  have hPeerSentLtK : trace.peerInstall.sentAt < k :=
    trace.peerInstall.sendBeforeInstallation.trans hPeerInstLtK
  have hLocInstLtK : trace.localInstall.installation < k := trace.localInstall.installedBeforeObservation
  have hLocSentLtK : trace.localInstall.sentAt < k :=
    trace.localInstall.sendBeforeInstallation.trans hLocInstLtK
  obtain ⟨c_y, hcyLt, u_cy, hEvCy, hWinCy, hCauseCy⟩ :=
    sent_initiate_handler_cases_with_branch run trace.localInstall.sent
  rw [W.source_reverse] at hEvCy hWinCy hCauseCy
  rcases hCauseCy with ⟨hLevCyEq, hBrCy, q_y, tl_cy, hDiffCy, hHeadCy⟩ | ⟨tag_x, tl_cy, hHeadCy, hCompCy, hAbsOrAnnY⟩
  · exfalso
    have hPostCy : r.stateAt (c_y + 1) = u_cy := by simp only [Path.stateAt, hEvCy]
    have hLevCy1 : (r.stateAt (c_y + 1) (.inl y)).level = l := by
      rw [hPostCy, service_head_effect run.2 hEvCy hHeadCy]
      exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hParCy1 : (r.stateAt (c_y + 1) (.inl y)).parent ≠ some (W.reverse p) := by
      have hParQ : (r.stateAt (c_y + 1) (.inl y)).parent = some q_y := by
        rw [hPostCy, service_head_effect run.2 hEvCy hHeadCy]
        simp only [dispatch, receiveInitiate]
        cases trace.localInstall.mode with
        | searching =>
          simp only [↓reduceIte]; unfold probe
          cases least _ _ with
          | none => unfold relayReport; split; · split <;> rfl
                    · rfl
          | some _ => rfl
        | settled => simp only [reduceCtorEq, ↓reduceIte]
      rw [hParQ]; intro hEq; exact hDiffCy (Option.some.inj hEq)
    have hParPeer : (r.stateAt trace.peerSend (.inl y)).parent = some (W.reverse p) := by
      have hS := (sent_report_has_ready_minimum run trace.peerSent).2.2.2.2
      rwa [W.source_reverse] at hS
    have hCyLtPeerInst : c_y < trace.peerInstall.installation := by
      by_contra hGe
      have hNe : trace.peerInstall.installation ≠ c_y := by
        intro hEq
        obtain ⟨_, _, _, _, _, hEvPi, hHdPi⟩ := trace.peerInstall.actual
        rw [W.source_reverse, hEq] at hEvPi hHdPi
        rw [hEvCy] at hEvPi; injection hEvPi with _
        rw [hHeadCy] at hHdPi; injection hHdPi with hPair _
        injection hPair with hP _; exact hDiffCy hP
      have hEp := trace.peerInstall.epoch
      rw [W.source_reverse] at hEp
      have hMeta := (metadata_preserved_without_installation run (by omega : c_y + 1 ≤ trace.peerSend)
        (fun z hz1 hz2 => hEp z (by omega) hz2)).2.2
      exact hParCy1 (hMeta.symm.trans hParPeer)
    have hStrictPeer : (r.stateAt trace.peerInstall.installation (.inl y)).level < l_y := by
      have hEr := (inbox_occurrences_erase W.toLinks run y trace.peerInstall.installation).symm
      have hOcc := trace.peerInstall.installedHead; rw [W.source_reverse] at hOcc
      rw [hOcc, List.map_cons] at hEr
      exact strict_initiate_wave_strict_install run (hEarlier trace.peerInstall.installation (by omega)).wave hEr
    have hlLtLy : l < l_y := by
      have hM := hMono y (by omega : c_y + 1 ≤ trace.peerInstall.installation) (by omega)
      omega
    have hSendXY : r.events.get? trace.peerInstall.sentAt =
        some (.send p (.initiate l_y trace.peerInstall.core trace.peerInstall.mode), trace.peerInstall.sentState) := by
      have h := trace.peerInstall.sent; rwa [W.reverse_reverse, W.source_reverse] at h
    obtain ⟨c_x, hcxLt, u_cx, hEvCx, hWinCx, hCauseCx⟩ := sent_initiate_handler_cases run hSendXY
    rcases hCauseCx with ⟨hEqLy, _⟩ | ⟨tag_y, tl_cx, hHeadCx, _, hAbsOrAnnX⟩
    · have hM := hMono x hPeerSentLtK.le hkLe
      change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
      change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy
      omega
    · rcases hAbsOrAnnX with ⟨_, hEqLy⟩ | ⟨hTagGe, hEqLy, _, _⟩
      · have hM := hMono x hPeerSentLtK.le hkLe
        change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
        change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy
        omega
      · have hWakeLevX : (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level =
            (r.stateAt c_x (.inl x)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c_x x (sleeping_core_invariant.stateAt run c_x x hAsl))
        have hLevCxEq : (r.stateAt trace.peerInstall.sentAt (.inl x)).level = (r.stateAt c_x (.inl x)).level :=
          connect_outbox_window_keeps_level run hcxLt hEvCx hHeadCx hWinCx
        change (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level ≤ tag_y at hTagGe
        rw [hWakeLevX] at hTagGe
        change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level + 1 at hEqLy
        have hM := hMono x hPeerSentLtK.le hkLe
        change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
        have hStrictCy : (r.stateAt c_y (.inl y)).level < l :=
          strict_initiate_wave_strict_install run (hEarlier c_y (by omega)).wave hHeadCy
        obtain ⟨_, s_cy, hscyLt, _, hSendCy, _, _⟩ :=
          inbox_connect_has_level_witness run (hHeadCx ▸ List.mem_cons_self ..)
        obtain ⟨st_cy, hstLt, _, v_cy, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCy
        have hPostSt : r.stateAt (st_cy + 1) = v_cy := by simp only [Path.stateAt, hEvSt]
        have hInSt : (W.reverse p, Packet.connect tag_y) ∈ (v_cy (.inl y)).outbox := by
          have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).1
          rw [W.source_reverse] at h; exact hPostSt ▸ h
        have hNotBrSt : (r.stateAt st_cy (.inl y)).status (W.reverse p) ≠ .branch :=
          connect_generation_requires_unselected run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt
        have hStLtCy : st_cy < c_y := by
          by_contra hGe; exact hNotBrSt (branch_persists run.2 (by omega) hBrCy)
        by_cases hLeCy : s_cy ≤ c_y
        · have hMCy := hMono y hLeCy (by omega)
          have hLCy : (r.stateAt s_cy (.inl y)).level = tag_y := by
            have h := (hWinSt s_cy hstLt (le_refl s_cy)).2.2.1; rwa [W.source_reverse] at h
          omega
        · have hLCy : (r.stateAt c_y (.inl y)).level = tag_y := by
            have h := (hWinSt c_y hStLtCy (by omega)).2.2.1; rwa [W.source_reverse] at h
          omega
  · have hWakeLevY : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).level =
        (r.stateAt c_y (.inl y)).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hAsl))
    refine ⟨c_y, hcyLt, u_cy, tag_x, tl_cy, hEvCy, hWinCy, hHeadCy, hCompCy, ?_⟩
    rcases hAbsOrAnnY with ⟨hLowY, hEqL⟩ | ⟨hTagGe, hEqL, hCoreEq, hModeEq⟩
    · exact Or.inl ⟨by rwa [hWakeLevY] at hLowY, hEqL⟩
    · exact Or.inr ⟨by rwa [hWakeLevY] at hTagGe, hEqL, hCoreEq, hModeEq⟩

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`,
acyclic `BranchGraph W (r.stateAt a)`, and `FreshWinningPeerReportAt W r k`
(`k < a`), any `WinningComparisonReportTrace W r root k` lies on the core edge
named by `trace.localInstall.core`: `W.weight trace.parent = trace.localInstall.core`. -/
theorem wave_boundary_winning_report_is_core_edge_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root k} (hkLe : k ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFreshK : FreshWinningPeerReportAt W r k)
    (trace : WinningComparisonReportTrace W r root k) :
    W.weight trace.parent = trace.localInstall.core := by
  set p := trace.parent
  set x := W.source p
  set y := W.target p
  set l := (r.stateAt k (.inl x)).level
  set f := trace.localInstall.core
  set l_y := (r.stateAt trace.peerSend (.inl y)).level
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 ≤ a →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) v)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  have hPeerSendLtK : trace.peerSend < k := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
  have hPeerInstLtK : trace.peerInstall.installation < k :=
    trace.peerInstall.installedBeforeObservation.trans hPeerSendLtK
  have hPeerSentLtK : trace.peerInstall.sentAt < k :=
    trace.peerInstall.sendBeforeInstallation.trans hPeerInstLtK
  have hLocInstLtK : trace.localInstall.installation < k := trace.localInstall.installedBeforeObservation
  have hLocSentLtK : trace.localInstall.sentAt < k :=
    trace.localInstall.sendBeforeInstallation.trans hLocInstLtK
  obtain ⟨c_y, hcyLt, u_cy, tag_x, tl_cy, hEvCy, hWinCy, hHeadCy, hCompCy, hAbsOrAnnY⟩ :=
    winning_report_local_send_connect_completion run hkLe hEarlier hFreshK trace
  rcases hAbsOrAnnY with ⟨hLowY, hLevCyEq⟩ | ⟨_, _, hCoreEq, _⟩
  · -- `absorb` at `c_y`: compare `c_y` with `trace.peerInstall.installation`.
    change l = (r.stateAt trace.localInstall.sentAt (.inl y)).level at hLevCyEq
    change tag_x < (r.stateAt c_y (.inl y)).level at hLowY
    have hWakeLevY : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).level =
        (r.stateAt c_y (.inl y)).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hAsl))
    have hLevCyEqSend : (r.stateAt trace.localInstall.sentAt (.inl y)).level = (r.stateAt c_y (.inl y)).level :=
      connect_outbox_window_keeps_level run hcyLt hEvCy hHeadCy hWinCy
    by_cases hCyLtPeerInst : c_y < trace.peerInstall.installation
    · exfalso
      have hStrictPeer : (r.stateAt trace.peerInstall.installation (.inl y)).level < l_y := by
        have hEr := (inbox_occurrences_erase W.toLinks run y trace.peerInstall.installation).symm
        have hOcc := trace.peerInstall.installedHead; rw [W.source_reverse] at hOcc
        rw [hOcc, List.map_cons] at hEr
        exact strict_initiate_wave_strict_install run (hEarlier trace.peerInstall.installation (by omega)).wave hEr
      have hlLtLy : l < l_y := by
        have hM := hMono y hCyLtPeerInst.le (by omega); omega
      have hSendXY : r.events.get? trace.peerInstall.sentAt =
          some (.send p (.initiate l_y trace.peerInstall.core trace.peerInstall.mode), trace.peerInstall.sentState) := by
        have h := trace.peerInstall.sent; rwa [W.reverse_reverse, W.source_reverse] at h
      obtain ⟨c_x, hcxLt, u_cx, hEvCx, hWinCx, hCauseCx⟩ := sent_initiate_handler_cases run hSendXY
      rcases hCauseCx with ⟨hEqLy, _⟩ | ⟨tag_y, tl_cx, hHeadCx, _, hAbsOrAnnX⟩
      · have hM := hMono x hPeerSentLtK.le hkLe
        change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
        change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy
        omega
      · rcases hAbsOrAnnX with ⟨_, hEqLy⟩ | ⟨hTagGe, hEqLy, _, _⟩
        · have hM := hMono x hPeerSentLtK.le hkLe
          change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
          change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy
          omega
        · have hWakeLevX : (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level =
              (r.stateAt c_x (.inl x)).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run c_x x (sleeping_core_invariant.stateAt run c_x x hAsl))
          have hLevCxEq : (r.stateAt trace.peerInstall.sentAt (.inl x)).level = (r.stateAt c_x (.inl x)).level :=
            connect_outbox_window_keeps_level run hcxLt hEvCx hHeadCx hWinCx
          change (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level ≤ tag_y at hTagGe
          rw [hWakeLevX] at hTagGe
          change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level + 1 at hEqLy
          have hM := hMono x hPeerSentLtK.le hkLe
          change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ l at hM
          have hlLeTagY : l ≤ tag_y := by omega
          obtain ⟨_, s_cy, hscyLt, _, hSendCy, _, _⟩ :=
            inbox_connect_has_level_witness run (hHeadCx ▸ List.mem_cons_self ..)
          obtain ⟨st_cy, hstLt, act_st, v_cy, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCy
          have hPostSt : r.stateAt (st_cy + 1) = v_cy := by simp only [Path.stateAt, hEvSt]
          have hInSt : (W.reverse p, Packet.connect tag_y) ∈ (v_cy (.inl y)).outbox := by
            have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).1
            rw [W.source_reverse] at h; exact hPostSt ▸ h
          have hNotBrSt : (r.stateAt st_cy (.inl y)).status (W.reverse p) ≠ .branch :=
            connect_generation_requires_unselected run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt
          have hBrCy1 : (r.stateAt (c_y + 1) (.inl y)).status (W.reverse p) = .branch := by
            have hPostCy : r.stateAt (c_y + 1) = u_cy := by simp only [Path.stateAt, hEvCy]
            rw [hPostCy, service_head_effect run.2 hEvCy hHeadCy]
            simp only [dispatch, receiveConnect]
            have hLowW : tag_x < (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).level := by
              rwa [hWakeLevY]
            rw [ite_eq_left hLowW]
            split
            · simp [p, select, Function.update]
            · split <;> simp [p, emit, select, Function.update]
          have hStLtCy : st_cy < c_y := by
            by_contra hGe
            rcases eq_or_lt_of_le (show c_y ≤ st_cy by omega) with hEq | hGt
            · subst st_cy
              rcases actual_connect_generation run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt with
                ⟨hActInv, _⟩ | ⟨_, _, _, _, hHdSt, hCauseSt⟩
              · rw [hEvCy] at hEvSt; injection hEvSt with hPair; injection hPair with hA _
                rw [hActInv] at hA; cases hA
              · rw [hEvCy] at hEvSt; injection hEvSt with _
                rw [hHeadCy] at hHdSt
                cases hCauseSt with
                | wakingConnect hW =>
                  have hZ := coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hW.1)
                  omega
                | wakingTest _ => cases hHdSt
                | changeRoot _ => cases hHdSt
                | parentReport _ _ _ _ => cases hHdSt
            · exact hNotBrSt (branch_persists run.2 (by omega : c_y + 1 ≤ st_cy) hBrCy1)
          have hStrictLoc : (r.stateAt trace.localInstall.installation (.inl x)).level < l := by
            have hEr := (inbox_occurrences_erase W.toLinks run x trace.localInstall.installation).symm
            rw [trace.localInstall.installedHead, List.map_cons] at hEr
            exact strict_initiate_wave_strict_install run (hEarlier trace.localInstall.installation (by omega)).wave hEr
          cases hStStatus : (r.stateAt st_cy (.inl y)).status (W.reverse p) with
          | branch => exact hNotBrSt hStStatus
          | basic =>
            have hStLeLoc : st_cy ≤ trace.localInstall.installation := by
              have hS := trace.localInstall.sendBeforeInstallation; omega
            rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
              hStLeLoc hEvSt
              hAbsSt
              (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
              (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
              (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, hdLt, hDrop⟩
            · rw [W.target_reverse] at hTagLe
              change tag_y ≤ (r.stateAt trace.localInstall.installation (.inl x)).level at hTagLe
              omega
            · have hND := hNoDrop d (by omega) (W.target (W.reverse p)); omega
          | rejected =>
            have hBestSt : (r.stateAt st_cy (.inl y)).bestHop = some (W.reverse p) := by
              rcases actual_connect_generation run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt with
                ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
              · have hB := (sleeping_quiet_at run st_cy y hW.1).2.2 (W.reverse p)
                rw [hStStatus] at hB; cases hB
              · cases hCauseSt with
                | wakingConnect hW | wakingTest hW =>
                  have hB := (sleeping_quiet_at run st_cy y hW.1).2.2 (W.reverse p)
                  rw [hStStatus] at hB; cases hB
                | changeRoot hF | parentReport hF _ _ _ => exact hF.1
            have hReachSt : (CompletedJoinGraph W r st_cy).Reachable y x := by
              have hR := (wave_boundary_rejected_best_hop_connected run distinct onePort
                (by omega : st_cy ≤ a) hEarlier forestA hBestSt hStStatus).1
              rwa [W.target_reverse] at hR
            have hAdjSt : (CompletedJoinGraph W r st_cy).Adj y x := by
              by_contra hNotAdj
              have hSubA : CompletedJoinGraph W r st_cy ≤ BranchGraph W (r.stateAt a) :=
                (completed_join_graph_mono W (by omega : st_cy ≤ a)).trans (completed_join_graph_le_branch W run a)
              have hEdgeA : (BranchGraph W (r.stateAt a)).Adj y x :=
                Or.inl ⟨W.reverse p, W.source_reverse p, W.target_reverse p,
                  branch_persists run.2 (by omega : c_y + 1 ≤ a) hBrCy1⟩
              obtain ⟨w⟩ := hReachSt
              let wPath := w.toPath
              have hPathInDel : ((BranchGraph W (r.stateAt a)).deleteEdges {s(y, x)}).Reachable y x := by
                refine ⟨wPath.1.mapLe ?_⟩
                intro u v hUV
                refine deleteEdges_adj.mpr ⟨hSubA hUV, ?_⟩
                intro hEq
                simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hNotAdj hUV
                · exact hNotAdj hUV.symm
              exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forestA) hEdgeA)) hPathInDel
            obtain ⟨h, hhLt, _, hCompH⟩ := completed_edge_has_first_service onePort
              (show (CompletedJoinGraph W r st_cy).Adj (W.source p) (W.target p) from hAdjSt.symm)
            rcases hCompH with ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩
            · have hhEq := completed_connect_index_unique run evH headH hDoneH hEvCy hHeadCy hCompCy
              omega
            · rw [W.target_reverse] at evH headH hDoneH
              rw [W.reverse_reverse] at headH hDoneH
              obtain ⟨_, s_h, hshLt, _, _, _, hBrSh⟩ :=
                inbox_connect_has_level_witness run (headH ▸ List.mem_cons_self ..)
              exact hNotBrSt (branch_persists run.2 (by omega : s_h ≤ st_cy) hBrSh)
    · have hNePiCy : trace.peerInstall.installation ≠ c_y := by
        intro hEq
        obtain ⟨_, _, _, _, _, hEvPi, hHdPi⟩ := trace.peerInstall.actual
        rw [W.source_reverse, hEq] at hEvPi hHdPi
        rw [hEvCy] at hEvPi; injection hEvPi with _; rw [hHeadCy] at hHdPi; cases hHdPi
      have hPiLtCy : trace.peerInstall.installation < c_y := by omega
      have hCyLtPeer : c_y < trace.peerSend := hcyLt.trans (hFreshK root trace)
      have hPiLtPeer : trace.peerInstall.installation < trace.peerSend := trace.peerInstall.installedBeforeObservation
      have hEp := trace.peerInstall.epoch; rw [W.source_reverse] at hEp
      have hMetaPiCy := metadata_preserved_without_installation run (by omega : trace.peerInstall.installation + 1 ≤ c_y)
        (fun z hz1 hz2 => hEp z hz1 (by omega))
      have hMetaPiPeer := metadata_preserved_without_installation run (by omega : trace.peerInstall.installation + 1 ≤ trace.peerSend) hEp
      have hLyEqL : l_y = l := by
        have h1 := hMetaPiCy.2.1; have h2 := hMetaPiPeer.2.1
        change (r.stateAt c_y (.inl y)).level = (r.stateAt (trace.peerInstall.installation + 1) (.inl y)).level at h1
        change l_y = (r.stateAt (trace.peerInstall.installation + 1) (.inl y)).level at h2
        omega
      have hCoreCyEqPeer : (r.stateAt c_y (.inl y)).core = some trace.peerInstall.core := by
        have h1 := hMetaPiCy.1; have h2 := hMetaPiPeer.1
        have hCO := trace.peerInstall.coreAtObservation; rw [W.source_reverse] at hCO
        rw [h1, ← h2, hCO]
      have hFEqPeer : f = trace.peerInstall.core := by
        have hPostCy : r.stateAt (c_y + 1) = u_cy := by simp only [Path.stateAt, hEvCy]
        have hInOut := hPostCy ▸ hWinCy (c_y + 1) (Nat.lt_succ_self c_y) hcyLt
        have hEvCy' : r.events.get? c_y = some (.internal y (), u_cy) := hEvCy
        have hStepCy := run.2 c_y _ u_cy hEvCy'
        have hLocalCy : localStep W.toLinks y (r.stateAt c_y (.inl y)) (.internal y ()) (u_cy (.inl y)) := by
          have hP := hStepCy.2 (.inl y)
          unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hOutEmptyCy : (r.stateAt c_y (.inl y)).outbox = [] := hLocalCy.2.2.2.2.1
        have hWakeCoreY : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).core =
            some trace.peerInstall.core := by
          unfold wake; split; · cases least _ _ <;> exact hCoreCyEqPeer
          · exact hCoreCyEqPeer
        have hWakeNoInit : ∀ q l' f' m', (q, Packet.initiate l' f' m') ∉
            (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).outbox := by
          intro q l' f' m' hMem
          unfold wake at hMem; split at hMem
          · cases hL : least _ _ with
            | none => rw [hL] at hMem; simp [hOutEmptyCy] at hMem
            | some _ => rw [hL] at hMem; simp [emit, select, hOutEmptyCy] at hMem
          · simp [hOutEmptyCy] at hMem
        set wCy := wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}
        rw [service_head_effect run.2 hEvCy hHeadCy] at hInOut
        simp only [dispatch, receiveConnect] at hInOut
        change (W.reverse p, Packet.initiate l f trace.localInstall.mode) ∈ (if tag_x < wCy.level then
          match wCy.core with
          | none => select wCy (W.reverse p)
          | some f' => if wCy.phase = .searching then
              emit {select wCy (W.reverse p) with reportsDue := wCy.reportsDue + 1} (W.reverse p) (.initiate wCy.level f' .searching)
            else emit (select wCy (W.reverse p)) (W.reverse p) (.initiate wCy.level f' .settled)
          else if wCy.status (W.reverse p) = .basic then defer wCy (W.reverse p) (.connect tag_x)
          else emit wCy (W.reverse p) (.initiate (wCy.level + 1) (W.weight (W.reverse p)) .searching)).outbox at hInOut
        have hLowW : tag_x < wCy.level := by rwa [hWakeLevY]
        rw [ite_eq_left hLowW, hWakeCoreY] at hInOut
        by_cases hPhY : wCy.phase = .searching
        · simp only [hPhY, ↓reduceIte, emit, select] at hInOut
          rw [List.mem_append, List.mem_singleton] at hInOut
          rcases hInOut with hOld | hNew
          · exact (hWakeNoInit _ _ _ _ hOld).elim
          · injection hNew with _ hPkt; injection hPkt with _ hF _
        · simp only [hPhY, ↓reduceIte, emit, select] at hInOut
          rw [List.mem_append, List.mem_singleton] at hInOut
          rcases hInOut with hOld | hNew
          · exact (hWakeNoInit _ _ _ _ hOld).elim
          · injection hNew with _ hPkt; injection hPkt with _ hF _
      have hSendXY : r.events.get? trace.peerInstall.sentAt =
          some (.send p (.initiate l f trace.peerInstall.mode), trace.peerInstall.sentState) := by
        have h := trace.peerInstall.sent
        rw [W.reverse_reverse, W.source_reverse] at h
        change r.events.get? trace.peerInstall.sentAt =
          some (.send p (.initiate l_y trace.peerInstall.core trace.peerInstall.mode), trace.peerInstall.sentState) at h
        rwa [hLyEqL, ← hFEqPeer] at h
      have hStrictLoc : (r.stateAt trace.localInstall.installation (.inl x)).level < l := by
        have hEr := (inbox_occurrences_erase W.toLinks run x trace.localInstall.installation).symm
        rw [trace.localInstall.installedHead, List.map_cons] at hEr
        exact strict_initiate_wave_strict_install run (hEarlier trace.localInstall.installation (by omega)).wave hEr
      have hSxyLtLoc : trace.peerInstall.sentAt < trace.localInstall.installation :=
        trace.peerInstall.sendBeforeInstallation.trans
          (hPiLtCy.trans (hcyLt.trans trace.localInstall.sendBeforeInstallation))
      obtain ⟨_, _, _, _, _, hCauseX⟩ := sent_initiate_handler_cases run hSendXY
      rcases hCauseX with ⟨hEqL, _⟩ | ⟨_, _, _, _, hAbsOrAnnX⟩
      · have hM := hMono x hSxyLtLoc.le (by omega)
        change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ (r.stateAt trace.localInstall.installation (.inl x)).level at hM
        change l = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqL
        omega
      · rcases hAbsOrAnnX with ⟨_, hEqL⟩ | ⟨_, _, hWgtEq, _⟩
        · have hM := hMono x hSxyLtLoc.le (by omega)
          change (r.stateAt trace.peerInstall.sentAt (.inl x)).level ≤ (r.stateAt trace.localInstall.installation (.inl x)).level at hM
          change l = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqL
          omega
        · exact hWgtEq.symm
  · change f = W.weight (W.reverse p) at hCoreEq
    rw [hCoreEq, W.weight_reverse]

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and
acyclic `BranchGraph W (r.stateAt a)`, for any `l` and `f`, there is at most one
`(x, k)` with `k < a`, `FreshWinningPeerReportAt W r k`,
`WinningParentReportAt r x k`, `(r.stateAt k (.inl x)).level = l`, and
`(r.stateAt k (.inl x)).core = some f`. -/
theorem wave_boundary_winning_report_is_core_edge
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root k} (hkLt : k < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFreshK : FreshWinningPeerReportAt W r k)
    (trace : WinningComparisonReportTrace W r root k) :
    W.weight trace.parent = trace.localInstall.core :=
  wave_boundary_winning_report_is_core_edge_le run distinct onePort hkLt.le hEarlier forestA hFreshK trace

theorem wave_boundary_at_most_one_winning_report_per_core_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f x1 x2 k1 k2}
    (hk1Le : k1 ≤ a) (hk2Le : k2 ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh1 : FreshWinningPeerReportAt W r k1)
    (hFresh2 : FreshWinningPeerReportAt W r k2)
    (hWin1 : WinningParentReportAt r x1 k1)
    (hWin2 : WinningParentReportAt r x2 k2)
    (hLev1 : (r.stateAt k1 (.inl x1)).level = l)
    (hLev2 : (r.stateAt k2 (.inl x2)).level = l)
    (hCore1 : (r.stateAt k1 (.inl x1)).core = some f)
    (hCore2 : (r.stateAt k2 (.inl x2)).core = some f) :
    x1 = x2 ∧ k1 = k2 := by
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 ≤ a →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) v)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  by_cases hxEq : x1 = x2
  · subst x2
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy k1 k2 with hLt | hEq | hGt
    · exfalso
      have hNoInst : NoInstallation r x1 (k1 + 1) k2 := by
        intro z hz1 hz2 u q l' f' mode' tl' hEvZ hHdZ
        have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
        have hPostZ : r.stateAt (z + 1) = u := by simp only [Path.stateAt, hEvZ]
        have hLevZ1 : (r.stateAt (z + 1) (.inl x1)).level = l' := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hM1 := hMono x1 (by omega : k1 ≤ z) (by omega)
        have hM2 := hMono x1 (by omega : z + 1 ≤ k2) hk2Le
        omega
      exact wave_boundary_no_double_winning_parent_report_le run distinct onePort hLt hk2Le hEarlier forestA
        hNoInst hWin1 hWin2
    · exact hEq
    · exfalso
      have hNoInst : NoInstallation r x1 (k2 + 1) k1 := by
        intro z hz1 hz2 u q l' f' mode' tl' hEvZ hHdZ
        have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
        have hPostZ : r.stateAt (z + 1) = u := by simp only [Path.stateAt, hEvZ]
        have hLevZ1 : (r.stateAt (z + 1) (.inl x1)).level = l' := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hM1 := hMono x1 (by omega : k2 ≤ z) (by omega)
        have hM2 := hMono x1 (by omega : z + 1 ≤ k1) hk1Le
        omega
      exact wave_boundary_no_double_winning_parent_report_le run distinct onePort hGt hk1Le hEarlier forestA
        hNoInst hWin2 hWin1
  · -- `x1 ≠ x2`: both `trace1.parent` and `trace2.parent` have weight `f`, so by `distinct` + `onePort`
    -- `trace2.parent = W.reverse trace1.parent`, `x2 = W.target trace1.parent`, `x1 = W.target trace2.parent`!
    exfalso
    obtain ⟨trace1, hLocS1, hPeerS1⟩ := wave_boundary_winning_report_both_searching_le run hk1Le hEarlier hWin1
    obtain ⟨trace2, hLocS2, hPeerS2⟩ := wave_boundary_winning_report_both_searching_le run hk2Le hEarlier hWin2
    have hCoreEq1 : trace1.localInstall.core = f := by
      have h := trace1.localInstall.coreAtObservation; rw [trace1.owner, hCore1] at h
      exact Option.some.inj h.symm
    have hCoreEq2 : trace2.localInstall.core = f := by
      have h := trace2.localInstall.coreAtObservation; rw [trace2.owner, hCore2] at h
      exact Option.some.inj h.symm
    have hWgt1 : W.weight trace1.parent = f :=
      (wave_boundary_winning_report_is_core_edge_le run distinct onePort hk1Le hEarlier forestA hFresh1 trace1).trans hCoreEq1
    have hWgt2 : W.weight trace2.parent = f :=
      (wave_boundary_winning_report_is_core_edge_le run distinct onePort hk2Le hEarlier forestA hFresh2 trace2).trans hCoreEq2
    have hGraphEdge (q : Port) : s(W.source q, W.target q) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨q, rfl, rfl⟩
    have hEdgeEq : s(W.source trace1.parent, W.target trace1.parent) =
        s(W.source trace2.parent, W.target trace2.parent) :=
      distinct (hGraphEdge _) (hGraphEdge _) (by simpa only [← W.correct_weight] using hWgt1.trans hWgt2.symm)
    rw [Sym2.eq_iff] at hEdgeEq
    have hp2Rev : trace2.parent = W.reverse trace1.parent := by
      rcases hEdgeEq with ⟨hS, _⟩ | ⟨hS, hT⟩
      · exact (hxEq (trace1.owner.symm.trans (hS.trans trace2.owner))).elim
      · exact onePort (hT.symm.trans (W.source_reverse _).symm) (hS.symm.trans (W.target_reverse _).symm)
    -- `x1` improves `trace1.value` at `k1`, and `x2` improves `trace2.value` at `k2`!
    obtain ⟨p1', v1, u1', tl1', ev1', hd1', par1', hNotS1', imp1'⟩ := hWin1
    obtain ⟨p2', v2, u2', tl2', ev2', hd2', par2', hNotS2', imp2'⟩ := hWin2
    have hWin1Copy : WinningParentReportAt r x1 k1 := ⟨p1', v1, u1', tl1', ev1', hd1', par1', hNotS1', imp1'⟩
    have hWin2Copy : WinningParentReportAt r x2 k2 := ⟨p2', v2, u2', tl2', ev2', hd2', par2', hNotS2', imp2'⟩
    have hv1Eq : v1 = trace1.value := by
      have hE := trace1.comparison; rw [trace1.owner] at hE
      have hH := trace1.head; rw [trace1.owner] at hH
      rw [hH] at hd1'; injection hd1' with hPair _; injection hPair with _ hPkt
      injection hPkt with hV; exact hV.symm
    have hv2Eq : v2 = trace2.value := by
      have hE := trace2.comparison; rw [trace2.owner] at hE
      have hH := trace2.head; rw [trace2.owner] at hH
      rw [hH] at hd2'; injection hd2' with hPair _; injection hPair with _ hPkt
      injection hPkt with hV; exact hV.symm
    rw [hv1Eq] at imp1'; rw [hv2Eq] at imp2'
    -- `trace1.peerSend` is a `Report` send by `x2` on `W.reverse trace1.parent = trace2.parent`,
    -- and `trace2.peerSend` is a `Report` send by `x1` on `W.reverse trace2.parent = trace1.parent`!
    have hSend1 : r.events.get? trace1.peerSend = some (.send trace2.parent (.report trace1.value), trace1.peerSendState) := by
      rw [hp2Rev]; exact trace1.peerSent
    have hSend2 : r.events.get? trace2.peerSend = some (.send trace1.parent (.report trace2.value), trace2.peerSendState) := by
      have h := trace2.peerSent; rwa [hp2Rev, W.reverse_reverse] at h
    -- Helper: for any `trace` with `hFresh`, `trace.localInstall.sent` comes from `absorb` or `announce` on `W.reverse trace.parent`
    -- (never `forward`, as proved in Case 1 of `wave_boundary_winning_report_is_core_edge`).
    -- Even better, prove `hPeerEqLoc` symmetrically for `(trace1, trace2)`: `trace2.peerInstall.installation = trace1.localInstall.installation`!
    have hPeerEqLoc : ∀ {y1 y2 m1 m2}
        (hm1Le : m1 ≤ a) (hm2Le : m2 ≤ a)
        (tr1 : WinningComparisonReportTrace W r y1 m1)
        (tr2 : WinningComparisonReportTrace W r y2 m2),
        FreshWinningPeerReportAt W r m1 →
        FreshWinningPeerReportAt W r m2 →
        (r.stateAt m1 (.inl y1)).level = l →
        (r.stateAt m2 (.inl y2)).level = l →
        tr2.parent = W.reverse tr1.parent →
        tr2.peerInstall.installation = tr1.localInstall.installation := by
      intro y1 y2 m1 m2 hm1Lt hm2Lt tr1 tr2 hFr1 hFr2 hL1 hL2 hRev
      have hSrc1 : W.source tr1.parent = y1 := tr1.owner
      have hSrc2 : W.source tr2.parent = y2 := tr2.owner
      have hTgt1 : W.target tr1.parent = y2 := by
        rw [← hSrc2, hRev, W.source_reverse]
      have hTgt2 : W.target tr2.parent = y1 := by
        rw [← hSrc1, hRev, W.target_reverse]
      have hLoc1Lt : tr1.localInstall.installation < m1 := tr1.localInstall.installedBeforeObservation
      have hPeer2SendLt : tr2.peerSend < m2 := tr2.sendBeforeDelivery.trans tr2.deliveryBeforeComparison
      have hPeer2InstLt : tr2.peerInstall.installation < m2 :=
        tr2.peerInstall.installedBeforeObservation.trans hPeer2SendLt
      have hPeer2SentLt : tr2.peerInstall.sentAt < m2 :=
        tr2.peerInstall.sendBeforeInstallation.trans hPeer2InstLt
      rcases lt_trichotomy tr2.peerInstall.installation tr1.localInstall.installation with hLt | hEq | hGt
      · -- `tr2.peerInstall.installation < tr1.localInstall.installation`:
        exfalso
        -- `tr2.peerSend < tr1.localInstall.installation` (else `tr1.localInstall` contradicts `tr2.peerInstall.epoch`).
        have hPeer2SendLtLoc1 : tr2.peerSend < tr1.localInstall.installation := by
          by_contra hGe
          have hNe : tr1.localInstall.installation ≠ tr2.peerSend := by
            intro hEq'
            obtain ⟨u_l, _, _, _, _, hEvL, _⟩ := tr1.localInstall.actual
            rw [hEq'] at hEvL; rw [tr2.peerSent] at hEvL; cases hEvL
          have hEp := tr2.peerInstall.epoch
          have hSrcRev2 : W.source (W.reverse tr2.parent) = y1 := by rw [W.source_reverse, hTgt2]
          rw [hSrcRev2] at hEp
          obtain ⟨u_l, l_l, f_l, m_l, tl_l, hEvL, hHdL⟩ := tr1.localInstall.actual
          rw [hSrc1] at hEvL hHdL
          exact hEp tr1.localInstall.installation (by omega) (by omega) u_l tr1.parent l_l f_l m_l tl_l hEvL hHdL
        -- `tr2.localInstall.sentAt < tr2.peerSend < tr1.localInstall.installation`!
        have hFr2' : tr2.localInstall.sentAt < tr2.peerSend := hFr2 y2 tr2
        have hStrictLoc1 : (r.stateAt tr1.localInstall.installation (.inl y1)).level < l := by
          have hEr := (inbox_occurrences_erase W.toLinks run y1 tr1.localInstall.installation).symm
          have hOcc := tr1.localInstall.installedHead; rw [hSrc1, hL1] at hOcc
          rw [hOcc, List.map_cons] at hEr
          exact strict_initiate_wave_strict_install run (hEarlier tr1.localInstall.installation (by omega)).wave hEr
        -- `tr2.localInstall.sent` is a send by `y1` on `tr1.parent` of `Initiate l`, while `level(sentAt, y1) < l`!
        -- Therefore `tr2.localInstall.sent` MUST be `announce` at `c_x1 < tr2.localInstall.sentAt`!
        have hSendLoc2 : r.events.get? tr2.localInstall.sentAt =
            some (.send tr1.parent (.initiate l tr2.localInstall.core tr2.localInstall.mode), tr2.localInstall.sentState) := by
          have h := tr2.localInstall.sent
          have hRev2 : W.reverse tr2.parent = tr1.parent := by rw [hRev, W.reverse_reverse]
          rw [hRev2, hSrc2, hL2] at h
          exact h
        obtain ⟨c_x1, hcx1Lt, u_cx1, hEvCx1, hWinCx1, hCauseCx1⟩ := sent_initiate_handler_cases run hSendLoc2
        rw [hSrc1] at hEvCx1 hWinCx1 hCauseCx1
        have hCx1Ann : ∃ tag2 tl_x1, (r.stateAt c_x1 (.inl y1)).inbox = (tr1.parent, .connect tag2) :: tl_x1 ∧
            CompletedConnect (W.incident y1) W.weight {r.stateAt c_x1 (.inl y1) with inbox := tl_x1} tr1.parent tag2 ∧
            l = (r.stateAt tr2.localInstall.sentAt (.inl y1)).level + 1 := by
          rcases hCauseCx1 with ⟨hEqL, _⟩ | ⟨tag2, tl_x1, hHdX1, hCompX1, hAbsOrAnnX1⟩
          · have hM := hMono y1 (by omega : tr2.localInstall.sentAt ≤ tr1.localInstall.installation) (by omega); omega
          · rcases hAbsOrAnnX1 with ⟨_, hEqL⟩ | ⟨_, hEqL, _, _⟩
            · have hM := hMono y1 (by omega : tr2.localInstall.sentAt ≤ tr1.localInstall.installation) (by omega); omega
            · exact ⟨tag2, tl_x1, hHdX1, hCompX1, hEqL⟩
        obtain ⟨tag2, tl_x1, hHdX1, hCompX1, hAnnLevX1⟩ := hCx1Ann
        have hSendP2 : r.events.get? tr2.peerInstall.sentAt =
            some (.send tr2.parent (.initiate (r.stateAt tr2.peerSend (.inl y1)).level
              tr2.peerInstall.core tr2.peerInstall.mode), tr2.peerInstall.sentState) := by
          have h := tr2.peerInstall.sent
          rw [W.reverse_reverse, W.source_reverse, hTgt2] at h; exact h
        have hCompP2 : (CompletedJoinGraph W r tr2.peerInstall.sentAt).Adj y1 y2 := by
          have hC := (hEarlier tr2.peerInstall.sentAt (by omega)).ext.boundary.completedInitiate
            tr2.parent _ _ _ _ hSendP2
          rw [hSrc2, hTgt2] at hC; exact hC.symm
        obtain ⟨h, hhLt, _, hCompH⟩ := completed_edge_has_first_service onePort
          (show (CompletedJoinGraph W r tr2.peerInstall.sentAt).Adj (W.source tr1.parent) (W.target tr1.parent) by
            rw [hSrc1, hTgt1]; exact hCompP2)
        have hLp2LtL : (r.stateAt tr2.peerSend (.inl y1)).level < l := by
          have hM := hMono y1 hPeer2SendLtLoc1.le (by omega); omega
        have hStrictP2 : (r.stateAt tr2.peerInstall.installation (.inl y1)).level < (r.stateAt tr2.peerSend (.inl y1)).level := by
          have hEr := (inbox_occurrences_erase W.toLinks run y1 tr2.peerInstall.installation).symm
          have hOcc := tr2.peerInstall.installedHead; rw [W.source_reverse, hTgt2] at hOcc
          rw [hOcc, List.map_cons] at hEr
          exact strict_initiate_wave_strict_install run (hEarlier tr2.peerInstall.installation (by omega)).wave hEr
        have hP2SentLtInst : tr2.peerInstall.sentAt < tr2.peerInstall.installation :=
          tr2.peerInstall.sendBeforeInstallation
        rcases hCompH with ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩
        · obtain ⟨c_y1, hcy1Lt, u_cy1, tag_y1, tl_y1, hEvCy1, hWinCy1, hHdY1, hCompY1, hAbsOrAnnY1⟩ :=
            winning_report_local_send_connect_completion run hm1Lt hEarlier hFr1 tr1
          rw [hTgt1] at hEvCy1 hWinCy1 hHdY1 hCompY1 hAbsOrAnnY1
          rw [hSrc1, hL1] at hWinCy1 hAbsOrAnnY1
          rw [← hRev] at hWinCy1 hHdY1 hCompY1 hAbsOrAnnY1
          rw [hTgt1] at evH headH hDoneH
          rw [← hRev] at headH hDoneH
          have hcy1EqH : c_y1 = h := completed_connect_index_unique run hEvCy1 hHdY1 hCompY1 evH headH hDoneH
          subst c_y1
          have hLevSp2Le : (r.stateAt tr2.peerInstall.sentAt (.inl y2)).level ≤ (r.stateAt tr2.peerSend (.inl y1)).level := by
            rcases sent_initiate_has_sender_level_or_successor run hSendP2 with hE | hS
            · rw [hSrc2] at hE; omega
            · rw [hSrc2] at hS; omega
          have hLevLoc1EqH : (r.stateAt tr1.localInstall.sentAt (.inl y2)).level = (r.stateAt h (.inl y2)).level :=
            connect_outbox_window_keeps_level run hcy1Lt hEvCy1 hHdY1 hWinCy1
          have hMonH := hMono y2 hhLt.le (by omega)
          rcases hAbsOrAnnY1 with ⟨_, hEqL⟩ | ⟨hTagGe, hEqL, _, _⟩
          · omega
          · obtain ⟨_, s_h, hshLt, _, _, hLevSh, _⟩ :=
              inbox_connect_has_level_witness run (hHdY1 ▸ List.mem_cons_self ..)
            rw [hTgt2] at hLevSh
            have hMonSh := hMono y1 (by omega : s_h ≤ tr2.peerInstall.installation) (by omega)
            omega
        · rw [W.target_reverse, hSrc1] at evH headH hDoneH
          rw [W.reverse_reverse] at headH hDoneH
          have hhEqCx1 : h = c_x1 := completed_connect_index_unique run evH headH hDoneH hEvCx1 hHdX1 hCompX1
          subst h
          have hLevLoc2EqCx1 : (r.stateAt tr2.localInstall.sentAt (.inl y1)).level = (r.stateAt c_x1 (.inl y1)).level :=
            connect_outbox_window_keeps_level run hcx1Lt hEvCx1 hHdX1 hWinCx1
          have hP2SentLtInst : tr2.peerInstall.sentAt < tr2.peerInstall.installation :=
            tr2.peerInstall.sendBeforeInstallation
          have hMonCx1 := hMono y1 (by omega : c_x1 ≤ tr2.peerInstall.installation) (by omega)
          omega
      · exact hEq
      · exfalso
        have hPostLoc1 : (r.stateAt (tr1.localInstall.installation + 1) (.inl y1)).level = l := by
          obtain ⟨u_l, l_l, f_l, m_l, tl_l, hEvL, hHdL⟩ := tr1.localInstall.actual
          rw [hSrc1] at hEvL hHdL
          have hEr := (inbox_occurrences_erase W.toLinks run y1 tr1.localInstall.installation).symm
          have hOcc := tr1.localInstall.installedHead; rw [hSrc1, hL1] at hOcc
          rw [hOcc, List.map_cons] at hEr
          rw [hHdL] at hEr; injection hEr with hPair _
          injection hPair with _ hPkt; injection hPkt with hLl _ _
          have hPost : r.stateAt (tr1.localInstall.installation + 1) = u_l := by simp only [Path.stateAt, hEvL]
          rw [hPost, service_head_effect run.2 hEvL hHdL, dispatch_initiate_sets_level, ← hLl]
        have hStrictP2 : (r.stateAt tr2.peerInstall.installation (.inl y1)).level < (r.stateAt tr2.peerSend (.inl y1)).level := by
          have hEr := (inbox_occurrences_erase W.toLinks run y1 tr2.peerInstall.installation).symm
          have hOcc := tr2.peerInstall.installedHead; rw [W.source_reverse, hTgt2] at hOcc
          rw [hOcc, List.map_cons] at hEr
          exact strict_initiate_wave_strict_install run (hEarlier tr2.peerInstall.installation (by omega)).wave hEr
        have hlLtLp2 : l < (r.stateAt tr2.peerSend (.inl y1)).level := by
          have hM := hMono y1 (by omega : tr1.localInstall.installation + 1 ≤ tr2.peerInstall.installation) (by omega)
          omega
        have hSendP2 : r.events.get? tr2.peerInstall.sentAt =
            some (.send tr2.parent (.initiate (r.stateAt tr2.peerSend (.inl y1)).level
              tr2.peerInstall.core tr2.peerInstall.mode), tr2.peerInstall.sentState) := by
          have h := tr2.peerInstall.sent
          rw [W.reverse_reverse, W.source_reverse, hTgt2] at h; exact h
        obtain ⟨c_y2, hcy2Lt, u_cy2, hEvCy2, hWinCy2, hCauseCy2⟩ := sent_initiate_handler_cases run hSendP2
        rw [hSrc2] at hEvCy2 hWinCy2 hCauseCy2
        have hMonP2 := hMono y2 hPeer2SentLt.le hm2Lt
        rcases hCauseCy2 with ⟨hEqLp2, _⟩ | ⟨tag_2, tl_y2, hHdY2, hCompY2, hAbsOrAnnY2⟩
        · omega
        · rcases hAbsOrAnnY2 with ⟨_, hEqLp2⟩ | ⟨hTag2Ge, hEqLp2, _, _⟩
          · omega
          · have hWakeLevY2 : (wake (W.incident y2) W.weight {r.stateAt c_y2 (.inl y2) with inbox := tl_y2}).level =
                (r.stateAt c_y2 (.inl y2)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_y2 y2 (sleeping_core_invariant.stateAt run c_y2 y2 hAsl))
            rw [hWakeLevY2] at hTag2Ge
            have hLevSp2EqCy2 : (r.stateAt tr2.peerInstall.sentAt (.inl y2)).level = (r.stateAt c_y2 (.inl y2)).level :=
              connect_outbox_window_keeps_level run hcy2Lt hEvCy2 hHdY2 hWinCy2
            obtain ⟨c_y1, hcy1Lt, u_cy1, tag_y1, tl_y1, hEvCy1, hWinCy1, hHdY1, hCompY1, hAbsOrAnnY1⟩ :=
              winning_report_local_send_connect_completion run hm1Lt hEarlier hFr1 tr1
            rw [hTgt1] at hEvCy1 hWinCy1 hHdY1 hCompY1 hAbsOrAnnY1
            rw [hSrc1, hL1] at hWinCy1 hAbsOrAnnY1
            rw [← hRev] at hWinCy1 hHdY1 hCompY1 hAbsOrAnnY1
            have hcy1EqCy2 : c_y1 = c_y2 :=
              completed_connect_index_unique run hEvCy1 hHdY1 hCompY1 hEvCy2 hHdY2 hCompY2
            subst c_y1
            have hTagEq : tag_y1 = tag_2 := by
              rw [hHdY1] at hHdY2; injection hHdY2 with hPair _
              injection hPair with _ hPkt; injection hPkt with hT
            have hLevLoc1EqCy2 : (r.stateAt tr1.localInstall.sentAt (.inl y2)).level = (r.stateAt c_y2 (.inl y2)).level :=
              connect_outbox_window_keeps_level run hcy1Lt hEvCy1 hHdY1 hWinCy1
            rcases hAbsOrAnnY1 with ⟨hLow1, _⟩ | ⟨_, hEqL, _, _⟩
            · omega
            · omega
    have hP2EqL1 : trace2.peerInstall.installation = trace1.localInstall.installation :=
      hPeerEqLoc hk1Le hk2Le trace1 trace2 hFresh1 hFresh2 hLev1 hLev2 hp2Rev
    have hP1EqL2 : trace1.peerInstall.installation = trace2.localInstall.installation :=
      hPeerEqLoc hk2Le hk1Le trace2 trace1 hFresh2 hFresh1 hLev2 hLev1 (by rw [hp2Rev, W.reverse_reverse])
    -- Now `a1` (from `searching_epoch_has_prior_report` on `trace1.localInstall`) equals `trace2.peerSend`,
    -- and `a2` (from `searching_epoch_has_prior_report` on `trace2.localInstall`) equals `trace1.peerSend`!
    obtain ⟨a1, ha1Lt, hLoc1LtA1, q1, val1, t1, hq1Src, hSendA1, _⟩ :=
      (show WinningParentReportAt r (W.source trace1.parent) k1 by rw [trace1.owner]; exact hWin1Copy).searching_epoch_has_prior_report
        run trace1.localInstall hLocS1
    obtain ⟨a2, ha2Lt, hLoc2LtA2, q2, val2, t2, hq2Src, hSendA2, _⟩ :=
      (show WinningParentReportAt r (W.source trace2.parent) k2 by rw [trace2.owner]; exact hWin2Copy).searching_epoch_has_prior_report
        run trace2.localInstall hLocS2
    have hNoInstA1K1 : NoInstallation r x1 (a1 + 1) k1 := by
      have hEp := trace1.localInstall.epoch; rw [trace1.owner] at hEp
      exact fun z hz1 hz2 => hEp z (by omega) hz2
    have hNoInstA2K2 : NoInstallation r x2 (a2 + 1) k2 := by
      have hEp := trace2.localInstall.epoch; rw [trace2.owner] at hEp
      exact fun z hz1 hz2 => hEp z (by omega) hz2
    have hVal1Eq : (r.stateAt k1 (.inl x1)).bestWeight = val1 := by
      have h := reported_minimum_eq_of_wave_boundary run hk1Le ha1Lt.le hEarlier hSendA1 (by rwa [hq1Src, trace1.owner])
      rwa [hq1Src, trace1.owner] at h
    have hVal2Eq : (r.stateAt k2 (.inl x2)).bestWeight = val2 := by
      have h := reported_minimum_eq_of_wave_boundary run hk2Le ha2Lt.le hEarlier hSendA2 (by rwa [hq2Src, trace2.owner])
      rwa [hq2Src, trace2.owner] at h
    have hPeer2LtK2 : trace2.peerSend < k2 := trace2.sendBeforeDelivery.trans trace2.deliveryBeforeComparison
    have hPeer1LtK1 : trace1.peerSend < k1 := trace1.sendBeforeDelivery.trans trace1.deliveryBeforeComparison
    have hLoc1LtPeer2 : trace1.localInstall.installation < trace2.peerSend := by
      rw [← hP2EqL1]; exact trace2.peerInstall.installedBeforeObservation
    have hLoc2LtPeer1 : trace2.localInstall.installation < trace1.peerSend := by
      rw [← hP1EqL2]; exact trace1.peerInstall.installedBeforeObservation
    have ha1EqPeer2 : a1 = trace2.peerSend := by
      have hEp1 := trace1.localInstall.epoch; rw [trace1.owner] at hEp1
      have hEp2 := trace2.peerInstall.epoch
      have hSrcRev2 : W.source (W.reverse trace2.parent) = x1 := by
        rw [hp2Rev, W.reverse_reverse, trace1.owner]
      rw [hSrcRev2, hP2EqL1] at hEp2
      rcases lt_trichotomy a1 trace2.peerSend with hLt | hEq | hGt
      · exfalso
        exact no_second_report_without_installation run hSendA1 hSend2 (by rw [hq1Src]) hLt
          (by rw [hq1Src, trace1.owner]; exact fun z hz1 hz2 => hEp2 z (by omega) hz2)
          (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
          (fun actor z hz deb => (hEarlier z (by omega)).ext.boundary.origins actor deb)
      · exact hEq
      · exfalso
        exact no_second_report_without_installation run hSend2 hSendA1 (by rw [hq1Src]) hGt
          (by rw [trace1.owner]; exact fun z hz1 hz2 => hEp1 z (by omega) (by omega))
          (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
          (fun actor z hz deb => (hEarlier z (by omega)).ext.boundary.origins actor deb)
    have ha2EqPeer1 : a2 = trace1.peerSend := by
      have hEp2 := trace2.localInstall.epoch; rw [trace2.owner] at hEp2
      have hEp1 := trace1.peerInstall.epoch
      have hSrcRev1 : W.source (W.reverse trace1.parent) = x2 := by
        rw [← hp2Rev, trace2.owner]
      rw [hSrcRev1, hP1EqL2] at hEp1
      rcases lt_trichotomy a2 trace1.peerSend with hLt | hEq | hGt
      · exfalso
        exact no_second_report_without_installation run hSendA2 hSend1 (by rw [hq2Src]) hLt
          (by rw [hq2Src, trace2.owner]; exact fun z hz1 hz2 => hEp1 z (by omega) hz2)
          (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
          (fun actor z hz deb => (hEarlier z (by omega)).ext.boundary.origins actor deb)
      · exact hEq
      · exfalso
        exact no_second_report_without_installation run hSend1 hSendA2 (by rw [hq2Src]) hGt
          (by rw [trace2.owner]; exact fun z hz1 hz2 => hEp2 z (by omega) (by omega))
          (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
          (fun actor z hz deb => (hEarlier z (by omega)).ext.boundary.origins actor deb)
    have hVal1EqTr2 : val1 = trace2.value := by
      rw [ha1EqPeer2] at hSendA1; rw [hSend2] at hSendA1
      injection hSendA1 with hPair; injection hPair with hAct _
      injection hAct with _ hPkt; injection hPkt with hV; exact hV.symm
    have hVal2EqTr1 : val2 = trace1.value := by
      rw [ha2EqPeer1] at hSendA2; rw [hSend1] at hSendA2
      injection hSendA2 with hPair; injection hPair with hAct _
      injection hAct with _ hPkt; injection hPkt with hV; exact hV.symm
    rw [hVal1Eq, hVal1EqTr2] at imp1'
    rw [hVal2Eq, hVal2EqTr1] at imp2'
    cases hV1 : trace1.value <;> cases hV2 : trace2.value <;>
      simp [improves, hV1, hV2] at imp1' imp2'
    omega

theorem wave_boundary_at_most_one_winning_report_per_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f x1 x2 k1 k2}
    (hk1Lt : k1 < a) (hk2Lt : k2 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh1 : FreshWinningPeerReportAt W r k1)
    (hFresh2 : FreshWinningPeerReportAt W r k2)
    (hWin1 : WinningParentReportAt r x1 k1)
    (hWin2 : WinningParentReportAt r x2 k2)
    (hLev1 : (r.stateAt k1 (.inl x1)).level = l)
    (hLev2 : (r.stateAt k2 (.inl x2)).level = l)
    (hCore1 : (r.stateAt k1 (.inl x1)).core = some f)
    (hCore2 : (r.stateAt k2 (.inl x2)).core = some f) :
    x1 = x2 ∧ k1 = k2 :=
  wave_boundary_at_most_one_winning_report_per_core_le run distinct onePort hk1Lt.le hk2Lt.le
    hEarlier forestA hFresh1 hFresh2 hWin1 hWin2 hLev1 hLev2 hCore1 hCore2


end DistributedAlgorithms.GHS.Protocol

