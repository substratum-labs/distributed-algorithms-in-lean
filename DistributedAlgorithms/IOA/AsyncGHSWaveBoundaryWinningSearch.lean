import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryNoException
import DistributedAlgorithms.IOA.AsyncGHSWinningReportProbeCoverage
import DistributedAlgorithms.IOA.AsyncGHSWinningReportSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private def QuietEmptyBest (s : State Port) : Prop :=
  s.phase ≠ .asleep ∧ s.phase ≠ .searching ∧ s.testing = none ∧
    s.reportsDue = 0 ∧ s.bestWeight = none

private lemma quiet_empty_best_step
    (run : r.IsExecution (network W.toLinks)) {m i}
    (hInv : QuietEmptyBest (r.stateAt m (.inl i)))
    (hNoInst : ∀ u p l f mode tail, r.events.get? m = some (.internal i (), u) →
      (r.stateAt m (.inl i)).inbox ≠ (p, .initiate l f mode) :: tail)
    (hCounts : ProbeMessageInvariant W.toLinks (r.stateAt m))
    (hCountsBefore : ∀ k < m, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (hOrigins : ∀ actor k, k ≤ m → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k)) :
    QuietEmptyBest (r.stateAt (m + 1) (.inl i)) := by
  cases hEv : r.events.get? m with
  | none => simpa [Path.stateAt, hEv] using hInv
  | some next =>
    obtain ⟨act, u⟩ := next
    have hPost : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
    rw [hPost]
    have hPart := (run.2 m act u hEv).2 (.inl i)
    unfold Participates at hPart
    split at hPart
    · exact hPart.symm ▸ hInv
    · have hLocal : localStep W.toLinks i (r.stateAt m (.inl i)) act (u (.inl i)) := hPart
      cases act with
      | send e pkt =>
        rcases hLocal with ⟨_, _, _, _, hEq⟩
        exact hEq ▸ hInv
      | receive e pkt =>
        rcases hLocal with ⟨_, hEq⟩
        have hEq' : (u (.inl i) : State Port) =
            {r.stateAt m (.inl i) with inbox := (r.stateAt m (.inl i)).inbox ++ [(W.reverse e, pkt)]} := hEq
        rw [hEq']; exact hInv
      | invoke j _ =>
        rcases hLocal with ⟨rfl, hEq⟩
        have hEq' : (u (.inl j) : State Port) = wakeInput W.toLinks j (r.stateAt m (.inl j)) := hEq
        rw [hEq']; unfold wakeInput
        by_cases hSt : (r.stateAt m (.inl j)).stopped = true
        · simp [hSt, hInv]
        · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake, hInv.1, ↓reduceIte]
          exact hInv
      | respond j y => exact nomatch y
      | stop j =>
        rcases hLocal with ⟨_, hEq⟩
        exact hEq ▸ hInv
      | internal j x =>
        cases x
        obtain ⟨rfl, _, _, hNonEmpty, _, _⟩ := hLocal
        cases hInb : (r.stateAt m (.inl j)).inbox with
        | nil => exact (hNonEmpty hInb).elim
        | cons hd tail =>
          obtain ⟨p, pkt⟩ := hd
          have hDisp : (u (.inl j) : State Port) =
              dispatch (W.incident j) W.weight {r.stateAt m (.inl j) with inbox := tail} p pkt :=
            service_head_effect run.2 hEv hInb
          rw [hDisp]
          have hWakeEq : wake (W.incident j) W.weight {r.stateAt m (.inl j) with inbox := tail} =
              {r.stateAt m (.inl j) with inbox := tail} := by
            unfold wake; simp [hInv.1]
          cases pkt with
          | initiate l f mode =>
            exact (hNoInst u p l f mode tail hEv hInb).elim
          | connect l =>
            simp only [dispatch, receiveConnect, hWakeEq]
            split
            · cases (r.stateAt m (.inl j)).core with
              | none => exact hInv
              | some f =>
                simp only [hInv.2.1, ↓reduceIte]
                exact hInv
            · split
              · exact hInv
              · exact hInv
          | test l f =>
            simp only [dispatch, receiveTest, hWakeEq]
            split
            · exact hInv
            · split
              · exact hInv
              · simp only [hInv.2.2.1, reduceCtorEq, ↓reduceIte]
                unfold emit rejectBasic
                split <;> exact ⟨hInv.1, hInv.2.1, rfl, hInv.2.2.2.1, hInv.2.2.2.2⟩
          | accept =>
            have hSlot := (buffered_test_reply_matches W.toLinks run m
              (hInb ▸ List.mem_cons_self ..) rfl hCounts).2
            rw [hInv.2.2.1] at hSlot
            cases hSlot
          | reject =>
            have hSlot := (buffered_test_reply_matches W.toLinks run m
              (hInb ▸ List.mem_cons_self ..) rfl hCounts).2
            rw [hInv.2.2.1] at hSlot
            cases hSlot
          | report w =>
            simp only [dispatch, receiveReport]
            by_cases hPar : (r.stateAt m (.inl j)).parent ≠ some p
            · exfalso
              have hPos := counted_origins_exclude_zero_debit run hCountsBefore
                (fun actor k hk => hOrigins actor k hk) ⟨p, w, u, tail, hEv, hInb, hPar⟩
              exact (Nat.ne_of_gt hPos) hInv.2.2.2.1
            · simp only [hPar, ↓reduceIte, hInv.2.1, hInv.2.2.2.2, improves, Bool.false_eq_true]
              split
              · exact ⟨by simp, by simp, hInv.2.2.1, hInv.2.2.2.1, rfl⟩
              · exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, rfl⟩
          | changeRoot =>
            simp only [dispatch, followBest]
            cases (r.stateAt m (.inl j)).bestHop with
            | none => exact hInv
            | some q =>
              by_cases hBr : (r.stateAt m (.inl j)).status q = .branch
              · simp only [hBr, ↓reduceIte]; exact hInv
              · simp only [hBr, ↓reduceIte]; exact hInv

/-- Under `∀ b < a, WaveBoundaryCertificate W r b`, for any winning parent
report `WinningParentReportAt r root_w k_w` at `k_w < a`, its
`WinningComparisonReportTrace` has BOTH `localInstall.mode = .searching` and
`peerInstall.mode = .searching`. -/
theorem wave_boundary_winning_report_both_searching_le
    (run : r.IsExecution (network W.toLinks)) {a root_w k_w}
    (hkLe : k_w ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (winner : WinningParentReportAt r root_w k_w) :
    ∃ trace : WinningComparisonReportTrace W r root_w k_w,
      trace.localInstall.mode = .searching ∧
      trace.peerInstall.mode = .searching := by
  obtain ⟨trace⟩ := winner.has_comparison_report_trace run
  -- 1. Peer installation must be `.searching` (by `settled_report_inherits_work` + `QuietSettledWaveAt`).
  have hPeerSearch : trace.peerInstall.mode = .searching := by
    cases hMode : trace.peerInstall.mode with
    | searching => rfl
    | settled =>
      exfalso
      have hPeerSendLt : trace.peerSend < a :=
        (trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison).trans_le hkLe
      have hInh := trace.peerInstall.settled_report_inherits_work run hMode trace.peerSent
        (fun k hk => (hEarlier k (hk.trans hPeerSendLt)).ext.boundary.counts)
        (fun actor k hk deb => (hEarlier k (hk.trans hPeerSendLt)).ext.boundary.origins actor deb)
      have hInstLt : trace.peerInstall.installation < a :=
        trace.peerInstall.installedBeforeObservation.trans hPeerSendLt
      obtain ⟨u_p, l_p, f_p, m_p, tl_p, hInstEv, _⟩ := trace.peerInstall.actual
      have hHead := (inbox_occurrences_erase W.toLinks run
        (W.source (W.reverse trace.parent)) trace.peerInstall.installation).symm
      rw [trace.peerInstall.installedHead, hMode, List.map_cons] at hHead
      have hQuiet := (hEarlier trace.peerInstall.installation hInstLt).ext.quietWave
        (W.source (W.reverse trace.parent)) (W.reverse trace.parent)
        _ _ u_p _ hInstEv hHead
      rcases hInh with hTest | hDue
      · exact hTest hQuiet.1
      · omega
  -- 2. Local installation must be `.searching` (by `QuietSettledWaveAt` + `quiet_empty_best_step`).
  have hLocalSearch : trace.localInstall.mode = .searching := by
    cases hMode : trace.localInstall.mode with
    | searching => rfl
    | settled =>
      exfalso
      have hInstLt : trace.localInstall.installation < k_w :=
        trace.localInstall.installedBeforeObservation
      obtain ⟨u_l, l_l, f_l, m_l, tl_l, hInstEv, _⟩ := trace.localInstall.actual
      have hHead := (inbox_occurrences_erase W.toLinks run
        (W.source trace.parent) trace.localInstall.installation).symm
      rw [trace.localInstall.installedHead, hMode, List.map_cons] at hHead
      have hQuiet := (hEarlier trace.localInstall.installation (hInstLt.trans_le hkLe)).ext.quietWave
        (W.source trace.parent) trace.parent _ _ u_l _ hInstEv hHead
      have hStart : QuietEmptyBest (r.stateAt (trace.localInstall.installation + 1) (.inl (W.source trace.parent))) := by
        have hPost : r.stateAt (trace.localInstall.installation + 1) = u_l := by
          simp only [Path.stateAt, hInstEv]
        rw [hPost, service_head_effect run.2 hInstEv hHead]
        simp [QuietEmptyBest, dispatch, receiveInitiate, hQuiet.1, hQuiet.2]
      have hPersist : ∀ d, trace.localInstall.installation + 1 + d ≤ k_w →
          QuietEmptyBest (r.stateAt (trace.localInstall.installation + 1 + d) (.inl (W.source trace.parent))) := by
        intro d
        induction d with
        | zero => intro _; exact hStart
        | succ d ih =>
          intro hd
          have hmLt : trace.localInstall.installation + 1 + d < k_w := by omega
          exact quiet_empty_best_step run (ih (by omega))
            (fun u p l f mode tail ev head =>
              trace.localInstall.epoch (trace.localInstall.installation + 1 + d)
                (by omega) hmLt u p l f mode tail ev head)
            (hEarlier _ (hmLt.trans_le hkLe)).ext.boundary.counts
            (fun z hz => (hEarlier z ((hz.trans hmLt).trans_le hkLe)).ext.boundary.counts)
            (fun actor z hz deb => (hEarlier z ((hz.trans_lt hmLt).trans_le hkLe)).ext.boundary.origins actor deb)
      have hAtK := hPersist (k_w - (trace.localInstall.installation + 1)) (by omega)
      have hSub : trace.localInstall.installation + 1 + (k_w - (trace.localInstall.installation + 1)) = k_w := by omega
      rw [hSub] at hAtK
      -- `winner` requires `improves bestWeight value = true`, contradicting `bestWeight = none`!
      obtain ⟨p_w, v_w, u_w, tl_w, ev_w, hd_w, _par_w, _ns_w, hImpr⟩ := winner
      rw [trace.owner] at hAtK
      rw [hAtK.2.2.2.2] at hImpr
      simp [improves] at hImpr
  exact ⟨trace, hLocalSearch, hPeerSearch⟩

theorem wave_boundary_winning_report_both_searching
    (run : r.IsExecution (network W.toLinks)) {a root_w k_w}
    (hkLt : k_w < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (winner : WinningParentReportAt r root_w k_w) :
    ∃ trace : WinningComparisonReportTrace W r root_w k_w,
      trace.localInstall.mode = .searching ∧
      trace.peerInstall.mode = .searching :=
  wave_boundary_winning_report_both_searching_le run hkLt.le hEarlier winner

/-- For an execution `run` with distinct edge weights (`distinct`) and unique
oriented ports (`onePort`), under `∀ b < a, WaveBoundaryCertificate W r b` and
acyclic `BranchGraph W (r.stateAt a)`, for any `WinningParentReportAt r root_w k_w`
with `k_w < a`, any `m` (`k_w ≤ m ≤ a`), and any node `v` reachable from
`root_w` in `CompletedJoinGraph W r m`, there exists a
`WinningComparisonReportTrace W r root_w k_w` (with both installations in
`.searching` mode) such that, letting
`anchor := min trace.localInstall.installation trace.peerInstall.installation`,
EITHER `v` already sent a searching `.report` at some `b ≤ k_w` on a port `q`
with `W.source q = v` (witnessed by a `SearchingReportSnapshot W r q b r_tgt m_tgt`)
with `anchor ≤ report.installed.installation` and `level(b, v)` matching either
`root_w`'s level at `k_w` or the peer's level at `trace.peerSend`, OR there is
a `SearchReportFrontier W r m v r_tgt m_tgt` with `front.reportAt ≤ k_w`,
`anchor ≤ front.snapshot.installed.installation`, and `level(front.reportAt)`
matching one of those two side levels. -/
theorem wave_boundary_winning_report_covers_node_or_frontier_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root_w k_w m v}
    (hkLe : k_w ≤ a) (hkm : k_w ≤ m) (hma : m ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (winner : WinningParentReportAt r root_w k_w)
    (hReach : (CompletedJoinGraph W r m).Reachable root_w v) :
    ∃ trace : WinningComparisonReportTrace W r root_w k_w,
      trace.localInstall.mode = .searching ∧
      trace.peerInstall.mode = .searching ∧
      let anchor := min trace.localInstall.installation trace.peerInstall.installation
      (∃ b ≤ k_w, ∃ q, W.source q = v ∧
        ∃ r_tgt m_tgt, ∃ report : SearchingReportSnapshot W r q b r_tgt m_tgt,
          ((r_tgt = root_w ∧ m_tgt = k_w) ∨
            (r_tgt = W.target trace.parent ∧ m_tgt = trace.peerSend)) ∧
          anchor ≤ report.installed.installation ∧
          ((r.stateAt b (.inl v)).level = (r.stateAt k_w (.inl root_w)).level ∨
           (r.stateAt b (.inl v)).level = (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level)) ∨
      (∃ r_tgt m_tgt, ∃ front : SearchReportFrontier W r m v r_tgt m_tgt,
        ((r_tgt = root_w ∧ m_tgt = k_w) ∨
          (r_tgt = W.target trace.parent ∧ m_tgt = trace.peerSend)) ∧
        front.reportAt ≤ k_w ∧
        anchor ≤ front.snapshot.installed.installation ∧
        ((r.stateAt front.reportAt (.inl (W.source front.parent))).level =
            (r.stateAt k_w (.inl root_w)).level ∨
         (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
            (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level)) := by
  obtain ⟨trace, hLocS, hPeerS⟩ :=
    wave_boundary_winning_report_both_searching_le run hkLe hEarlier winner
  refine ⟨trace, hLocS, hPeerS, ?_⟩
  -- Build the local `SearchingReportSnapshot` at `a_loc < k_w` and peer `SearchingReportSnapshot` at `trace.peerSend < k_w`.
  have hWinSrc : WinningParentReportAt r (W.source trace.parent) k_w := by
    rw [trace.owner]; exact winner
  obtain ⟨a_loc, haLocLt, hLocInstLt, q_loc, v_loc, u_loc, hqLocSrc, hLocSent, hLocRet⟩ :=
    hWinSrc.searching_epoch_has_prior_report run trace.localInstall hLocS
  -- Wait: `q_loc = trace.parent` since `sent_report_uses_parent` + `NoInstallation` keeps `parent = some trace.parent`!
  have hqLocEq : q_loc = trace.parent := by
    have hParAtLoc := sent_report_uses_parent run hLocSent
    -- `NoInstallation` from `trace.localInstall.installation + 1` to `k_w` keeps `parent` constant!
    have hNoInstLoc : NoInstallation r (W.source trace.parent) a_loc k_w :=
      fun z hlo hhi => trace.localInstall.epoch z (by omega) hhi
    have hParConst : ∀ d, a_loc + d ≤ k_w →
        (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).parent =
          (r.stateAt a_loc (.inl (W.source trace.parent))).parent := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hStepEq : (r.stateAt (a_loc + d + 1) (.inl (W.source trace.parent))).parent =
            (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).parent := by
          cases hEv : r.events.get? (a_loc + d) with
          | none => simp [Path.stateAt, hEv]
          | some next =>
            obtain ⟨act, u⟩ := next
            have hPost : r.stateAt (a_loc + d + 1) = u := by simp only [Path.stateAt, hEv]
            rw [hPost]
            have hP := (run.2 (a_loc + d) act u hEv).2 (.inl (W.source trace.parent))
            unfold Participates at hP
            split at hP
            · rw [← hP]
            · exact (local_noninstall_keeps_metadata hP
                (sleeping_core_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (coreless_level_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (fun p' l' f' m' tl' hAct hHd => by
                  rw [hAct] at hEv
                  exact hNoInstLoc (a_loc + d) (by omega) (by omega) u p' l' f' m' tl' hEv hHd)).2.2
        exact hStepEq.trans (ih (by omega))
    have hAtK := hParConst (k_w - a_loc) (by omega)
    have hSub : a_loc + (k_w - a_loc) = k_w := by omega
    rw [hSub, trace.observedParent, ← hqLocSrc, hParAtLoc] at hAtK
    exact Option.some.inj hAtK.symm
  subst hqLocEq
  -- Also `level` at `a_loc` equals `level` at `k_w` (since `NoInstallation` on `[a_loc, k_w)`).
  have hLevLocEq : (r.stateAt a_loc (.inl (W.source trace.parent))).level =
      (r.stateAt k_w (.inl root_w)).level := by
    have hNoInstLoc : NoInstallation r (W.source trace.parent) a_loc k_w :=
      fun z hlo hhi => trace.localInstall.epoch z (by omega) hhi
    have hConst : ∀ d, a_loc + d ≤ k_w →
        (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).level =
          (r.stateAt a_loc (.inl (W.source trace.parent))).level := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hStepEq : (r.stateAt (a_loc + d + 1) (.inl (W.source trace.parent))).level =
            (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).level := by
          cases hEv : r.events.get? (a_loc + d) with
          | none => simp [Path.stateAt, hEv]
          | some next =>
            obtain ⟨act, u⟩ := next
            have hPost : r.stateAt (a_loc + d + 1) = u := by simp only [Path.stateAt, hEv]
            rw [hPost]
            have hP := (run.2 (a_loc + d) act u hEv).2 (.inl (W.source trace.parent))
            unfold Participates at hP
            split at hP
            · rw [← hP]
            · exact (local_noninstall_keeps_metadata hP
                (sleeping_core_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (coreless_level_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (fun p' l' f' m' tl' hAct hHd => by
                  rw [hAct] at hEv
                  exact hNoInstLoc (a_loc + d) (by omega) (by omega) u p' l' f' m' tl' hEv hHd)).2.1
        exact hStepEq.trans (ih (by omega))
    have hAtK := hConst (k_w - a_loc) (by omega)
    have hSub : a_loc + (k_w - a_loc) = k_w := by omega
    rw [hSub] at hAtK
    calc (r.stateAt a_loc (.inl (W.source trace.parent))).level
        = (r.stateAt k_w (.inl (W.source trace.parent))).level := hAtK.symm
      _ = (r.stateAt k_w (.inl root_w)).level := by rw [trace.owner]
  have hLevLocSrc : (r.stateAt a_loc (.inl (W.source trace.parent))).level =
      (r.stateAt k_w (.inl (W.source trace.parent))).level := by
    rw [hLevLocEq, trace.owner]
  have hCoreLocSrc : (r.stateAt a_loc (.inl (W.source trace.parent))).core =
      (r.stateAt k_w (.inl (W.source trace.parent))).core := by
    have hNoInstLoc : NoInstallation r (W.source trace.parent) a_loc k_w :=
      fun z hlo hhi => trace.localInstall.epoch z (by omega) hhi
    have hConst : ∀ d, a_loc + d ≤ k_w →
        (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).core =
          (r.stateAt a_loc (.inl (W.source trace.parent))).core := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hStepEq : (r.stateAt (a_loc + d + 1) (.inl (W.source trace.parent))).core =
            (r.stateAt (a_loc + d) (.inl (W.source trace.parent))).core := by
          cases hEv : r.events.get? (a_loc + d) with
          | none => simp [Path.stateAt, hEv]
          | some next =>
            obtain ⟨act, u⟩ := next
            have hPost : r.stateAt (a_loc + d + 1) = u := by simp only [Path.stateAt, hEv]
            rw [hPost]
            have hP := (run.2 (a_loc + d) act u hEv).2 (.inl (W.source trace.parent))
            unfold Participates at hP
            split at hP
            · rw [← hP]
            · exact (local_noninstall_keeps_metadata hP
                (sleeping_core_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (coreless_level_invariant.stateAt run (a_loc + d) (W.source trace.parent))
                (fun p' l' f' m' tl' hAct hHd => by
                  rw [hAct] at hEv
                  exact hNoInstLoc (a_loc + d) (by omega) (by omega) u p' l' f' m' tl' hEv hHd)).1
        exact hStepEq.trans (ih (by omega))
    have hAtK := hConst (k_w - a_loc) (by omega)
    have hSub : a_loc + (k_w - a_loc) = k_w := by omega
    rw [hSub] at hAtK
    exact hAtK.symm
  -- Build `locSnap : SearchingReportSnapshot W r trace.parent a_loc (W.source trace.parent) k_w`.
  let hLocInstAtA : ParentInstallation W.toLinks r a_loc trace.parent :=
    { sentAt := trace.localInstall.sentAt
      delivery := trace.localInstall.delivery
      installation := trace.localInstall.installation
      core := trace.localInstall.core
      mode := trace.localInstall.mode
      sentState := trace.localInstall.sentState
      deliveryLabels := trace.localInstall.deliveryLabels
      sendBeforeInstallation := trace.localInstall.sendBeforeInstallation
      deliveryBeforeInstallation := trace.localInstall.deliveryBeforeInstallation
      installedBeforeObservation := hLocInstLt
      sent := hLevLocSrc.symm ▸ trace.localInstall.sent
      ordinal := trace.localInstall.ordinal
      installedHead := hLevLocSrc.symm ▸ trace.localInstall.installedHead
      actual := trace.localInstall.actual
      coreAtObservation := hCoreLocSrc.trans trace.localInstall.coreAtObservation
      epoch := fun z hlo hhi => trace.localInstall.epoch z hlo (hhi.trans haLocLt) }
  let locSnap : SearchingReportSnapshot W r trace.parent a_loc (W.source trace.parent) k_w :=
    { value := v_loc
      sendState := u_loc
      sent := hLocSent
      installed := hLocInstAtA
      searching := hLocS
      returned := hLocRet }
  -- Build `peerSnap : SearchingReportSnapshot W r (W.reverse trace.parent) trace.peerSend (W.source (W.reverse trace.parent)) trace.peerSend`.
  have hPeerSendLt : trace.peerSend < k_w :=
    trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
  let peerSnap : SearchingReportSnapshot W r (W.reverse trace.parent) trace.peerSend
      (W.source (W.reverse trace.parent)) trace.peerSend :=
    { value := trace.value
      sendState := trace.peerSendState
      sent := trace.peerSent
      installed := trace.peerInstall
      searching := hPeerS
      returned := ReportReturnPath.refl _ _ }
  -- Split `CompletedJoinGraph W r m` at the edge `s(W.source trace.parent, W.target trace.parent)`!
  have hAdjM : (CompletedJoinGraph W r m).Adj (W.source trace.parent) (W.target trace.parent) := by
    have hSentP := trace.localInstall.sent
    have hSendLt : trace.localInstall.sentAt < a :=
      (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation).trans_le hkLe
    have hAdjS := (hEarlier trace.localInstall.sentAt hSendLt).ext.boundary.completedInitiate
      _ _ _ _ _ hSentP
    have hLeM : trace.localInstall.sentAt ≤ m :=
      ((trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation).trans_le hkm).le
    have hAdjM' := completed_join_graph_mono W hLeM hAdjS
    simpa only [W.source_reverse, W.target_reverse] using hAdjM'.symm
  have hForestM : (CompletedJoinGraph W r m).IsAcyclic :=
    (forestA.anti (branch_graph_mono W run.2 hma)).anti (completed_join_graph_le_branch W run m)
  have hCutReach :
      ((CompletedJoinGraph W r m).deleteEdges {s(W.source trace.parent, W.target trace.parent)}).Reachable
        (W.source trace.parent) v ∨
      ((CompletedJoinGraph W r m).deleteEdges {s(W.source trace.parent, W.target trace.parent)}).Reachable
        (W.target trace.parent) v := by
    have hR : (CompletedJoinGraph W r m).Reachable (W.source trace.parent) v := by
      rw [trace.owner]; exact hReach
    obtain ⟨w⟩ := hR
    have hWalkSplit : ∀ {u1 u2 : Node} (p : (CompletedJoinGraph W r m).Walk u1 u2),
        (((CompletedJoinGraph W r m).deleteEdges {s(W.source trace.parent, W.target trace.parent)}).Reachable u1 u2) ∨
        (((CompletedJoinGraph W r m).deleteEdges {s(W.source trace.parent, W.target trace.parent)}).Reachable
          (W.source trace.parent) u2) ∨
        (((CompletedJoinGraph W r m).deleteEdges {s(W.source trace.parent, W.target trace.parent)}).Reachable
          (W.target trace.parent) u2) := by
      intro u1 u2 p
      induction p with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons x y z hxy rest ih =>
        rcases ih with hYZ | hSrcZ | hTgtZ
        · by_cases hCutEdge : s(x, y) = s(W.source trace.parent, W.target trace.parent)
          · rcases Sym2.eq_iff.mp hCutEdge with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inr hYZ)
            · exact Or.inr (Or.inl hYZ)
          · have hAdjDel : ((CompletedJoinGraph W r m).deleteEdges
                {s(W.source trace.parent, W.target trace.parent)}).Adj x y :=
              ⟨hxy, fun hF => hCutEdge (by simpa [SimpleGraph.fromEdgeSet_adj] using hF.1)⟩
            exact Or.inl (hAdjDel.reachable.trans hYZ)
        · exact Or.inr (Or.inl hSrcZ)
        · exact Or.inr (Or.inr hTgtZ)
    rcases hWalkSplit w with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr h3
  -- Follow `CompletedSearchPath` on whichever side `v` lies!
  rcases hCutReach with hLeft | hRight
  · have hPath := CompletedSearchPath.of_reachable_without_parent hForestM hAdjM hLeft
    have hForestLoc : (BranchGraph W (r.stateAt a_loc)).IsAcyclic :=
      forestA.anti (branch_graph_mono W run.2 (haLocLt.trans_le hkLe).le)
    have hLinkedLoc : InitiatesUseCompletedLinks W r a_loc :=
      fun z hz => (hEarlier z (hz.trans (haLocLt.trans_le hkLe))).ext.boundary.completedInitiate
    rcases locSnap.follow_completed_path_with_order_or_frontier run distinct onePort hPath
        hForestLoc hLinkedLoc
        (fun h hh => (hEarlier h (hh.trans (haLocLt.trans_le hkLe))).ext.boundary.counts)
        (fun actor h hh deb => (hEarlier h (hh.trans (haLocLt.trans_le hkLe))).ext.boundary.origins actor deb) with
      ⟨b, hbLe, q, hqSrc, rep, hInstLe, hLevEq⟩ | ⟨front, hRepLe, hInstLe, _, hLevEq⟩
    · left
      refine ⟨b, hbLe.trans haLocLt.le, q, hqSrc, W.source trace.parent, k_w, rep,
        Or.inl ⟨trace.owner, rfl⟩, (min_le_left _ _).trans hInstLe, Or.inl ?_⟩
      rw [← hqSrc, hLevEq, hLevLocEq]
    · right
      refine ⟨W.source trace.parent, k_w, front, Or.inl ⟨trace.owner, rfl⟩,
        hRepLe.trans haLocLt.le, (min_le_left _ _).trans hInstLe, Or.inl ?_⟩
      rw [hLevEq, hLevLocEq]
  · have hAdjMRev : (CompletedJoinGraph W r m).Adj (W.source (W.reverse trace.parent))
        (W.target (W.reverse trace.parent)) := by
      simpa only [W.source_reverse, W.target_reverse] using hAdjM.symm
    have hRightRev : ((CompletedJoinGraph W r m).deleteEdges
        {s(W.source (W.reverse trace.parent), W.target (W.reverse trace.parent))}).Reachable
        (W.source (W.reverse trace.parent)) v := by
      simpa only [W.source_reverse, W.target_reverse, Sym2.eq_swap] using hRight
    have hPath := CompletedSearchPath.of_reachable_without_parent hForestM hAdjMRev hRightRev
    have hForestPeer : (BranchGraph W (r.stateAt trace.peerSend)).IsAcyclic :=
      forestA.anti (branch_graph_mono W run.2 (hPeerSendLt.trans_le hkLe).le)
    have hLinkedPeer : InitiatesUseCompletedLinks W r trace.peerSend :=
      fun z hz => (hEarlier z (hz.trans (hPeerSendLt.trans_le hkLe))).ext.boundary.completedInitiate
    rcases peerSnap.follow_completed_path_with_order_or_frontier run distinct onePort hPath
        hForestPeer hLinkedPeer
        (fun h hh => (hEarlier h (hh.trans (hPeerSendLt.trans_le hkLe))).ext.boundary.counts)
        (fun actor h hh deb => (hEarlier h (hh.trans (hPeerSendLt.trans_le hkLe))).ext.boundary.origins actor deb) with
      ⟨b, hbLe, q, hqSrc, rep, hInstLe, hLevEq⟩ | ⟨front, hRepLe, hInstLe, _, hLevEq⟩
    · left
      refine ⟨b, hbLe.trans hPeerSendLt.le, q, hqSrc, W.source (W.reverse trace.parent), trace.peerSend,
        rep, Or.inr ⟨W.source_reverse _, rfl⟩, (min_le_right _ _).trans hInstLe, Or.inr ?_⟩
      rw [← hqSrc, hLevEq, W.source_reverse]
    · right
      refine ⟨W.source (W.reverse trace.parent), trace.peerSend, front,
        Or.inr ⟨W.source_reverse _, rfl⟩, hRepLe.trans hPeerSendLt.le,
        (min_le_right _ _).trans hInstLe, Or.inr ?_⟩
      rw [hLevEq, W.source_reverse]

theorem wave_boundary_winning_report_covers_node_or_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root_w k_w m v}
    (hkLt : k_w < a) (hkm : k_w ≤ m) (hma : m ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (winner : WinningParentReportAt r root_w k_w)
    (hReach : (CompletedJoinGraph W r m).Reachable root_w v) :
    ∃ trace : WinningComparisonReportTrace W r root_w k_w,
      trace.localInstall.mode = .searching ∧
      trace.peerInstall.mode = .searching ∧
      let anchor := min trace.localInstall.installation trace.peerInstall.installation
      (∃ b ≤ k_w, ∃ q, W.source q = v ∧
        ∃ r_tgt m_tgt, ∃ report : SearchingReportSnapshot W r q b r_tgt m_tgt,
          anchor ≤ report.installed.installation ∧
          ((r.stateAt b (.inl v)).level = (r.stateAt k_w (.inl root_w)).level ∨
           (r.stateAt b (.inl v)).level = (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level)) ∨
      (∃ r_tgt m_tgt, ∃ front : SearchReportFrontier W r m v r_tgt m_tgt,
        front.reportAt ≤ k_w ∧
        anchor ≤ front.snapshot.installed.installation ∧
        ((r.stateAt front.reportAt (.inl (W.source front.parent))).level =
            (r.stateAt k_w (.inl root_w)).level ∨
         (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
            (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level)) := by
  obtain ⟨trace, hLocS, hPeerS, hCov⟩ :=
    wave_boundary_winning_report_covers_node_or_frontier_le run distinct onePort hkLt.le hkm hma hEarlier forestA winner hReach
  refine ⟨trace, hLocS, hPeerS, ?_⟩
  rcases hCov with ⟨b, hb, q, hq, r_tgt, m_tgt, rep, _, hA, hL⟩ | ⟨r_tgt, m_tgt, front, _, hR, hA, hL⟩
  · exact Or.inl ⟨b, hb, q, hq, r_tgt, m_tgt, rep, hA, hL⟩
  · exact Or.inr ⟨r_tgt, m_tgt, front, hR, hA, hL⟩


end DistributedAlgorithms.GHS.Protocol

