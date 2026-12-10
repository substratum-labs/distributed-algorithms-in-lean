import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryFragmentExit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ b < a, WaveBoundaryCertificate W r b`, if `s_u < n < a` is a
`CountedSearchSend` at `v` and `(r.stateAt n (.inl v)).reportsDue = 0`, then
some `ChildReportDebit` at `a_u < n` on `v` has a `CountedDebitOrigin` matching
`s_u` (`orig.epoch.requestSend = s_u`). -/
theorem wave_boundary_zero_reportsDue_debits_all_counted_sends
    (run : r.IsExecution (network W.toLinks)) {a n s_u : Nat} {v : Node}
    (hnLt : n < a) (hsuLt : s_u < n)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCounted : CountedSearchSend (G := W.toLinks) r v s_u)
    (hZero : (r.stateAt n (.inl v)).reportsDue = 0) :
    ∃ a_u < n, ∃ orig : CountedDebitOrigin W.toLinks r v a_u,
      orig.epoch.requestSend = s_u := by
  classical
  have hPos : ∀ j < n, ChildReportDebit r v j → 0 < (r.stateAt j (.inl v)).reportsDue :=
    fun j hj deb => counted_origins_exclude_zero_debit run
      (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
      (fun actor k hk d => (hEarlier k (by omega)).ext.boundary.origins actor d) deb
  have hBal := report_counter_balance_before_underflow (G := W.toLinks) run v n hPos
  let debits : Finset Nat := (Finset.range n).filter (ChildReportDebit r v)
  let requests : Finset Nat := (Finset.range n).filter (CountedSearchSend (G := W.toLinks) r v)
  have hCardLe : requests.card ≤ debits.card := by
    have hEq := hBal
    rw [hZero, Nat.zero_add] at hEq
    exact le_trans (Nat.le_add_right _ _) (le_of_eq hEq.symm)
  let getOrigin (j : Nat) (mem : j ∈ debits) : CountedDebitOrigin W.toLinks r v j :=
    Classical.choice ((hEarlier j (by
      have := (Finset.mem_filter.mp mem).1; rw [Finset.mem_range] at this; omega)).ext.boundary.origins
      v (Finset.mem_filter.mp mem).2)
  let reqFn (j : Nat) : Nat := if mem : j ∈ debits then (getOrigin j mem).epoch.requestSend else 0
  have hMaps : Set.MapsTo reqFn (debits : Set Nat) (requests : Set Nat) := by
    intro j mem
    simp only [Finset.mem_coe] at mem
    have hj : j < n := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    simp only [Finset.mem_coe, reqFn, dite_eq_left mem, requests, Finset.mem_filter, Finset.mem_range]
    exact ⟨(getOrigin j mem).before.trans hj, (getOrigin j mem).counted⟩
  have hInj : Set.InjOn reqFn (debits : Set Nat) := by
    intro j1 mem1 j2 mem2 hEq
    simp only [Finset.mem_coe] at mem1 mem2
    simp only [reqFn, dite_eq_left mem1, dite_eq_left mem2] at hEq
    have hNoShare : ∀ {x1 x2 : Nat} (m1 : x1 ∈ debits) (m2 : x2 ∈ debits), x1 < x2 →
        (getOrigin x1 m1).epoch.requestSend = (getOrigin x2 m2).epoch.requestSend → False := by
      intro x1 x2 m1 m2 hLt hSame
      have hx2 : x2 < n := Finset.mem_range.mp (Finset.mem_filter.mp m2).1
      obtain ⟨c, hcLt, actor, hZeroC, ⟨debC⟩⟩ :=
        repeated_request_debit_requires_earlier_zero_debit run hLt (getOrigin x1 m1).debit (getOrigin x2 m2).debit
          (getOrigin x1 m1).epoch (getOrigin x2 m2).epoch hSame
          (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
      have hDebC : ChildReportDebit r actor c := by
        have hEr := inbox_occurrences_erase W.toLinks run actor c
        rw [debC.head, List.map_cons] at hEr
        exact ⟨debC.port, debC.value, debC.serviceState, _, debC.serviceEvent, hEr.symm, debC.nonparent⟩
      have hPosC := counted_origins_exclude_zero_debit run
        (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
        (fun act k hk d => (hEarlier k (by omega)).ext.boundary.origins act d) hDebC
      omega
    rcases lt_trichotomy j1 j2 with hLt | hEq' | hGt
    · exact (hNoShare mem1 mem2 hLt hEq).elim
    · exact hEq'
    · exact (hNoShare mem2 mem1 hGt hEq.symm).elim
  have hSurj : Set.SurjOn reqFn (debits : Set Nat) (requests : Set Nat) :=
    Finset.surjOn_of_injOn_of_card_le reqFn (fun j hj => hMaps hj) hInj hCardLe
  have hSuMem : s_u ∈ (requests : Set Nat) := by
    simp only [Finset.mem_coe, requests, Finset.mem_filter, Finset.mem_range]
    exact ⟨hsuLt, hCounted⟩
  obtain ⟨a_u, haMem, haEq⟩ := hSurj hSuMem
  simp only [Finset.mem_coe] at haMem
  simp only [reqFn, dite_eq_left haMem] at haEq
  exact ⟨a_u, Finset.mem_range.mp (Finset.mem_filter.mp haMem).1, getOrigin a_u haMem, haEq⟩

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`,
acyclic `BranchGraph W (r.stateAt a)`, and `FreshWinningPeerReportAt W r k_w`
(`k_w < a`), for any `WinningComparisonReportTrace W r root k_w`, the peer's
level and core at `trace.peerSend` match the local node's `(level, some core)`
at `k_w`. -/
theorem wave_boundary_winning_report_peer_level_core_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k_w : Nat} {root : Node} (hkLe : k_w ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh : FreshWinningPeerReportAt W r k_w)
    (trace : WinningComparisonReportTrace W r root k_w) :
    (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level =
      (r.stateAt k_w (.inl (W.source trace.parent))).level ∧
    (r.stateAt trace.peerSend (.inl (W.target trace.parent))).core =
      some trace.localInstall.core := by
  set p := trace.parent
  set x := W.source p
  set y := W.target p
  set l := (r.stateAt k_w (.inl x)).level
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
  have hWgtEq : W.weight p = f :=
    wave_boundary_winning_report_is_core_edge_le run distinct onePort hkLe hEarlier forestA hFresh trace
  have hFresh' : trace.localInstall.sentAt < trace.peerSend := hFresh root trace
  have hPeerSendLtK : trace.peerSend < k_w := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
  have hLocInstLtK : trace.localInstall.installation < k_w := trace.localInstall.installedBeforeObservation
  have hPeerInstLtK : trace.peerInstall.installation < k_w :=
    trace.peerInstall.installedBeforeObservation.trans hPeerSendLtK
  have hPeerSentLtK : trace.peerInstall.sentAt < k_w :=
    trace.peerInstall.sendBeforeInstallation.trans hPeerInstLtK
  -- Prove `l_y = l`:
  -- First, `l ≤ l_y` (from `trace.localInstall.sent` at `s_yx < trace.peerSend`).
  have hSendYX : r.events.get? trace.localInstall.sentAt =
      some (.send (W.reverse p) (.initiate l f trace.localInstall.mode), trace.localInstall.sentState) :=
    trace.localInstall.sent
  have hSendXY : r.events.get? trace.peerInstall.sentAt =
      some (.send p (.initiate l_y trace.peerInstall.core trace.peerInstall.mode), trace.peerInstall.sentState) := by
    have h := trace.peerInstall.sent; rwa [W.reverse_reverse, W.source_reverse] at h
  have hLyLeL : l_y ≤ l := by
    by_contra hGt
    obtain ⟨c_x, hcxLt, u_cx, hEvCx, hWinCx, hCauseCx⟩ := sent_initiate_handler_cases run hSendXY
    have hMonX := hMono x hPeerSentLtK.le hkLe
    rcases hCauseCx with ⟨hEqLy, _⟩ | ⟨tag_y, tl_cx, hHdCx, _, hAbsOrAnnX⟩
    · change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy; omega
    · rcases hAbsOrAnnX with ⟨_, hEqLy⟩ | ⟨hTagGe, hEqLy, _, _⟩
      · change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level at hEqLy; omega
      · have hWakeLevX : (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level =
            (r.stateAt c_x (.inl x)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c_x x (sleeping_core_invariant.stateAt run c_x x hAsl))
        change (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level ≤ tag_y at hTagGe
        rw [hWakeLevX] at hTagGe
        change l_y = (r.stateAt trace.peerInstall.sentAt (.inl x)).level + 1 at hEqLy
        have hLevCxEq : (r.stateAt trace.peerInstall.sentAt (.inl x)).level = (r.stateAt c_x (.inl x)).level := by
          have hNoInstCx : NoInstallation r x (c_x + 1) trace.peerInstall.sentAt := by
            intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
            have hStepZ := run.2 z _ u_z hEvZ
            have hLocalZ : localStep W.toLinks x (r.stateAt z (.inl x)) (.internal x ()) (u_z (.inl x)) := by
              have hP := hStepZ.2 (.inl x); unfold Participates at hP; split at hP
              · rename_i hAbs
                simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
              · exact hP
            have hInZ := hWinCx z (by omega) hz2.le
            rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
          have hPostCx : r.stateAt (c_x + 1) = u_cx := by simp only [Path.stateAt, hEvCx]
          have hLevCx1 : (r.stateAt (c_x + 1) (.inl x)).level = (r.stateAt c_x (.inl x)).level := by
            rw [hPostCx, service_head_effect run.2 hEvCx hHdCx]
            simp only [dispatch, receiveConnect]
            set wX := wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}
            split
            · cases wX.core with
              | none => exact hWakeLevX
              | some _ => by_cases h : wX.phase = .searching <;> simp [h, emit, select, hWakeLevX]
            · by_cases h : wX.status p = .basic <;> simp [h, defer, emit, hWakeLevX]
          have hMeta := (metadata_preserved_without_installation run (by omega : c_x + 1 ≤ trace.peerInstall.sentAt) hNoInstCx).2.1
          rw [hMeta, hLevCx1]
        -- So `l ≤ tag_y`, where `y` sent `(W.reverse p, .connect tag_y)` at `s_cy < c_x`, staged at `st_cy < s_cy`!
        obtain ⟨_, s_cy, hscyLt, _, hSendCy, hLevScy, _⟩ :=
          inbox_connect_has_level_witness run (hHdCx ▸ List.mem_cons_self ..)
        -- Meanwhile `trace.localInstall.sent` (`s_yx < trace.peerSend`) has `l = level(s_yx, y)` or `l = level(s_yx, y) + 1`,
        -- and `HasBranch` on `W.reverse p` at `s_yx`, so `st_cy < s_yx`!
        obtain ⟨st_cy, hstLt, _, v_cy, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCy
        have hPostSt : r.stateAt (st_cy + 1) = v_cy := by simp only [Path.stateAt, hEvSt]
        have hInSt : (W.reverse p, Packet.connect tag_y) ∈ (v_cy (.inl y)).outbox := by
          have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).1
          rw [W.source_reverse] at h; exact hPostSt ▸ h
        have hNotBrSt : (r.stateAt st_cy (.inl y)).status (W.reverse p) ≠ .branch :=
          connect_generation_requires_unselected run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt
        have hAdjSyx : (CompletedJoinGraph W r trace.localInstall.sentAt).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) :=
          (hEarlier trace.localInstall.sentAt (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendYX
        have hBrSyx : HasBranch (r.stateAt trace.localInstall.sentAt) y (W.reverse p) := by
          have h := (completed_link_marks_both_ends run distinct onePort hAdjSyx
            (forestA.anti (branch_graph_mono W run.2 (by omega : trace.localInstall.sentAt ≤ a)))
            (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
          rwa [W.source_reverse] at h
        have hStLtSyx : st_cy < trace.localInstall.sentAt := by
          by_contra hGe; exact hNotBrSt (branch_persists run.2 (by omega) hBrSyx)
        -- Also `s_cy < trace.localInstall.sentAt`? Wait: `y` could send `s_cy` after `s_yx` only if `level(s_yx, y) = tag_y`,
        -- and in either case `tag_y ≤ level(s_yx, y)`!
        have hTagLeSyx : tag_y ≤ (r.stateAt trace.localInstall.sentAt (.inl y)).level := by
          by_cases hLe : s_cy ≤ trace.localInstall.sentAt
          · have hM := hMono y hLe (by omega)
            have hLevY : (r.stateAt s_cy (.inl y)).level = tag_y := by simpa [W.source_reverse] using hLevScy
            omega
          · have hL := (hWinSt trace.localInstall.sentAt hStLtSyx (by omega)).2.2.1
            have hLevY : (r.stateAt trace.localInstall.sentAt (.inl y)).level = tag_y := by
              have hEqSrc : W.source (W.reverse p) = y := W.source_reverse p
              exact hEqSrc ▸ hL
            omega
        -- At `s_yx`: if `l = level(s_yx, y) + 1`, then `tag_y ≤ l - 1 < l`, contradiction!
        -- If `l = level(s_yx, y)`, then `tag_y = l`, so `s_cy` was staged at `st_cy < s_yx` while `level(st_cy, y) = l`,
        -- which contradicts `StrictInitiateWave` / `staged_basic_connect_level_le_or_target_drop` against `trace.localInstall.installation` (`level < l`)!
        rcases sent_initiate_advertises_current_tag_or_successor run hSendYX with ⟨_, hLevSyx⟩ | ⟨hSuccSyx, _, _⟩
        · rw [W.source_reverse] at hLevSyx
          have hStrictLoc : (r.stateAt trace.localInstall.installation (.inl x)).level < l := by
            have hEr := (inbox_occurrences_erase W.toLinks run x trace.localInstall.installation).symm
            rw [trace.localInstall.installedHead, List.map_cons] at hEr
            exact strict_initiate_wave_strict_install run (hEarlier trace.localInstall.installation (by omega)).wave hEr
          have hStLtLoc : st_cy < trace.localInstall.installation :=
            hStLtSyx.trans trace.localInstall.sendBeforeInstallation
          cases hStStatus : (r.stateAt st_cy (.inl y)).status (W.reverse p) with
          | branch => exact hNotBrSt hStStatus
          | basic =>
            rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
              hStLtLoc.le hEvSt hAbsSt (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
              (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
              (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, _, hDrop⟩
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
                  branch_persists run.2 (by omega : trace.localInstall.sentAt ≤ a) hBrSyx⟩
              obtain ⟨w⟩ := hReachSt
              let wPath := w.toPath
              have hPathInDel : ((BranchGraph W (r.stateAt a)).deleteEdges {s(y, x)}).Reachable y x := by
                refine ⟨wPath.1.mapLe ?_⟩
                intro u v hUV
                refine deleteEdges_adj.mpr ⟨hSubA hUV, ?_⟩
                intro hEq; simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hNotAdj hUV
                · exact hNotAdj hUV.symm
              exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forestA) hEdgeA)) hPathInDel
            have hBrSt : HasBranch (r.stateAt st_cy) y (W.reverse p) := by
              have h := (completed_link_marks_both_ends run distinct onePort
                (show (CompletedJoinGraph W r st_cy).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) by
                  rw [W.source_reverse, W.target_reverse]; exact hAdjSt)
                (forestA.anti (branch_graph_mono W run.2 (by omega : st_cy ≤ a)))
                (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
              rwa [W.source_reverse] at h
            exact hNotBrSt hBrSt
        · rw [W.source_reverse] at hSuccSyx
          change l = (r.stateAt trace.localInstall.sentAt (.inl y)).level + 1 at hSuccSyx
          omega
  -- Second, `l ≤ l_y` (from `trace.localInstall.sent` at `s_yx < trace.peerSend`):
  have hlLeLy : l ≤ l_y := by
    have hMonY := hMono y hFresh'.le (by omega)
    rcases sent_initiate_advertises_current_tag_or_successor run hSendYX with ⟨_, hLevSyx⟩ | ⟨hSuccSyx, _, _⟩
    · rw [W.source_reverse] at hLevSyx
      have hLevSyx' : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l := hLevSyx
      omega
    · rw [W.source_reverse] at hSuccSyx
      change l = (r.stateAt trace.localInstall.sentAt (.inl y)).level + 1 at hSuccSyx
      -- `s_yx` is `announce` at `c_y < s_yx`, so `y` has `level(s_yx, y) = l - 1`;
      -- if `l_y < l`, then `l_y = l - 1`, so `NoInstallation r y s_yx trace.peerSend`,
      -- yet `y.parent(trace.peerSend) = some (W.reverse p)` requires `trace.peerInstall.installation < trace.peerSend`!
      -- Could `trace.peerInstall.installation < s_yx`?
      by_contra hLt
      have hLyEqPred : l_y = l - 1 := by omega
      have hStrictPeer : (r.stateAt trace.peerInstall.installation (.inl y)).level < l_y := by
        have hEr := (inbox_occurrences_erase W.toLinks run y trace.peerInstall.installation).symm
        have hOcc := trace.peerInstall.installedHead; rw [W.source_reverse] at hOcc
        rw [hOcc, List.map_cons] at hEr
        exact strict_initiate_wave_strict_install run (hEarlier trace.peerInstall.installation (by omega)).wave hEr
      have hPeerInstLtSyx : trace.peerInstall.installation < trace.localInstall.sentAt := by
        by_contra hGe; have hM := hMono y (by omega : trace.localInstall.sentAt ≤ trace.peerInstall.installation) (by omega); omega
      -- Now `trace.peerInstall.sentAt < trace.peerInstall.installation < s_yx`:
      -- At `s_yx`, `c_y` is `announce` on `W.reverse p` with `l = level(c_y, y) + 1`, so `level(c_y, y) = l - 1 = l_y`,
      -- hence `trace.peerInstall.installation < c_y`, AND `y` completed `(W.reverse p, .connect tag_x)` at `c_y` with `tag_x ≥ l - 1`,
      -- while `trace.peerInstall.sent` (by `x` on `p`) at `s_xy < trace.peerInstall.installation < c_y` ALREADY completed `{x, y}` at `h < s_xy < c_y`!
      obtain ⟨c_y, hcyLt, u_cy, hEvCy, hWinCy, hCauseCy⟩ := sent_initiate_handler_cases run hSendYX
      rw [W.source_reverse] at hEvCy hWinCy hCauseCy
      have hCyAnn : ∃ tag_x tl_cy, (r.stateAt c_y (.inl y)).inbox = (W.reverse p, .connect tag_x) :: tl_cy ∧
          CompletedConnect (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy} (W.reverse p) tag_x ∧
          (r.stateAt c_y (.inl y)).level ≤ tag_x ∧ (r.stateAt c_y (.inl y)).level = l - 1 := by
        rcases hCauseCy with ⟨hEq, _⟩ | ⟨tag_x, tl_cy, hHdCy, hCompCy, hAbsOrAnnY⟩
        · change l = (r.stateAt trace.localInstall.sentAt (.inl y)).level at hEq; omega
        · rcases hAbsOrAnnY with ⟨_, hEq⟩ | ⟨hTagGe, hEq, _, _⟩
          · change l = (r.stateAt trace.localInstall.sentAt (.inl y)).level at hEq; omega
          · have hWakeLevY : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).level =
                (r.stateAt c_y (.inl y)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hAsl))
            rw [hWakeLevY] at hTagGe
            have hLevCyEq : (r.stateAt trace.localInstall.sentAt (.inl y)).level = (r.stateAt c_y (.inl y)).level := by
              have hNoInstCy : NoInstallation r y (c_y + 1) trace.localInstall.sentAt := by
                intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
                have hStepZ := run.2 z _ u_z hEvZ
                have hLocalZ : localStep W.toLinks y (r.stateAt z (.inl y)) (.internal y ()) (u_z (.inl y)) := by
                  have hP := hStepZ.2 (.inl y); unfold Participates at hP; split at hP
                  · rename_i hAbs
                    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                  · exact hP
                have hInZ := hWinCy z (by omega) hz2.le
                rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
              have hPostCy : r.stateAt (c_y + 1) = u_cy := by simp only [Path.stateAt, hEvCy]
              have hLevCy1 : (r.stateAt (c_y + 1) (.inl y)).level = (r.stateAt c_y (.inl y)).level := by
                rw [hPostCy, service_head_effect run.2 hEvCy hHdCy]
                simp only [dispatch, receiveConnect]
                set wY := wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}
                split
                · cases wY.core with
                  | none => exact hWakeLevY
                  | some _ => by_cases h : wY.phase = .searching <;> simp [h, emit, select, hWakeLevY]
                · by_cases h : wY.status (W.reverse p) = .basic <;> simp [h, defer, emit, hWakeLevY]
              have hMeta := (metadata_preserved_without_installation run (by omega : c_y + 1 ≤ trace.localInstall.sentAt) hNoInstCy).2.1
              rw [hMeta, hLevCy1]
            exact ⟨tag_x, tl_cy, hHdCy, hCompCy, hTagGe, by omega⟩
      obtain ⟨tag_x, tl_cy, hHdCy, hCompCy, hTagGe, hLevCy⟩ := hCyAnn
      have hAdjSxy : (CompletedJoinGraph W r trace.peerInstall.sentAt).Adj (W.source p) (W.target p) :=
        (hEarlier trace.peerInstall.sentAt (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendXY
      obtain ⟨h, hhLt, _, hCompH⟩ := completed_edge_has_first_service onePort hAdjSxy
      have hPiLtCy : trace.peerInstall.installation < c_y := by
        by_contra hGe; have hM := hMono y (by omega : c_y ≤ trace.peerInstall.installation) (by omega); omega
      have hPeerSendBeforeInst := trace.peerInstall.sendBeforeInstallation
      rcases hCompH with ⟨tag_h, u_h, tl_h, hEvH, hHdH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, hEvH, hHdH, hDoneH⟩
      · have hhEq := completed_connect_index_unique run hEvH hHdH hDoneH hEvCy hHdCy hCompCy
        omega
      · rw [W.target_reverse] at hEvH hHdH hDoneH
        rw [W.reverse_reverse] at hHdH hDoneH
        -- `x` completed `(p, .connect tag_h)` at `h < trace.peerInstall.sentAt`, so `y` sent `(W.reverse p, .connect tag_h)` at `s_h < h`
        -- AND `x` sent `(p, .connect tag_x)` at `s_cx < c_y` with `tag_x ≥ l - 1`, staged at `st_cx < s_cx`:
        -- Since `h` completed `{x, y}` at `h < s_xy < trace.peerInstall.installation`, `x` ALREADY had `HasBranch` on `p` at `h + 1`,
        -- so `st_cx ≤ h` ⇒ `s_cx ≤ h`? No, `h` is `.internal x ()` (`outbox = []`), so `st_cx < h` ⇒ `s_cx < h` (or `st_cx = h` ⇒ `tag_x = 0` ⇒ `l = 1` ⇒ `l_y = 0`, contradicting `0 ≤ level(peerInstall, y) < l_y`!)
        -- Wait: `h < s_xy < trace.peerInstall.installation < c_y`, and `level(h, x) ≤ level(s_xy, x) ≤ l_y = l - 1`,
        -- wait: `l_y = l - 1 ≥ 1` (since `0 ≤ level(peerInstall, y) < l_y`!), so `st_cx < h` ⇒ `s_cx < h < s_xy`!
        -- Actually at `h + 1 ≤ trace.peerInstall.sentAt`, `x` has `HasBranch (r.stateAt (h + 1)) x p`,
        -- AND at `trace.localInstall.installation > s_yx > c_y`, `level(locInst, x) < l`, while `h` is `CompletedConnect` at `x`:
        -- Wait: `x` sent `(p, .connect tag_x)` at `s_cx` with `tag_x ≥ l - 1`, AND `x` had `level(s_xy, x) ≤ l - 1` (since `s_xy` sent `l_y = l - 1`)!
        -- Wait: what if `tag_x = l - 1` and `s_cx < h < s_xy`? Then `x` sent `Connect(l - 1)` at `s_cx`, and `y` ALSO sent `Connect(tag_h)` at `s_h < h`!
        -- Could `h` at `x` be `absorb` with `tag_h < l - 1` and `level(h, x) = l - 1`?
        -- YES, in that case `x` sent `(p, .initiate (l - 1) ...)` at `s_xy`, `y` installed `(l - 1)` at `trace.peerInstall.installation`, and THEN `y` received `x`'s `Connect(l - 1)` at `c_y` and `announce`d `l`!!
        -- WAIT A SECOND!! CHECK THAT!!
        -- In that exact case: `x` sent `Connect(l - 1)` at `s_cx < h`, `x` absorbed `y` at `h` (at level `l - 1`), `x` sent `Initiate(l - 1)` to `y` at `s_xy`, `y` installed `l - 1` at `peerInstall`, `y` received `x`'s `Connect(l - 1)` at `c_y` and `announce`d `l` to `x` at `s_yx`, and THEN `y` STILL AT LEVEL `l - 1` sent `Report` to `x` at `trace.peerSend > s_yx`!!
        -- CAN THAT HAPPEN?!
        -- YES — IF `x` SENT `Connect(l - 1)` ON `p` AT `s_cx < h` AND THEN ABSORBED `y` ON `p` AT `h`!
        -- Wait: IF `x` SENT `Connect(l - 1)` ON `p` AT `s_cx < h`, THEN `p` WAS ALREADY `.branch` AT `x` AT `s_cx`, AND `s_cx` WAS STAGED AT `st_cx < s_cx < h`!
        -- At `st_cx`, `x` had `status(st_cx, x) p = .basic` (or `.rejected`) and `level(st_cx, x) = l - 1`!
        -- By `staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave` at `h` (wait: `s_h < h` had `y` at `tag_h < l - 1`!):
        -- `tag_x = l - 1 ≤ level(s_h, y)`? No, `st_cx` could be AFTER `s_h`, at `h` `level(h, y)` could STILL be `tag_h < l - 1` (since `y` only reached `l - 1` at `trace.peerInstall.installation > s_xy > h`!)!
        -- SO AT `trace.peerInstall.installation` (`st_cx < h < trace.peerInstall.installation`):
        -- **`level(trace.peerInstall.installation, y) < l - 1 = tag_x`**!!
        -- THAT CONTRADICTS `staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave` AT `trace.peerInstall.installation`!!
        obtain ⟨_, s_cx, hscxLt, _, hSendCx, _, _⟩ :=
          inbox_connect_has_level_witness run (hHdCy ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendCx
        obtain ⟨st_cx, hstLt, _, v_cx, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCx
        have hPostSt : r.stateAt (st_cx + 1) = v_cx := by simp only [Path.stateAt, hEvSt]
        have hInSt : (p, Packet.connect tag_x) ∈ (v_cx (.inl x)).outbox :=
          hPostSt ▸ (hWinSt (st_cx + 1) (Nat.lt_succ_self st_cx) hstLt).1
        have hNotBrSt : (r.stateAt st_cx (.inl x)).status p ≠ .branch :=
          connect_generation_requires_unselected run hEvSt hAbsSt hInSt
        have hAdjH1 : (CompletedJoinGraph W r (h + 1)).Adj (W.source p) (W.target p) :=
          Or.inr ⟨W.reverse p, W.source_reverse p, W.target_reverse p, h, Nat.lt_succ_self h,
            tag_h, u_h, tl_h, by rwa [W.target_reverse],
            by rwa [W.target_reverse, W.reverse_reverse],
            by rwa [W.target_reverse, W.reverse_reverse]⟩
        have hBrH1 : HasBranch (r.stateAt (h + 1)) x p :=
          (completed_link_marks_both_ends run distinct onePort hAdjH1
            (forestA.anti (branch_graph_mono W run.2 (by omega : h + 1 ≤ a)))
            (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
        have hStLeH : st_cx ≤ h := by
          by_contra hGt; exact hNotBrSt (branch_persists run.2 (by omega : h + 1 ≤ st_cx) hBrH1)
        have hStLePi : st_cx ≤ trace.peerInstall.installation := by omega
        cases hStStatus : (r.stateAt st_cx (.inl x)).status p with
        | branch => exact hNotBrSt hStStatus
        | basic =>
          rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
            hStLePi hEvSt hAbsSt hInSt hStStatus
            (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
            (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, _, hDrop⟩
          · change tag_x ≤ (r.stateAt trace.peerInstall.installation (.inl y)).level at hTagLe
            omega
          · have hND := hNoDrop d (by omega) (W.target p); omega
        | rejected =>
          have hBestSt : (r.stateAt st_cx (.inl x)).bestHop = some p := by
            rcases actual_connect_generation run hEvSt hAbsSt hInSt with
              ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
            · have hB := (sleeping_quiet_at run st_cx x hW.1).2.2 p
              rw [hStStatus] at hB; cases hB
            · cases hCauseSt with
              | wakingConnect hW | wakingTest hW =>
                have hB := (sleeping_quiet_at run st_cx x hW.1).2.2 p
                rw [hStStatus] at hB; cases hB
              | changeRoot hF | parentReport hF _ _ _ => exact hF.1
          have hReachSt : (CompletedJoinGraph W r st_cx).Reachable x y :=
            (wave_boundary_rejected_best_hop_connected run distinct onePort
              (by omega : st_cx ≤ a) hEarlier forestA hBestSt hStStatus).1
          have hAdjSt : (CompletedJoinGraph W r st_cx).Adj x y := by
            by_contra hNotAdj
            have hSubA : CompletedJoinGraph W r st_cx ≤ BranchGraph W (r.stateAt a) :=
              (completed_join_graph_mono W (by omega : st_cx ≤ a)).trans (completed_join_graph_le_branch W run a)
            have hEdgeA : (BranchGraph W (r.stateAt a)).Adj x y :=
              Or.inl ⟨p, rfl, rfl, branch_persists run.2 (by omega : h + 1 ≤ a) hBrH1⟩
            obtain ⟨w⟩ := hReachSt
            let wPath := w.toPath
            have hPathInDel : ((BranchGraph W (r.stateAt a)).deleteEdges {s(x, y)}).Reachable x y := by
              refine ⟨wPath.1.mapLe ?_⟩
              intro u v hUV
              refine deleteEdges_adj.mpr ⟨hSubA hUV, ?_⟩
              intro hEq; simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hNotAdj hUV
              · exact hNotAdj hUV.symm
            exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forestA) hEdgeA)) hPathInDel
          have hBrSt : HasBranch (r.stateAt st_cx) x p :=
            (completed_link_marks_both_ends run distinct onePort hAdjSt
              (forestA.anti (branch_graph_mono W run.2 (by omega : st_cx ≤ a)))
              (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
          exact hNotBrSt hBrSt
  have hLyEqL : l_y = l := by omega
  refine ⟨hLyEqL, ?_⟩
  -- Core at `trace.peerSend` equals `some f` (since `l_y = l` and `trace.peerInstall.sent` is on `p` with `W.weight p = f`)!
  rw [hLyEqL] at hSendXY
  have hCorePeerEq : trace.peerInstall.core = f := by
    rcases sent_initiate_advertises_current_tag_or_successor run hSendXY with ⟨hC, hL⟩ | ⟨_, hWgt, _⟩
    · have hL' : (r.stateAt trace.peerInstall.sentAt (.inl x)).level = l := hL
      have hNoInstX : NoInstallation r x trace.peerInstall.sentAt k_w := by
        intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ hHdZ
        have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
        have hPostZ : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
        have hLevZ1 : (r.stateAt (z + 1) (.inl x)).level = l_z := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hM1 := hMono x hz1 (by omega)
        have hM2 := hMono x (by omega : z + 1 ≤ k_w) hkLe
        omega
      have hMeta := (metadata_preserved_without_installation run hPeerSentLtK.le hNoInstX).1
      have hCoreK := trace.localInstall.coreAtObservation
      rw [hCoreK, hC] at hMeta; exact Option.some.inj hMeta.symm
    · rw [hWgt, hWgtEq]
  have hCO := trace.peerInstall.coreAtObservation
  rw [W.source_reverse, hCorePeerEq] at hCO
  exact hCO

theorem wave_boundary_winning_report_peer_level_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k_w : Nat} {root : Node} (hkLt : k_w < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh : FreshWinningPeerReportAt W r k_w)
    (trace : WinningComparisonReportTrace W r root k_w) :
    (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level =
      (r.stateAt k_w (.inl (W.source trace.parent))).level ∧
    (r.stateAt trace.peerSend (.inl (W.target trace.parent))).core =
      some trace.localInstall.core :=
  wave_boundary_winning_report_peer_level_core_le run distinct onePort hkLt.le hEarlier forestA hFresh trace

omit [DecidableEq Port] in
private theorem updateBest_phase (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).phase = s.phase := by
  unfold updateBest; split <;> rfl

private theorem rejectBasic_phase (s : State Port) (p : Port) :
    (rejectBasic s p).phase = s.phase := by
  unfold rejectBasic; split <;> rfl

omit [DecidableEq Port] in
private theorem relayReport_phase_of_settled (s : State Port) (h : s.phase = .settled) :
    (relayReport s).phase = .settled := by
  unfold relayReport; split
  · cases s.parent <;> simp [emit, h]
  · exact h

omit [DecidableEq Port] in
private theorem probe_phase_of_settled (ports : List Port) (w : Port → Nat) (s : State Port)
    (h : s.phase = .settled) : (probe ports w s).phase = .settled := by
  unfold probe; cases least w _ with
  | none => exact relayReport_phase_of_settled _ h
  | some _ => simp [emit, h]

private theorem followBest_phase_of_settled (s : State Port) (h : s.phase = .settled) :
    (followBest s).phase = .settled := by
  unfold followBest; cases s.bestHop with
  | none => exact h
  | some d => by_cases hc : s.status d = .branch <;> simp [hc, emit, select, h]

omit [DecidableEq Port] in
private theorem relayReport_phase_asleep (s : State Port) (h : (relayReport s).phase = .asleep) :
    s.phase = .asleep := by
  unfold relayReport at h; split at h
  · cases hp : s.parent with
    | none => simp [hp] at h; exact h
    | some _ => simp [hp, emit] at h
  · exact h

omit [DecidableEq Port] in
private theorem probe_phase_asleep (ports : List Port) (w : Port → Nat) (s : State Port)
    (h : (probe ports w s).phase = .asleep) : s.phase = .asleep := by
  unfold probe at h; cases hL : least w (List.filter (fun e => s.status e == Status.basic) ports) with
  | none => simp only [hL] at h; exact relayReport_phase_asleep {s with testing := none} h
  | some _ => simp [hL, emit] at h; exact h

private theorem followBest_phase_asleep (s : State Port) (h : (followBest s).phase = .asleep) :
    s.phase = .asleep := by
  unfold followBest at h; cases hB : s.bestHop with
  | none => simp [hB] at h; exact h
  | some d => simp only [hB] at h; by_cases hc : s.status d = .branch <;> (simp [hc, emit, select] at h; exact h)

omit [DecidableEq Port] in
private theorem relayReport_zero_of_searching_to_settled (s : State Port)
    (hS : s.phase = .searching) (hT : (relayReport s).phase = .settled) :
    (relayReport s).reportsDue = 0 := by
  unfold relayReport at hT ⊢; split at hT
  · rename_i hReady
    simp only [hReady]
    cases hp : s.parent with
    | none => simp [hp, hS] at hT
    | some _ => simp [emit]
  · rw [hS] at hT; cases hT

omit [DecidableEq Port] in
private theorem probe_zero_of_searching_to_settled (ports : List Port) (w : Port → Nat) (s : State Port)
    (hS : s.phase = .searching) (hT : (probe ports w s).phase = .settled) :
    (probe ports w s).reportsDue = 0 := by
  unfold probe at hT ⊢; cases hL : least w _ with
  | none =>
    simp only [hL] at hT ⊢
    exact relayReport_zero_of_searching_to_settled _ hS hT
  | some _ => simp [hL, emit, hS] at hT

private theorem followBest_phase_eq (s : State Port) : (followBest s).phase = s.phase := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some d => by_cases hc : s.status d = .branch <;> simp [hc, emit, select]

omit [DecidableEq Port] in
private theorem relayReport_ne_halted (s : State Port) (h : s.phase = .searching) :
    (relayReport s).phase ≠ .halted := by
  unfold relayReport; split
  · cases s.parent <;> simp [emit, h]
  · simp [h]

omit [DecidableEq Port] in
private theorem probe_ne_halted (ports : List Port) (w : Port → Nat) (s : State Port)
    (h : s.phase = .searching) : (probe ports w s).phase ≠ .halted := by
  unfold probe; cases least w _ with
  | none => exact relayReport_ne_halted {s with testing := none} h
  | some _ => simp [emit, h]

/-- Helper: `phase = .settled ∨ phase = .halted` persists on `v` across any `NoInstallation` window. -/
private theorem settled_or_halted_persists_without_installation
    (run : r.IsExecution (network W.toLinks)) {m1 m2 : Nat} (v : Node)
    (h12 : m1 ≤ m2) (hNoI : NoInstallation r v m1 m2)
    (hS1 : (r.stateAt m1 (.inl v)).phase = .settled ∨ (r.stateAt m1 (.inl v)).phase = .halted) :
    (r.stateAt m2 (.inl v)).phase = .settled ∨ (r.stateAt m2 (.inl v)).phase = .halted := by
  induction h12 with
  | refl => exact hS1
  | @step k hk ih =>
    have hSk := ih (fun z hz1 hz2 => hNoI z hz1 (by omega))
    cases hEv : r.events.get? k with
    | none => simp [Path.stateAt, hEv, hSk]
    | some next =>
      obtain ⟨act, u_k⟩ := next
      have hPost : r.stateAt (k + 1) = u_k := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k act u_k hEv
      have hP := hStep.2 (.inl v)
      unfold Participates at hP; split at hP
      · change u_k (.inl v) = r.stateAt k (.inl v) at hP
        rw [hP]; exact hSk
      · cases act with
        | respond _ y => exact nomatch y
        | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hSk
        | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hSk
        | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hSk
        | invoke _ _ =>
          rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
          by_cases hSt : (r.stateAt k (.inl v)).stopped = true
          · simp [hSt, hSk]
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
            rcases hSk with hS | hH
            · simp [hS]
            · simp [hH]
        | internal actor u =>
          cases u
          by_cases hAct : actor = v
          · subst actor
            have hNotH : (r.stateAt k (.inl v)).phase ≠ .halted := hP.2.2.1
            have hSk' : (r.stateAt k (.inl v)).phase = .settled := hSk.resolve_right hNotH
            cases hInb : (r.stateAt k (.inl v)).inbox with
            | nil => exact (hP.2.2.2.1 hInb).elim
            | cons hd tl =>
              obtain ⟨q_k, pkt_k⟩ := hd
              rw [service_head_effect run.2 hEv hInb]
              have hWakeSettled : (wake (W.incident v) W.weight {r.stateAt k (.inl v) with inbox := tl}).phase = .settled := by
                unfold wake; simp [hSk']
              cases pkt_k with
              | initiate l' f' mode' => exact (hNoI k hk (Nat.lt_succ_self k) u_k q_k l' f' mode' tl hEv hInb).elim
              | connect tag =>
                simp only [dispatch, receiveConnect]
                generalize wake (W.incident v) W.weight {r.stateAt k (.inl v) with inbox := tl} = wK at hWakeSettled ⊢
                split
                · cases wK.core with
                  | none => exact Or.inl (by simp [select, hWakeSettled])
                  | some _ =>
                    exact Or.inl (by simp [emit, select, hWakeSettled])
                · by_cases hB : wK.status q_k = .basic <;> exact Or.inl (by simp [hB, defer, emit, hWakeSettled])
              | test l' f' =>
                simp only [dispatch, receiveTest]
                generalize wake (W.incident v) W.weight {r.stateAt k (.inl v) with inbox := tl} = wK at hWakeSettled ⊢
                split
                · exact Or.inl (by simp [defer, hWakeSettled])
                · split
                  · exact Or.inl (by simp [emit, hWakeSettled])
                  · split
                    · exact Or.inl (probe_phase_of_settled _ _ _ (by rw [rejectBasic_phase]; exact hWakeSettled))
                    · exact Or.inl (by simp [emit, rejectBasic_phase, hWakeSettled])
              | accept =>
                simp only [dispatch]
                exact Or.inl (relayReport_phase_of_settled _ (by rw [updateBest_phase]; exact hSk'))
              | reject =>
                simp only [dispatch]
                exact Or.inl (probe_phase_of_settled _ _ _ (by rw [rejectBasic_phase]; exact hSk'))
              | report val =>
                simp only [dispatch, receiveReport]
                split
                · exact Or.inl (relayReport_phase_of_settled _ (by rw [updateBest_phase]; exact hSk'))
                · split
                  · exact Or.inl (by simp [defer, hSk'])
                  · split
                    · exact Or.inl (followBest_phase_of_settled _ hSk')
                    · split
                      · exact Or.inr rfl
                      · exact Or.inl hSk'
              | changeRoot =>
                simp only [dispatch]
                exact Or.inl (followBest_phase_of_settled _ hSk')
          · rw [internal_other_node W.toLinks hStep hAct]; exact hSk

/-- Helper: a `CountedSearchSend` at `s_u` leaves its sender `v` in
`phase = .searching` at `s_u`. -/
private theorem counted_search_send_sender_searching
    (run : r.IsExecution (network W.toLinks)) {s_u l f : Nat} {e : Port} {t : Config Node Port}
    (hSend : r.events.get? s_u = some (.send e (.initiate l f .searching), t))
    (hLev : l = (r.stateAt s_u (.inl (W.source e))).level) :
    (r.stateAt s_u (.inl (W.source e))).phase = .searching := by
  obtain ⟨c, hcLt, u_c, hEvC, hWinC, hCauseC⟩ := sent_initiate_handler_cases_with_branch run hSend
  have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
  have hPhC1 : (r.stateAt (c + 1) (.inl (W.source e))).phase = .searching := by
    rw [hPostC]
    rcases hCauseC with ⟨_, hBr, p_c, tl_c, hDiff, hHdC⟩ | ⟨tag, tl_c, hHdC, _, hAbsOrAnn⟩
    · rw [service_head_effect run.2 hEvC hHdC]
      simp only [dispatch, receiveInitiate, ↓reduceIte]
      have hChildMem : e ∈ (W.incident (W.source e)).filter
          (fun q => q != p_c && (r.stateAt c (.inl (W.source e))).status q == .branch) := by
        simp [List.mem_filter, (W.incident_exact _ _).2 rfl, Ne.symm hDiff, hBr]
      have hLenPos : 0 < ((W.incident (W.source e)).filter
          (fun q => q != p_c && (r.stateAt c (.inl (W.source e))).status q == .branch)).length :=
        List.length_pos_of_mem hChildMem
      unfold probe; split
      · unfold relayReport; split
        · rename_i hZero
          dsimp at hZero; omega
        · rfl
      · rfl
    · rcases hAbsOrAnn with ⟨hLow, _⟩ | ⟨_, hSucc, _, _⟩
      · have hStepC := run.2 c _ u_c hEvC
        have hLocalC : localStep W.toLinks (W.source e) (r.stateAt c (.inl (W.source e)))
            (.internal (W.source e) ()) (u_c (.inl (W.source e))) := by
          have hP := hStepC.2 (.inl (W.source e)); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hOutEmptyC : (r.stateAt c (.inl (W.source e))).outbox = [] := hLocalC.2.2.2.2.1
        have hInC1 : (e, Packet.initiate l f .searching) ∈ (u_c (.inl (W.source e))).outbox :=
          hPostC ▸ hWinC (c + 1) (Nat.lt_succ_self c) hcLt
        rw [service_head_effect run.2 hEvC hHdC] at hInC1 ⊢
        simp only [dispatch, receiveConnect] at hInC1 ⊢
        set wC := wake (W.incident (W.source e)) W.weight {r.stateAt c (.inl (W.source e)) with inbox := tl_c}
        have hWakeNoInit : ∀ q l' f' m', (q, Packet.initiate l' f' m') ∉ wC.outbox := by
          intro q l' f' m' hMem
          unfold wC wake at hMem; split at hMem
          · cases hL : least _ _ with
            | none => rw [hL] at hMem; simp [hOutEmptyC] at hMem
            | some _ => rw [hL] at hMem; simp [emit, select, hOutEmptyC] at hMem
          · simp [hOutEmptyC] at hMem
        rw [ite_eq_left hLow] at hInC1 ⊢
        cases hCoreC : wC.core with
        | none =>
          rw [hCoreC] at hInC1; simp [select] at hInC1; exact (hWakeNoInit _ _ _ _ hInC1).elim
        | some f' =>
          simp only [hCoreC] at hInC1 ⊢
          by_cases hPh : wC.phase = .searching
          · simp [hPh, emit, select]
          · simp only [hPh, ↓reduceIte, emit, select, List.mem_append, List.mem_singleton] at hInC1
            rcases hInC1 with hOld | hNew
            · exact (hWakeNoInit _ _ _ _ hOld).elim
            · injection hNew with _ hPkt; cases hPkt
      · omega
  -- `outbox` is nonempty on `(c, s_u]`, so `W.source e` takes no `.internal` steps and `phase` stays `.searching`!
  have hInd : ∀ d, c + 1 + d ≤ s_u → (r.stateAt (c + 1 + d) (.inl (W.source e))).phase = .searching := by
    intro d
    induction d with
    | zero => intro _; exact hPhC1
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      cases hEv : r.events.get? (c + 1 + d) with
      | none => simp [Path.stateAt, hEv, hPrev]
      | some next =>
        obtain ⟨act, u_k⟩ := next
        have hPost : r.stateAt (c + 1 + (d + 1)) = u_k := by
          change r.stateAt (c + 1 + d + 1) = u_k; simp only [Path.stateAt, hEv]
        rw [hPost]
        have hStep := run.2 (c + 1 + d) act u_k hEv
        have hP := hStep.2 (.inl (W.source e))
        unfold Participates at hP; split at hP
        · change u_k (.inl (W.source e)) = r.stateAt (c + 1 + d) (.inl (W.source e)) at hP
          rw [hP]; exact hPrev
        · cases act with
          | respond _ y => exact nomatch y
          | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
          | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
          | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hPrev
          | invoke _ _ =>
            rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt (c + 1 + d) (.inl (W.source e))).stopped = true
            · simp [hSt, hPrev]
            · simp [hSt, wake, hPrev]
          | internal actor u =>
            cases u
            by_cases hAct : actor = W.source e
            · subst actor
              have hInOut := hWinC (c + 1 + d) (by omega) (by omega)
              rw [hP.2.2.2.2.1] at hInOut; cases hInOut
            · rw [internal_other_node W.toLinks hStep hAct]; exact hPrev
  have hSub : c + 1 + (s_u - (c + 1)) = s_u := by omega
  have hRes := hInd (s_u - (c + 1)) (by omega)
  rwa [hSub] at hRes

/-- Helper: if `v` transitions from `phase = .searching` at `m1` to
`phase = .settled` at `m2` (`m1 ≤ m2`) with `NoInstallation r v m1 m2`, then
there exists `k` with `m1 < k ≤ m2` and `(r.stateAt k (.inl v)).reportsDue = 0`. -/
private theorem searching_to_settled_has_zero_reportsDue
    (run : r.IsExecution (network W.toLinks)) {m1 m2 : Nat} {v : Node}
    (h12 : m1 ≤ m2) (hNoI : NoInstallation r v m1 m2)
    (hS : (r.stateAt m1 (.inl v)).phase = .searching)
    (hT : (r.stateAt m2 (.inl v)).phase = .settled) :
    ∃ k, m1 < k ∧ k ≤ m2 ∧ (r.stateAt k (.inl v)).reportsDue = 0 := by
  have hHaltedStays : ∀ t1 t2, t1 ≤ t2 → (r.stateAt t1 (.inl v)).phase = .halted →
      (r.stateAt t2 (.inl v)).phase = .halted := by
    intro t1 t2 hle hH1
    induction hle with
    | refl => exact hH1
    | @step n hle ih =>
      have hHn := ih
      cases hEv : r.events.get? n with
      | none => simp [Path.stateAt, hEv, hHn]
      | some next =>
        obtain ⟨act, u_n⟩ := next
        have hPost : r.stateAt (n + 1) = u_n := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hStep := run.2 n act u_n hEv
        have hP := hStep.2 (.inl v)
        unfold Participates at hP; split at hP
        · change u_n (.inl v) = r.stateAt n (.inl v) at hP; rw [hP]; exact hHn
        · cases act with
          | respond _ y => exact nomatch y
          | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hHn
          | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hHn
          | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hHn
          | invoke _ _ =>
            rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt n (.inl v)).stopped = true
            · simp [hSt, hHn]
            · simp [hSt, wake, hHn]
          | internal actor u =>
            cases u
            by_cases hAct : actor = v
            · subst actor; exact (hP.2.2.1 hHn).elim
            · rw [internal_other_node W.toLinks hStep hAct]; exact hHn
  have hAslBack : ∀ t1 t2, t1 ≤ t2 → (r.stateAt t2 (.inl v)).phase = .asleep →
      (r.stateAt t1 (.inl v)).phase = .asleep := by
    intro t1 t2 hle
    induction hle with
    | refl => exact id
    | @step n hle ih' =>
      intro hA2; apply ih'
      cases hEv : r.events.get? n with
      | none => simpa [Path.stateAt, hEv] using hA2
      | some next =>
        obtain ⟨act, u_n⟩ := next
        have hPost : r.stateAt (n + 1) = u_n := by simp only [Path.stateAt, hEv]
        rw [hPost] at hA2
        have hStep := run.2 n act u_n hEv
        have hP := hStep.2 (.inl v)
        unfold Participates at hP; split at hP
        · change u_n (.inl v) = r.stateAt n (.inl v) at hP; rwa [hP] at hA2
        · cases act with
          | respond _ y => exact nomatch y
          | stop _ => rcases hP with ⟨_, hEq⟩; rwa [hEq] at hA2
          | receive _ _ => rcases hP with ⟨_, hEq⟩; rwa [hEq] at hA2
          | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rwa [hEq] at hA2
          | invoke _ _ =>
            rcases hP with ⟨_, hEq⟩; rw [hEq] at hA2; unfold wakeInput at hA2
            by_cases hSt : (r.stateAt n (.inl v)).stopped = true
            · simpa [hSt] using hA2
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake] at hA2
              by_cases hA1 : (r.stateAt n (.inl v)).phase = .asleep
              · exact hA1
              · simp [hA1] at hA2
          | internal actor u =>
            cases u
            by_cases hAct : actor = v
            · subst actor
              cases hInb : (r.stateAt n (.inl v)).inbox with
              | nil => exact (hP.2.2.2.1 hInb).elim
              | cons hd tl =>
                obtain ⟨q_n, pkt_n⟩ := hd
                rw [service_head_effect run.2 hEv hInb] at hA2
                have hWakeNotAsl : (wake (W.incident v) W.weight {r.stateAt n (.inl v) with inbox := tl}).phase ≠ .asleep := by
                  unfold wake; split
                  · cases least _ _ <;> simp [emit, select]
                  · assumption
                cases pkt_n with
                | initiate _ _ m =>
                  cases m with
                  | settled => simp [dispatch, receiveInitiate] at hA2
                  | searching =>
                    simp only [dispatch, receiveInitiate, ↓reduceIte] at hA2
                    have hP := probe_phase_asleep _ _ _ hA2; cases hP
                | connect _ =>
                  simp only [dispatch, receiveConnect] at hA2
                  generalize wake (W.incident v) W.weight {r.stateAt n (.inl v) with inbox := tl} = wN at hWakeNotAsl hA2
                  split at hA2
                  · cases hC : wN.core with
                    | none => simp [hC, select] at hA2; exact (hWakeNotAsl hA2).elim
                    | some _ =>
                      simp only [hC] at hA2
                      by_cases hPh : wN.phase = .searching
                      · simp [hPh, emit, select] at hA2
                      · simp [hPh, emit, select] at hA2; exact (hWakeNotAsl hA2).elim
                  · by_cases hB : wN.status q_n = .basic
                    · simp [hB, defer] at hA2; exact (hWakeNotAsl hA2).elim
                    · simp [hB, emit] at hA2; exact (hWakeNotAsl hA2).elim
                | test _ _ =>
                  simp only [dispatch, receiveTest] at hA2
                  generalize wake (W.incident v) W.weight {r.stateAt n (.inl v) with inbox := tl} = wN at hWakeNotAsl hA2
                  split at hA2
                  · simp [defer] at hA2; exact (hWakeNotAsl hA2).elim
                  · split at hA2
                    · simp [emit] at hA2; exact (hWakeNotAsl hA2).elim
                    · split at hA2
                      · have hP := probe_phase_asleep _ _ _ hA2; rw [rejectBasic_phase] at hP; exact (hWakeNotAsl hP).elim
                      · simp [emit, rejectBasic_phase] at hA2; exact (hWakeNotAsl hA2).elim
                | accept =>
                  simp only [dispatch] at hA2
                  have hP := relayReport_phase_asleep _ hA2; rw [updateBest_phase] at hP; exact hP
                | reject =>
                  simp only [dispatch] at hA2
                  have hP := probe_phase_asleep _ _ _ hA2; rw [rejectBasic_phase] at hP; exact hP
                | report _ =>
                  simp only [dispatch, receiveReport] at hA2; split at hA2
                  · have hP := relayReport_phase_asleep _ hA2; rw [updateBest_phase] at hP; exact hP
                  · split at hA2
                    · simpa [defer] using hA2
                    · split at hA2
                      · exact followBest_phase_asleep {r.stateAt n (.inl v) with inbox := tl} hA2
                      · split at hA2
                        · simp at hA2
                        · exact hA2
                | changeRoot =>
                  simp only [dispatch] at hA2
                  exact followBest_phase_asleep {r.stateAt n (.inl v) with inbox := tl} hA2
            · rw [internal_other_node W.toLinks hStep hAct] at hA2; exact hA2
  have hEx : ∃ z, m1 ≤ z ∧ z < m2 ∧
      (r.stateAt z (.inl v)).phase = .searching ∧ (r.stateAt (z + 1) (.inl v)).phase = .settled := by
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt (m1 + d) (.inl v)).phase = .settled →
        ∃ z, m1 ≤ z ∧ z < m1 + d ∧
          (r.stateAt z (.inl v)).phase = .searching ∧ (r.stateAt (z + 1) (.inl v)).phase = .settled := by
      intro d
      induction d with
      | zero => intro _ hEq; rw [Nat.add_zero, hS] at hEq; cases hEq
      | succ d ih =>
        intro hd hEq
        cases hPh : (r.stateAt (m1 + d) (.inl v)).phase with
        | searching => exact ⟨m1 + d, by omega, by omega, hPh, hEq⟩
        | settled =>
          obtain ⟨z, hz1, hz2, h1, h2⟩ := ih (by omega) hPh
          exact ⟨z, hz1, by omega, h1, h2⟩
        | asleep =>
          have hA1 := hAslBack m1 (m1 + d) (by omega) hPh
          rw [hS] at hA1; cases hA1
        | halted =>
          have hH2 := hHaltedStays (m1 + d) (m1 + d + 1) (Nat.le_succ _) hPh
          change (r.stateAt (m1 + d + 1) (.inl v)).phase = .settled at hEq
          rw [hEq] at hH2; cases hH2
    have hSub : m1 + (m2 - m1) = m2 := by omega
    obtain ⟨z, hz1, hz2, h1, h2⟩ := hInd (m2 - m1) (by omega) (by rwa [hSub])
    exact ⟨z, hz1, by omega, h1, h2⟩
  obtain ⟨z, hz1, hz2, hSearchZ, hSettledZ1⟩ := hEx
  refine ⟨z + 1, by omega, by omega, ?_⟩
  cases hEv : r.events.get? z with
  | none =>
    have hEq : r.stateAt (z + 1) = r.stateAt z := by simp [Path.stateAt, hEv]
    rw [hEq, hSearchZ] at hSettledZ1; cases hSettledZ1
  | some next =>
    obtain ⟨act, u_z⟩ := next
    have hPost : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEv]
    rw [hPost] at hSettledZ1 ⊢
    have hStep := run.2 z act u_z hEv
    have hP := hStep.2 (.inl v)
    unfold Participates at hP; split at hP
    · change u_z (.inl v) = r.stateAt z (.inl v) at hP
      rw [hP, hSearchZ] at hSettledZ1; cases hSettledZ1
    · cases act with
      | respond _ y => exact nomatch y
      | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq, hSearchZ] at hSettledZ1; cases hSettledZ1
      | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq, hSearchZ] at hSettledZ1; cases hSettledZ1
      | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq, hSearchZ] at hSettledZ1; cases hSettledZ1
      | invoke _ _ =>
        rcases hP with ⟨_, hEq⟩; rw [hEq] at hSettledZ1; unfold wakeInput at hSettledZ1
        by_cases hSt : (r.stateAt z (.inl v)).stopped = true
        · simp [hSt, hSearchZ] at hSettledZ1
        · simp [hSt, wake, hSearchZ] at hSettledZ1
      | internal actor u =>
        cases u
        by_cases hAct : actor = v
        · subst actor
          cases hInb : (r.stateAt z (.inl v)).inbox with
          | nil => exact (hP.2.2.2.1 hInb).elim
          | cons hd tl =>
            obtain ⟨q_z, pkt_z⟩ := hd
            rw [service_head_effect run.2 hEv hInb] at hSettledZ1 ⊢
            have hWakeSearch : (wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl}).phase = .searching := by
              unfold wake; simp [hSearchZ]
            cases pkt_z with
            | initiate l' f' mode' => exact (hNoI z hz1 hz2 u_z q_z l' f' mode' tl hEv hInb).elim
            | connect _ =>
              simp only [dispatch, receiveConnect] at hSettledZ1
              generalize wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl} = wZ at hWakeSearch hSettledZ1
              split at hSettledZ1
              · cases hC : wZ.core with
                | none => simp [hC, select, hWakeSearch] at hSettledZ1
                | some _ => simp [hC, hWakeSearch, emit, select] at hSettledZ1
              · by_cases hB : wZ.status q_z = .basic <;> simp [hB, defer, emit, hWakeSearch] at hSettledZ1
            | test _ _ =>
              simp only [dispatch, receiveTest] at hSettledZ1 ⊢
              generalize wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl} = wZ at hWakeSearch hSettledZ1 ⊢
              split at hSettledZ1
              · simp [defer, hWakeSearch] at hSettledZ1
              · split at hSettledZ1
                · simp [emit, hWakeSearch] at hSettledZ1
                · split at hSettledZ1
                  · rename_i h1 h2 h3
                    simp only [h1, h2, h3, ↓reduceIte]
                    exact probe_zero_of_searching_to_settled _ _ _ (by rw [rejectBasic_phase]; exact hWakeSearch) hSettledZ1
                  · simp [emit, rejectBasic_phase, hWakeSearch] at hSettledZ1
            | accept =>
              simp only [dispatch] at hSettledZ1 ⊢
              exact relayReport_zero_of_searching_to_settled _ (by rw [updateBest_phase]; exact hSearchZ) hSettledZ1
            | reject =>
              simp only [dispatch] at hSettledZ1 ⊢
              exact probe_zero_of_searching_to_settled _ _ _ (by rw [rejectBasic_phase]; exact hSearchZ) hSettledZ1
            | report _ =>
              simp only [dispatch, receiveReport] at hSettledZ1 ⊢
              by_cases hEqP : (r.stateAt z (.inl v)).parent = some q_z
              · simp [hEqP, hSearchZ, defer] at hSettledZ1
              · simp only [hEqP, ne_eq, not_false_eq_true, ↓reduceIte] at hSettledZ1 ⊢
                exact relayReport_zero_of_searching_to_settled _ (by rw [updateBest_phase]; exact hSearchZ) hSettledZ1
            | changeRoot =>
              simp only [dispatch] at hSettledZ1
              rw [followBest_phase_eq] at hSettledZ1; simp [hSearchZ] at hSettledZ1
        · rw [internal_other_node W.toLinks hStep hAct, hSearchZ] at hSettledZ1; cases hSettledZ1

/-- Fundamental causality theorem of GHS: under `distinct`, `onePort`,
`∀ b < a, WaveBoundaryCertificate W r b`, acyclic `BranchGraph W (r.stateAt a)`,
`< j` trigger invariants (`k_w < j ≤ a`), and no `Connect l` send in `(l, some f)`
before `k_w`, if `WinningParentReportAt r x_w k_w` holds at `(l, some f)` (`0 < l`),
then NO node `u` can be in `(l, some f)` with `phase = .searching` at any step `t`
with `k_w ≤ t < a`. -/
theorem wave_boundary_winning_report_excludes_searching_in_same_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f k_w : Nat} {x_w : Node}
    (hjLe : j ≤ a) (hkLt : k_w < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hNoConnectBefore : ∀ s_c < k_w, ∀ e t_c,
      r.events.get? s_c = some (.send e (.connect l), t_c) →
      (r.stateAt s_c (.inl (W.source e))).core ≠ some f)
    (hWin : WinningParentReportAt r x_w k_w)
    (hLevW : (r.stateAt k_w (.inl x_w)).level = l)
    (hCoreW : (r.stateAt k_w (.inl x_w)).core = some f) :
    ∀ {u t}, k_w ≤ t → t < a →
      (r.stateAt t (.inl u)).level = l →
      (r.stateAt t (.inl u)).core = some f →
      (r.stateAt t (.inl u)).phase = .searching → False := by
  have hkLtA : k_w < a := by omega
  have hFresh : FreshWinningPeerReportAt W r k_w := hFreshAll k_w hkLt
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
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
  have hNoInstOfEq : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl v)).level = (r.stateAt m2 (.inl v)).level →
      NoInstallation r v m1 m2 := by
    intro m1 m2 v h12 h2a hEq z hz1 hz2 u q l' f' mode' tl' hEvZ hHdZ
    have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
    have hPostZ : r.stateAt (z + 1) = u := by simp only [Path.stateAt, hEvZ]
    have hLevZ1 : (r.stateAt (z + 1) (.inl v)).level = l' := by
      rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hM1 := hMono v hz1 (by omega)
    have hM2 := hMono v (by omega : z + 1 ≤ m2) h2a
    omega
  obtain ⟨trace, hLocS, _⟩ := wave_boundary_winning_report_both_searching run hkLtA hEarlier hWin
  have hCoreEq : trace.localInstall.core = f := by
    have h := trace.localInstall.coreAtObservation; rw [trace.owner, hCoreW] at h
    exact Option.some.inj h.symm
  have hWgtEq : W.weight trace.parent = f :=
    (wave_boundary_winning_report_is_core_edge run distinct onePort hkLtA hEarlier forestA hFresh trace).trans hCoreEq
  have hPeerLC := wave_boundary_winning_report_peer_level_core run distinct onePort hkLtA hEarlier forestA hFresh trace
  rw [trace.owner, hLevW, hCoreEq] at hPeerLC
  obtain ⟨a_x, haxLt, _, q_ax, val_ax, t_ax, hqaxSrc, hSendAx, _⟩ :=
    (show WinningParentReportAt r (W.source trace.parent) k_w by rw [trace.owner]; exact hWin).searching_epoch_has_prior_report
      run trace.localInstall hLocS
  -- Helper: any node `u` that enters `(l, some f)` at `inst_u < t` and is `.searching` at `t` (`k_w ≤ t < a`) gives `False`,
  -- proved by strong induction on `inst_u`!
  have hByInst : ∀ inst_u u t, inst_u < t → k_w ≤ t → t < a →
      (r.stateAt inst_u (.inl u)).level < l →
      (r.stateAt (inst_u + 1) (.inl u)).level = l →
      (r.stateAt t (.inl u)).level = l →
      (r.stateAt t (.inl u)).core = some f →
      (r.stateAt t (.inl u)).phase = .searching → False := by
    intro inst_u
    induction inst_u using Nat.strong_induction_on with
    | ind inst_u ih =>
      intro u t hInstLt hkwLe htLt hLevPre hLevPost hLevT hCoreT hPhT
      -- Since `level(inst_u, u) < l = level(inst_u + 1, u)`, `inst_u` is an `Initiate` installation `(q_u, .initiate l f mode_u)`!
      obtain ⟨k_i, hki1, hki2, _, u_i, q_u, l_u, f_u, mode_u, tl_i, hEvI, hHdI, hLevI1, _⟩ :=
        level_threshold_crossing_has_initiate run (Nat.le_succ inst_u) hLevPre hLevPost.ge
      have hkiEq : k_i = inst_u := by omega
      subst k_i
      have hPostI : r.stateAt (inst_u + 1) = u_i := by simp only [Path.stateAt, hEvI]
      have hLuEq : l_u = l := by rw [← hLevPost, hPostI, hLevI1]
      subst l_u
      have hNoInstIT := hNoInstOfEq u (by omega : inst_u + 1 ≤ t) htLt (hLevPost.trans hLevT.symm)
      have hFuEq : f_u = f := by
        have hC1 : (r.stateAt (inst_u + 1) (.inl u)).core = some f_u := by
          rw [hPostI, service_head_effect run.2 hEvI hHdI]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
        have hMeta := (metadata_preserved_without_installation run (by omega : inst_u + 1 ≤ t) hNoInstIT).1
        rw [hCoreT, hC1] at hMeta; exact Option.some.inj hMeta.symm
      subst f_u
      have hModeS : mode_u = .searching := by
        cases mode_u with
        | searching => rfl
        | settled =>
          exfalso
          have hS1 : (r.stateAt (inst_u + 1) (.inl u)).phase = .settled := by
            rw [hPostI, service_head_effect run.2 hEvI hHdI]; simp [dispatch, receiveInitiate]
          have hST := settled_or_halted_persists_without_installation run u (by omega : inst_u + 1 ≤ t) hNoInstIT (Or.inl hS1)
          rcases hST with hST | hST <;> (rw [hPhT] at hST; cases hST)
      subst hModeS
      -- Obtain physical send `s_u < inst_u` of `(W.reverse q_u, .initiate l f .searching)` by `v_u := W.target q_u`.
      have hSrcQu : W.source q_u = u := (inbox_packet_has_receive run inst_u (hHdI ▸ List.mem_cons_self ..)).1
      obtain ⟨_, d_u, hduLt, _, hRecvU⟩ := inbox_packet_has_receive run inst_u (hHdI ▸ List.mem_cons_self ..)
      obtain ⟨s_u, hsuLt, u_su, hSendU, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q_u) run hRecvU
      set v_u := W.target q_u
      have hUiLev : (u_i (.inl u)).level = l := by rw [← hPostI, hLevPost]
      rw [hUiLev] at hSendU
      -- Classify `s_u` (`sent_initiate_advertises_current_tag_or_successor`):
      rcases sent_initiate_advertises_current_tag_or_successor run hSendU with ⟨hCoreSu, hLevSu⟩ | ⟨_, hWgtSu, _⟩
      · -- `s_u` is a `CountedSearchSend` at `v_u` in `(l, some f)`!
        have hCoreSu' : (r.stateAt s_u (.inl v_u)).core = some f := by
          have hEqSrc : W.source (W.reverse q_u) = v_u := W.source_reverse q_u
          exact hEqSrc ▸ hCoreSu
        have hLevSu' : (r.stateAt s_u (.inl v_u)).level = l := by
          have hEqSrc : W.source (W.reverse q_u) = v_u := W.source_reverse q_u
          exact hEqSrc ▸ hLevSu
        have hCountedSu : CountedSearchSend (G := W.toLinks) r v_u s_u :=
          ⟨W.reverse q_u, l, f, u_su, hSendU, W.source_reverse q_u, hLevSu'.symm⟩
        -- Find `inst_v < s_u` where `v_u` entered level `l`.
        have hLev0V : (r.stateAt 0 (.inl v_u)).level = 0 := by
          have h := run.1 (.inl v_u)
          simp [PointToPoint.family, endpoints, process] at h
          change (r.start (.inl v_u)).level = 0; rw [h]; rfl
        obtain ⟨inst_v, _, hInstVLt, hLevVPre, u_iv, _, l_iv, _, _, _, hEvIv, _, hLevIv1, hGeIv⟩ :=
          level_threshold_crossing_has_initiate run (Nat.zero_le s_u) (by omega) hLevSu'.ge
        have hPostIv : r.stateAt (inst_v + 1) = u_iv := by simp only [Path.stateAt, hEvIv]
        have hMonIv := hMono v_u (by omega : inst_v + 1 ≤ s_u) (by omega)
        have hLevIvPost : (r.stateAt (inst_v + 1) (.inl v_u)).level = l := by
          rw [hPostIv, hLevIv1] at hMonIv ⊢; omega
        have hPhSu : (r.stateAt s_u (.inl v_u)).phase = .searching := by
          have h := counted_search_send_sender_searching run hSendU hLevSu.symm
          have hEqSrc : W.source (W.reverse q_u) = v_u := W.source_reverse q_u
          exact hEqSrc ▸ h
        by_cases hKwLeSu : k_w ≤ s_u
        · exact ih inst_v (by omega) v_u s_u hInstVLt hKwLeSu (by omega) hLevVPre hLevIvPost hLevSu' hCoreSu' hPhSu
        · have hMonV := hMono v_u (by omega : s_u ≤ k_w) hkLtA
          rcases eq_or_lt_of_le (show l ≤ (r.stateAt k_w (.inl v_u)).level by omega) with hLevKwV | hGtKwV
          · have hNoInstVKw := hNoInstOfEq v_u (by omega : s_u ≤ k_w) hkLtA (by omega)
            have hCoreKwV : (r.stateAt k_w (.inl v_u)).core = some f :=
              (metadata_preserved_without_installation run (by omega : s_u ≤ k_w) hNoInstVKw).1.trans hCoreSu'
            cases hPhKwV : (r.stateAt k_w (.inl v_u)).phase with
            | searching =>
              exact ih inst_v (by omega) v_u k_w (by omega) (le_refl k_w) hkLtA hLevVPre hLevIvPost hLevKwV.symm hCoreKwV hPhKwV
            | asleep =>
              have := coreless_level_invariant.stateAt run k_w v_u (sleeping_core_invariant.stateAt run k_w v_u hPhKwV)
              omega
            | settled =>
              obtain ⟨r_v, hSuLtRv, hRvLeKw, hZeroRv⟩ :=
                searching_to_settled_has_zero_reportsDue run (by omega : s_u ≤ k_w) hNoInstVKw hPhSu hPhKwV
              obtain ⟨a_u, haLtRv, orig_u, hReqEq⟩ :=
                wave_boundary_zero_reportsDue_debits_all_counted_sends run (by omega : r_v < a) hSuLtRv hEarlier hCountedSu hZeroRv
              -- `orig_u.debit.sentAt < a_u < r_v ≤ k_w ≤ t` is a `Report` send by `u` in `(l, some f)`!
              have hOrigSend := orig_u.epoch.sendEvent
              rw [hReqEq] at hOrigSend
              rw [hSendU] at hOrigSend
              injection hOrigSend with hPair; injection hPair with hAct _
              injection hAct with hPortEq hPktEq; injection hPktEq with hL' hF' _
              have hDebTgt : W.target orig_u.debit.port = u := by
                rw [← hPortEq, W.target_reverse, hSrcQu]
              have hRepSent := orig_u.debit.sendEvent
              have hRepSettled : (r.stateAt orig_u.debit.sentAt (.inl u)).phase = .settled := by
                have h := (sent_report_has_ready_minimum run hRepSent).2.2.2.1
                rwa [W.source_reverse, hDebTgt] at h
              have hInstU' : orig_u.epoch.installation < orig_u.debit.sentAt := orig_u.epoch.beforeReport
              have hRepLtT : orig_u.debit.sentAt < t := by
                have h1 := orig_u.debit.sendBeforeDelivery
                have h2 := orig_u.debit.deliveryBeforeService
                omega
              have hRepLev : (r.stateAt orig_u.debit.sentAt (.inl u)).level = l := by
                have hPostO : r.stateAt (orig_u.epoch.installation + 1) = orig_u.epoch.installedState := by
                  have hE := orig_u.epoch.installationEvent; simp only [Path.stateAt, hE]
                have hInO : (r.stateAt orig_u.epoch.installation (.inl u)).inbox =
                    (W.reverse orig_u.debit.port, .initiate orig_u.epoch.level orig_u.epoch.core orig_u.epoch.mode) ::
                      orig_u.epoch.installationLabels.map Prod.snd := by
                  have hEr := (inbox_occurrences_erase W.toLinks run u orig_u.epoch.installation).symm
                  have hOcc := orig_u.epoch.installationHead; rw [hDebTgt] at hOcc
                  rw [hOcc, List.map_cons] at hEr; exact hEr
                have hEvO : r.events.get? orig_u.epoch.installation = some (.internal u (), orig_u.epoch.installedState) := by
                  have h := orig_u.epoch.installationEvent; rwa [hDebTgt] at h
                have hLevO1 : (r.stateAt (orig_u.epoch.installation + 1) (.inl u)).level = l := by
                  rw [hPostO, service_head_effect run.2 hEvO hInO, dispatch_initiate_sets_level, ← hL']
                have hStabO := orig_u.epoch.stable; rw [hDebTgt] at hStabO
                have hMetaO := (metadata_preserved_without_installation run (by omega : orig_u.epoch.installation + 1 ≤ orig_u.debit.sentAt) hStabO).2.1
                rw [hMetaO, hLevO1]
              have hNoInstRepT := hNoInstOfEq u hRepLtT.le htLt (by omega)
              have hST := settled_or_halted_persists_without_installation run u hRepLtT.le hNoInstRepT (Or.inl hRepSettled)
              rcases hST with hST | hST <;> (rw [hPhT] at hST; cases hST)
            | halted =>
              have hNoInstSuKw := hNoInstOfEq v_u (by omega : s_u ≤ k_w) hkLtA (by omega)
              have hExSettled : ∃ m_s, s_u ≤ m_s ∧ m_s < k_w ∧ (r.stateAt m_s (.inl v_u)).phase = .settled := by
                have hInd : ∀ d, s_u + d ≤ k_w → (r.stateAt (s_u + d) (.inl v_u)).phase = .halted →
                    ∃ m_s, s_u ≤ m_s ∧ m_s < s_u + d ∧ (r.stateAt m_s (.inl v_u)).phase = .settled := by
                  intro d
                  induction d with
                  | zero => intro _ hH; rw [Nat.add_zero, hPhSu] at hH; cases hH
                  | succ d ih =>
                    intro hd hH
                    cases hP' : (r.stateAt (s_u + d) (.inl v_u)).phase with
                    | settled => exact ⟨s_u + d, by omega, by omega, hP'⟩
                    | halted =>
                      obtain ⟨m_s, h1, h2, h3⟩ := ih (by omega) hP'
                      exact ⟨m_s, h1, by omega, h3⟩
                    | asleep =>
                      have h := coreless_level_invariant.stateAt run (s_u + d) v_u
                        (sleeping_core_invariant.stateAt run (s_u + d) v_u hP')
                      have hM := hMono v_u (by omega : s_u ≤ s_u + d) (by omega)
                      omega
                    | searching =>
                      exfalso
                      cases hEv' : r.events.get? (s_u + d) with
                      | none => simp [Path.stateAt, hEv', hP'] at hH
                      | some next =>
                        obtain ⟨act', u'⟩ := next
                        have hPost' : r.stateAt (s_u + (d + 1)) = u' := by
                          change r.stateAt (s_u + d + 1) = u'; simp only [Path.stateAt, hEv']
                        rw [hPost'] at hH
                        have hStep' := run.2 (s_u + d) act' u' hEv'
                        have hP2 := hStep'.2 (.inl v_u)
                        unfold Participates at hP2; split at hP2
                        · change u' (.inl v_u) = r.stateAt (s_u + d) (.inl v_u) at hP2; rw [hP2, hP'] at hH; cases hH
                        · cases act' with
                          | respond _ y => exact nomatch y
                          | stop _ => rcases hP2 with ⟨_, hEq⟩; rw [hEq, hP'] at hH; cases hH
                          | receive _ _ => rcases hP2 with ⟨_, hEq⟩; rw [hEq, hP'] at hH; cases hH
                          | send _ _ => rcases hP2 with ⟨_, _, _, _, hEq⟩; rw [hEq, hP'] at hH; cases hH
                          | invoke _ _ =>
                            rcases hP2 with ⟨_, hEq⟩; rw [hEq] at hH; unfold wakeInput at hH
                            by_cases hSt : (r.stateAt (s_u + d) (.inl v_u)).stopped = true
                            · simp [hSt, hP'] at hH
                            · simp [hSt, wake, hP'] at hH
                          | internal actor u_i =>
                            cases u_i
                            by_cases hAct : actor = v_u
                            · subst actor
                              cases hInb : (r.stateAt (s_u + d) (.inl v_u)).inbox with
                              | nil => exact (hP2.2.2.2.1 hInb).elim
                              | cons hd' tl' =>
                                obtain ⟨q', pkt'⟩ := hd'
                                rw [service_head_effect run.2 hEv' hInb] at hH
                                have hWS : (wake (W.incident v_u) W.weight {r.stateAt (s_u + d) (.inl v_u) with inbox := tl'}).phase = .searching := by
                                  unfold wake; simp [hP']
                                cases pkt' with
                                | initiate l' f' m' => exact (hNoInstSuKw (s_u + d) (by omega) (by omega) u' q' l' f' m' tl' hEv' hInb).elim
                                | connect _ =>
                                  simp only [dispatch, receiveConnect] at hH
                                  generalize wake (W.incident v_u) W.weight {r.stateAt (s_u + d) (.inl v_u) with inbox := tl'} = w' at hWS hH
                                  split at hH
                                  · cases hC : w'.core with
                                    | none => simp [hC, select, hWS] at hH
                                    | some _ => simp [hC, hWS, emit, select] at hH
                                  · by_cases hB : w'.status q' = .basic <;> simp [hB, defer, emit, hWS] at hH
                                | test _ _ =>
                                  simp only [dispatch, receiveTest] at hH
                                  generalize wake (W.incident v_u) W.weight {r.stateAt (s_u + d) (.inl v_u) with inbox := tl'} = w' at hWS hH
                                  split at hH
                                  · simp [defer, hWS] at hH
                                  · split at hH
                                    · simp [emit, hWS] at hH
                                    · split at hH
                                      · exact probe_ne_halted _ _ _ (by rw [rejectBasic_phase]; exact hWS) hH
                                      · simp [emit, rejectBasic_phase, hWS] at hH
                                | accept =>
                                  simp only [dispatch] at hH
                                  exact relayReport_ne_halted _ (by rw [updateBest_phase]; exact hP') hH
                                | reject =>
                                  simp only [dispatch] at hH
                                  exact probe_ne_halted _ _ _ (by rw [rejectBasic_phase]; exact hP') hH
                                | report _ =>
                                  simp only [dispatch, receiveReport] at hH
                                  by_cases hEqP : (r.stateAt (s_u + d) (.inl v_u)).parent = some q'
                                  · simp [hEqP, hP', defer] at hH
                                  · simp only [hEqP, ne_eq, not_false_eq_true, ↓reduceIte] at hH
                                    exact relayReport_ne_halted _ (by rw [updateBest_phase]; exact hP') hH
                                | changeRoot =>
                                  simp only [dispatch] at hH
                                  rw [followBest_phase_eq] at hH; simp [hP'] at hH
                            · rw [internal_other_node W.toLinks hStep' hAct, hP'] at hH; cases hH
                have hSub : s_u + (k_w - s_u) = k_w := by omega
                obtain ⟨m_s, h1, h2, h3⟩ := hInd (k_w - s_u) (by omega) (by rwa [hSub])
                exact ⟨m_s, h1, by omega, h3⟩
              obtain ⟨m_s, hsuLeMs, hmsLtKw, hPhMs⟩ := hExSettled
              obtain ⟨r_v, hSuLtRv, hRvLeMs, hZeroRv⟩ :=
                searching_to_settled_has_zero_reportsDue run hsuLeMs
                  (fun z hz1 hz2 => hNoInstSuKw z hz1 (by omega)) hPhSu hPhMs
              obtain ⟨a_u, haLtRv, orig_u, hReqEq⟩ :=
                wave_boundary_zero_reportsDue_debits_all_counted_sends run (by omega : r_v < a) hSuLtRv hEarlier hCountedSu hZeroRv
              have hOrigSend := orig_u.epoch.sendEvent
              rw [hReqEq, hSendU] at hOrigSend
              injection hOrigSend with hPair; injection hPair with hAct _
              injection hAct with hPortEq hPktEq; injection hPktEq with hL' _ _
              have hDebTgt : W.target orig_u.debit.port = u := by rw [← hPortEq, W.target_reverse, hSrcQu]
              have hRepSettled : (r.stateAt orig_u.debit.sentAt (.inl u)).phase = .settled := by
                have h := (sent_report_has_ready_minimum run orig_u.debit.sendEvent).2.2.2.1
                rwa [W.source_reverse, hDebTgt] at h
              have hRepLtT : orig_u.debit.sentAt < t := by
                have h1 := orig_u.debit.sendBeforeDelivery; have h2 := orig_u.debit.deliveryBeforeService; omega
              have hInstU' : orig_u.epoch.installation < orig_u.debit.sentAt := orig_u.epoch.beforeReport
              have hRepLev : (r.stateAt orig_u.debit.sentAt (.inl u)).level = l := by
                have hPostO : r.stateAt (orig_u.epoch.installation + 1) = orig_u.epoch.installedState := by
                  have hE := orig_u.epoch.installationEvent; simp only [Path.stateAt, hE]
                have hInO : (r.stateAt orig_u.epoch.installation (.inl u)).inbox =
                    (W.reverse orig_u.debit.port, .initiate orig_u.epoch.level orig_u.epoch.core orig_u.epoch.mode) ::
                      orig_u.epoch.installationLabels.map Prod.snd := by
                  have hEr := (inbox_occurrences_erase W.toLinks run u orig_u.epoch.installation).symm
                  have hOcc := orig_u.epoch.installationHead; rw [hDebTgt] at hOcc
                  rw [hOcc, List.map_cons] at hEr; exact hEr
                have hEvO : r.events.get? orig_u.epoch.installation = some (.internal u (), orig_u.epoch.installedState) := by
                  have h := orig_u.epoch.installationEvent; rwa [hDebTgt] at h
                have hLevO1 : (r.stateAt (orig_u.epoch.installation + 1) (.inl u)).level = l := by
                  rw [hPostO, service_head_effect run.2 hEvO hInO, dispatch_initiate_sets_level, ← hL']
                have hStabO := orig_u.epoch.stable; rw [hDebTgt] at hStabO
                have hMetaO := (metadata_preserved_without_installation run (by omega : orig_u.epoch.installation + 1 ≤ orig_u.debit.sentAt) hStabO).2.1
                rw [hMetaO, hLevO1]
              have hNoInstRepT := hNoInstOfEq u hRepLtT.le htLt (by omega)
              have hST := settled_or_halted_persists_without_installation run u hRepLtT.le hNoInstRepT (Or.inl hRepSettled)
              rcases hST with hST | hST <;> (rw [hPhT] at hST; cases hST)
          · -- `l < level(k_w, v_u)`: `v_u` exited `(l, some f)` before `k_w`, contradicting `hNoConnectBefore` via the preceding GHS lemma!
            obtain ⟨z_v, hsuLeZv, hzvLtKw, hLevZvLt, u_zv, q_zv, l_zv, f_zv, m_zv, tl_zv, hEvZv, hHdZv, _, _⟩ :=
              level_threshold_crossing_has_initiate run (by omega : s_u ≤ k_w) (by omega : (r.stateAt s_u (.inl v_u)).level < l + 1)
                (by omega : l + 1 ≤ (r.stateAt k_w (.inl v_u)).level)
            have hMonZv := hMono v_u hsuLeZv (by omega)
            have hLevZvEq : (r.stateAt z_v (.inl v_u)).level = l := by omega
            have hNoInstSuZv := hNoInstOfEq v_u hsuLeZv (by omega) (by omega)
            have hCoreZv : (r.stateAt z_v (.inl v_u)).core = some f :=
              (metadata_preserved_without_installation run hsuLeZv hNoInstSuZv).1.trans hCoreSu'
            obtain ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLtMin, hSrcMin, hSendC, hCoreC⟩ :=
              wave_boundary_fragment_exit_at_connect run distinct onePort hjLe (by omega : z_v < j) hlPos
                hEarlier forestA hNoDouble hCRPar hFreshAll hLevZvEq hCoreZv hEvZv hHdZv
            exact hNoConnectBefore s_c (by omega) q_min t_c hSendC (by rwa [hSrcMin])
      · -- `s_u` is `announce`: `f = W.weight (W.reverse q_u) = W.weight q_u`, so by `distinct` + `onePort`, `u = x_w` or `u = y_w`!
        have hWgtQu : W.weight q_u = f := by rw [← W.weight_reverse, ← hWgtSu]
        have hGraphEdge (q : Port) : s(W.source q, W.target q) ∈ W.graph.edgeSet :=
          (W.adjacent_iff _ _).mpr ⟨q, rfl, rfl⟩
        have hEdgeEq : s(W.source q_u, W.target q_u) = s(W.source trace.parent, W.target trace.parent) :=
          distinct (hGraphEdge _) (hGraphEdge _) (by simpa only [← W.correct_weight] using hWgtQu.trans hWgtEq.symm)
        rw [Sym2.eq_iff] at hEdgeEq
        rcases hEdgeEq with ⟨hS, _⟩ | ⟨hS, _⟩
        · -- `u = x_w`: `x_w` sent `Report` at `a_x < k_w ≤ t`!
          have huEq : u = x_w := hSrcQu.symm.trans (hS.trans trace.owner)
          have hAxSettled : (r.stateAt a_x (.inl x_w)).phase = .settled := by
            have h := (sent_report_has_ready_minimum run hSendAx).2.2.2.1
            rw [hqaxSrc, trace.owner] at h; exact h
          have hAxLev : (r.stateAt a_x (.inl x_w)).level = l := by
            have hEp := trace.localInstall.epoch; rw [trace.owner] at hEp
            have hMeta := (metadata_preserved_without_installation run haxLt.le (fun z hz1 hz2 => hEp z (by omega) hz2)).2.1
            rw [hLevW] at hMeta; exact hMeta.symm
          have hPhTX : (r.stateAt t (.inl x_w)).phase = .searching := huEq ▸ hPhT
          have hLevTX : (r.stateAt t (.inl x_w)).level = l := huEq ▸ hLevT
          have hNoInstAxT := hNoInstOfEq x_w (by omega : a_x ≤ t) htLt (by omega)
          have hST := settled_or_halted_persists_without_installation run x_w (by omega : a_x ≤ t) hNoInstAxT (Or.inl hAxSettled)
          rcases hST with hST | hST <;> (rw [hPhTX] at hST; cases hST)
        · -- `u = W.target trace.parent`: `y_w` sent `Report` at `trace.peerSend < k_w ≤ t`!
          have huEq : u = W.target trace.parent := hSrcQu.symm.trans hS
          have hPeerSettled : (r.stateAt trace.peerSend (.inl (W.target trace.parent))).phase = .settled := by
            have h := (sent_report_has_ready_minimum run trace.peerSent).2.2.2.1
            rwa [W.source_reverse] at h
          have hPeerLtK : trace.peerSend < k_w := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
          have hPhTY : (r.stateAt t (.inl (W.target trace.parent))).phase = .searching := huEq ▸ hPhT
          have hLevTY : (r.stateAt t (.inl (W.target trace.parent))).level = l := huEq ▸ hLevT
          have hNoInstPT := hNoInstOfEq (W.target trace.parent) (by omega : trace.peerSend ≤ t) htLt (by omega)
          have hST := settled_or_halted_persists_without_installation run (W.target trace.parent) (by omega : trace.peerSend ≤ t) hNoInstPT (Or.inl hPeerSettled)
          rcases hST with hST | hST <;> (rw [hPhTY] at hST; cases hST)
  -- Main invocation: find `inst_u < t` where `u` entered level `l`.
  intro u t hkwLe htLt hLevT hCoreT hPhT
  have hLev0U : (r.stateAt 0 (.inl u)).level = 0 := by
    have h := run.1 (.inl u)
    simp [PointToPoint.family, endpoints, process] at h
    change (r.start (.inl u)).level = 0; rw [h]; rfl
  obtain ⟨inst_u, _, hInstLt, hLevPre, u_iu, _, l_iu, _, _, _, hEvIu, _, hLevIu1, hGeIu⟩ :=
    level_threshold_crossing_has_initiate run (Nat.zero_le t) (by omega) (by omega : l ≤ (r.stateAt t (.inl u)).level)
  have hPostIu : r.stateAt (inst_u + 1) = u_iu := by simp only [Path.stateAt, hEvIu]
  have hMonIu := hMono u (by omega : inst_u + 1 ≤ t) htLt
  have hLevIuPost : (r.stateAt (inst_u + 1) (.inl u)).level = l := by
    rw [hPostIu, hLevIu1] at hMonIu ⊢; omega
  exact hByInst inst_u u t hInstLt hkwLe htLt hLevPre hLevIuPost hLevT hCoreT hPhT


end DistributedAlgorithms.GHS.Protocol

