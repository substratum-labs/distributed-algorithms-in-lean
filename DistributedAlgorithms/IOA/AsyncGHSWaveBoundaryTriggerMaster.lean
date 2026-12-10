import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryConnectTracing

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Step A of the master trigger induction: under `distinct`, `onePort`,
`WaveBoundaryCertificate < a`, acyclic `BranchGraph`, and `< j` trigger
invariants (`j < a`), `ChangeRootFromParentAt W r j` holds. -/
theorem wave_boundary_changeRoot_from_parent_step
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j : Nat} (hjLe : j ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k) :
    ChangeRootFromParentAt W r j := by
  intro i p_cr u tail hEvJ hHdJ
  have hSrcPcr : W.source p_cr = i := (inbox_packet_has_receive run j (hHdJ ▸ List.mem_cons_self ..)).1
  set y := W.target p_cr
  set e := W.reverse p_cr
  have hSrcE : W.source e = y := W.source_reverse p_cr
  have hTgtE : W.target e = i := by rw [W.target_reverse, hSrcPcr]
  -- Construct `orig_cr : ConsumedRoutingInput W.toLinks r j` from the head of `inboxOccurrences` at `j`.
  have hErJ := (inbox_occurrences_erase W.toLinks run i j).symm
  rw [hHdJ] at hErJ
  cases hOccJ : inboxOccurrences W.toLinks r i j with
  | nil => simp [hOccJ] at hErJ
  | cons entry labels_j =>
    rw [hOccJ, List.map_cons] at hErJ
    injection hErJ with hEntryEq _
    obtain ⟨d_cr, p_cr', pkt_cr'⟩ := entry
    have hpEq : p_cr' = p_cr := (congrArg Prod.fst hEntryEq).symm
    have hPktEq : pkt_cr' = .changeRoot := (congrArg Prod.snd hEntryEq).symm
    subst p_cr'; subst pkt_cr'
    obtain ⟨hdCrLt, u_dcr, hRecvCR, hTgtCR⟩ :=
      inbox_occurrence_label_is_delivery W.toLinks (hOccJ ▸ List.mem_cons_self ..)
    obtain ⟨s_cr, hsCrLt, u_scr, hSendCR, hOrdCR⟩ := receive_has_wire_occurrence run hRecvCR
    have hPopJ : (u (.inl i)).inbox = labels_j.map Prod.snd := by
      have hRaw : (r.stateAt j (.inl i)).inbox = (p_cr, Packet.changeRoot) :: labels_j.map Prod.snd := by
        have h := (inbox_occurrences_erase W.toLinks run i j).symm
        rw [hOccJ, List.map_cons] at h; exact h
      rw [service_head_effect run.2 hEvJ hRaw]
      simp only [dispatch, followBest]
      cases (r.stateAt j (.inl i)).bestHop with
      | none => rfl
      | some q => by_cases hBr : (r.stateAt j (.inl i)).status q = .branch <;> simp [hBr, emit, select]
    let orig_cr : ConsumedRoutingInput W.toLinks r j :=
      { wire := e
        packet := .changeRoot
        sentAt := s_cr
        receivedAt := d_cr
        sendState := u_scr
        receiveState := u_dcr
        serviceState := u
        labels := labels_j
        sent := hSendCR
        received := hRecvCR
        handled := by rwa [hTgtE]
        head := by rw [hTgtE, W.reverse_reverse]; exact hOccJ
        popped := by rwa [hTgtE]
        ordinal := hOrdCR }
    -- Classify `hSendCR` via the preceding GHS lemma (window-retaining wrapper).
    obtain ⟨j_y, hjyLt, u_y, p_y, m_y, tail_y, hEvY, hHdY, _, _, hTrigY, hWinY, hArms⟩ :=
      wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger run onePort
        (by omega : s_cr < a) hEarlier hSendCR
    rw [hSrcE] at hEvY hHdY hTrigY hWinY hArms
    rcases hArms with ⟨c_mark, hcmLt, u_c, p_c, m_c, tail_c, hEvC, hHdC, hNoInstCY, hTrigC⟩ |
        ⟨a_bh, habhLt, u_a, v, tail_a, hEvA, hHdA, hNotParA, hNoInstAY, _⟩
    · exact (hNoDouble j_y (by omega) y c_mark u_c p_c m_c tail_c u_y p_y m_y tail_y
        hcmLt hNoInstCY hEvC hHdC hTrigC hEvY hHdY hTrigY).elim
    · -- `a_bh` is a `ChildReportDebit r y a_bh`: extract `CountedDebitOrigin`!
      have hDebA : ChildReportDebit r y a_bh := ⟨e, some v, u_a, tail_a, hEvA, hHdA, hNotParA⟩
      obtain ⟨orig⟩ := (hEarlier a_bh (by omega)).ext.boundary.origins y hDebA
      have hErA := (inbox_occurrences_erase W.toLinks run y a_bh).symm
      rw [orig.debit.head, List.map_cons, hHdA] at hErA
      injection hErA with hPairA _
      have hPortA : orig.debit.port = e := (congrArg Prod.fst hPairA).symm
      have hValA : orig.debit.value = some v := by
        have h := (congrArg Prod.snd hPairA).symm; injection h
      set s_rep := orig.debit.sentAt
      set d_rep := orig.debit.deliveredAt
      set l := orig.epoch.level
      set f := orig.epoch.core
      have hsRepLtD : s_rep < d_rep := orig.debit.sendBeforeDelivery
      have hdRepLtA : d_rep < a_bh := orig.debit.deliveryBeforeService
      have hTgtPort : W.target orig.debit.port = i := by rw [hPortA, hTgtE]
      have hInstPost : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by
        have hE := orig.epoch.installationEvent; simp only [Path.stateAt, hE]
      have hInstEvI : r.events.get? orig.epoch.installation = some (.internal i (), orig.epoch.installedState) := by
        have h := orig.epoch.installationEvent; rwa [hTgtPort] at h
      have hInstInI : (r.stateAt orig.epoch.installation (.inl i)).inbox =
          (p_cr, .initiate l f orig.epoch.mode) :: orig.epoch.installationLabels.map Prod.snd := by
        have hEr := (inbox_occurrences_erase W.toLinks run i orig.epoch.installation).symm
        have hOcc := orig.epoch.installationHead
        rw [hTgtPort, hPortA, W.reverse_reverse] at hOcc
        rw [hOcc, List.map_cons] at hEr; exact hEr
      have hInstLtSrep : orig.epoch.installation < s_rep := orig.epoch.beforeReport
      have hlPos : 0 < l := by
        have hStr := strict_initiate_wave_strict_install run (hEarlier orig.epoch.installation (by omega)).wave hInstInI
        omega
      have hStabI : NoInstallation r i (orig.epoch.installation + 1) s_rep := by
        have h := orig.epoch.stable; rwa [hTgtPort] at h
      have hMetaI := metadata_preserved_without_installation run (by omega : orig.epoch.installation + 1 ≤ s_rep) hStabI
      have hLevSrep : (r.stateAt s_rep (.inl i)).level = l := by
        have hL1 : (r.stateAt (orig.epoch.installation + 1) (.inl i)).level = l := by
          rw [hInstPost, service_head_effect run.2 hInstEvI hInstInI]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        rw [hMetaI.2.1, hL1]
      have hCoreSrep : (r.stateAt s_rep (.inl i)).core = some f := by
        have hC1 : (r.stateAt (orig.epoch.installation + 1) (.inl i)).core = some f := by
          rw [hInstPost, service_head_effect run.2 hInstEvI hInstInI]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
        rw [hMetaI.1, hC1]
      have hParSrep : (r.stateAt s_rep (.inl i)).parent = some p_cr := by
        have hP1 : (r.stateAt (orig.epoch.installation + 1) (.inl i)).parent = some p_cr := by
          rw [hInstPost, service_head_effect run.2 hInstEvI hInstInI]
          simp only [dispatch, receiveInitiate]
          cases orig.epoch.mode with
          | searching =>
            simp only [↓reduceIte]; unfold probe
            cases least _ _ with
            | none => unfold relayReport; split; · split <;> rfl
                      · rfl
            | some _ => rfl
          | settled => simp only [reduceCtorEq, ↓reduceIte]
        rw [hMetaI.2.2, hP1]
      -- Prove `NoInstallation r i s_rep j`!
      have hNoInstSrepJ : NoInstallation r i s_rep j := by
        classical
        by_contra hHasInst
        have hExZ : ∃ z, s_rep ≤ z ∧ z < j ∧
            ∃ u_z q_z l_z f_z m_z tl_z,
              r.events.get? z = some (.internal i (), u_z) ∧
              (r.stateAt z (.inl i)).inbox = (q_z, .initiate l_z f_z m_z) :: tl_z := by
          unfold NoInstallation at hHasInst; push Not at hHasInst; exact hHasInst
        let z := Nat.find hExZ
        obtain ⟨hsLeZ, hzLtJ, u_z, q_z, l_z, f_z, m_z, tl_z, hEvZ, hHdZ⟩ := Nat.find_spec hExZ
        have hNoInstSZ : NoInstallation r i s_rep z := fun k hk1 hk2 u' q' l' f' m' tl' hE hH =>
          Nat.find_min hExZ hk2 ⟨hk1, by omega, u', q', l', f', m', tl', hE, hH⟩
        have hMetaSZ := metadata_preserved_without_installation run hsLeZ hNoInstSZ
        have hLevZ : (r.stateAt z (.inl i)).level = l := hMetaSZ.2.1.trans hLevSrep
        have hCoreZ : (r.stateAt z (.inl i)).core = some f := hMetaSZ.1.trans hCoreSrep
        -- By earlier GHS (`wave_boundary_fragment_exit_at_connect`), there is a `Connect l` send `s_c < z < j` in `(l, some f)`!
        obtain ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLtMin, hSrcMin, hSendC, hCoreC⟩ :=
          wave_boundary_fragment_exit_at_connect run distinct onePort hjLe hzLtJ hlPos
            hEarlier forestA hNoDouble hCRPar hFreshAll hLevZ hCoreZ hEvZ hHdZ
        -- Also establish `(r.stateAt orig.epoch.requestSend (.inl y))` is in `(l, some f)`.
        set s_req := orig.epoch.requestSend
        have hsReqLtA : s_req < a_bh := orig.before
        obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, hLevCs⟩ := orig.counted
        have hReqSend := orig.epoch.sendEvent
        rw [hReqSend] at hSendCs
        injection hSendCs with hPairCs; injection hPairCs with hActCs _
        injection hActCs with hECs hPktCs; injection hPktCs with hLCs _ hModeCs
        have hLevReq : (r.stateAt s_req (.inl y)).level = l := by rw [← hLevCs, ← hLCs]
        have hCoreReq : (r.stateAt s_req (.inl y)).core = some f := by
          rw [hModeCs] at hReqSend
          rcases sent_initiate_advertises_current_tag_or_successor run hReqSend with ⟨hC, _⟩ | ⟨hSucc, _⟩
          · have hSrc : W.source orig.debit.port = y := by rw [hECs]; exact hSrcCs
            exact hSrc ▸ hC
          · have hSrc : W.source orig.debit.port = y := by rw [hECs]; exact hSrcCs
            have hS' : l = (r.stateAt s_req (.inl y)).level + 1 := hSrc ▸ hSucc
            omega
        -- Prove `NoInstallation r y s_req a_bh` (any exit before `a_bh` gives `Connect l` → `WinningParentReportAt` before `a_bh`, contradicting earlier GHS!).
        have hNoInstReqA : NoInstallation r y s_req a_bh := by
          by_contra hHasY
          have hExY : ∃ z_y, s_req ≤ z_y ∧ z_y < a_bh ∧
              ∃ u_zy q_zy l_zy f_zy m_zy tl_zy,
                r.events.get? z_y = some (.internal y (), u_zy) ∧
                (r.stateAt z_y (.inl y)).inbox = (q_zy, .initiate l_zy f_zy m_zy) :: tl_zy := by
            unfold NoInstallation at hHasY; push Not at hHasY; exact hHasY
          let z_y := Nat.find hExY
          obtain ⟨hsLeZy, hzyLtA, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy⟩ := Nat.find_spec hExY
          have hNoInstSZy : NoInstallation r y s_req z_y := fun k hk1 hk2 u' q' l' f' m' tl' hE hH =>
            Nat.find_min hExY hk2 ⟨hk1, by omega, u', q', l', f', m', tl', hE, hH⟩
          have hMetaZy := metadata_preserved_without_installation run hsLeZy hNoInstSZy
          have hLevZy : (r.stateAt z_y (.inl y)).level = l := hMetaZy.2.1.trans hLevReq
          have hCoreZy : (r.stateAt z_y (.inl y)).core = some f := hMetaZy.1.trans hCoreReq
          obtain ⟨m_min', hmMin'Le, w_min', q_min', s_c', t_c', hsc'LtMin, hSrcMin', hSendC', hCoreC'⟩ :=
            wave_boundary_fragment_exit_at_connect run distinct onePort hjLe (by omega : z_y < j) hlPos
              hEarlier forestA hNoDouble hCRPar hFreshAll hLevZy hCoreZy hEvZy hHdZy
          obtain ⟨k_w', hkw'Lt, x_w', hWin', hLevW', hCoreW'⟩ :=
            wave_boundary_connect_has_earlier_winning_report run hjLe (by omega : s_c' < j) hlPos
              hEarlier hCRPar hSendC' (by rwa [hSrcMin'])
          exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort hjLe
            (by omega : k_w' < j) (by omega : a_bh < j) (by omega : k_w' ≤ a_bh) hlPos
            hEarlier forestA hNoDouble hCRPar hFreshAll hWin' hLevW' hCoreW' orig rfl rfl
        have hNoInstReqJy : NoInstallation r y s_req j_y := fun k hk1 hk2 => by
          by_cases hkA : k < a_bh
          · exact hNoInstReqA k hk1 hkA
          · exact hNoInstAY k (by omega) hk2
        have hMetaReqJy := metadata_preserved_without_installation run (by omega : s_req ≤ j_y) hNoInstReqJy
        have hLevJy : (r.stateAt j_y (.inl y)).level = l := hMetaReqJy.2.1.trans hLevReq
        have hCoreJy : (r.stateAt j_y (.inl y)).core = some f := hMetaReqJy.1.trans hCoreReq
        -- Contradiction by the preceding GHS lemma (`wave_boundary_changeRoot_trigger_before_connect_impossible`)!
        exact wave_boundary_changeRoot_trigger_before_connect_impossible run distinct onePort hjLe
          (by omega : j_y < j) (by omega : s_c < j) hlPos hSrcE hEarlier forestA
          hNoDouble hCRPar hFreshAll hEvY hHdY hTrigY hLevJy hCoreJy
          orig_cr rfl rfl hjyLt hWinY hSendC (by rwa [hSrcMin])
      have hParJ : (r.stateAt j (.inl i)).parent = some p_cr :=
        (metadata_preserved_without_installation run (by omega : s_rep ≤ j) hNoInstSrepJ).2.2.trans hParSrep
      refine ⟨hParJ, orig_cr, rfl, rfl, s_rep, d_rep, a_bh, j_y, orig.debit.sentState, orig.debit.deliveredState,
        u_a, u_y, v, tail_a, orig.debit.labels, p_y, m_y, tail_y,
        hsRepLtD, hdRepLtA, habhLt, hjyLt, hsCrLt.trans hdCrLt, hNoInstSrepJ, hNoInstAY,
        ?_, ?_, ?_, hEvA, ?_, hHdA, hNotParA, hEvY, hHdY, hTrigY, hWinY⟩
      · have h := orig.debit.sendEvent; rw [hPortA, W.reverse_reverse, hValA] at h; exact h
      · have h := orig.debit.deliveryEvent; rw [hPortA, W.reverse_reverse, hValA] at h; exact h
      · have h := orig.debit.matchOrdinal; rw [hPortA, W.reverse_reverse] at h; exact h
      · have h := orig.debit.head; rw [hPortA, hValA] at h; exact h

/-- Step B of the master trigger induction: under `distinct`, `onePort`,
`WaveBoundaryCertificate < a`, acyclic `BranchGraph`, and `< j` trigger
invariants (`j < a`), `FreshWinningPeerReportAt W r j` holds. -/
theorem wave_boundary_fresh_winning_peer_report_step
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j : Nat} (hjLe : j ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k) :
    FreshWinningPeerReportAt W r j := by
  intro root trace
  by_contra hNotFresh
  set p := trace.parent
  set x := W.source p
  set y := W.target p
  set l := (r.stateAt j (.inl x)).level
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
  have hNeSend : trace.peerSend ≠ trace.localInstall.sentAt := by
    intro hEq
    have h1 := trace.peerSent; rw [hEq, trace.localInstall.sent] at h1
    injection h1 with hP; injection hP with hA _; injection hA with _ hPkt; cases hPkt
  have hOlder : trace.peerSend < trace.localInstall.sentAt := by omega
  -- FIFO on wire `W.reverse p`: `trace.peerDelivery < trace.localInstall.delivery < trace.localInstall.installation < j`.
  have hInstallHead := trace.localInstall.installedHead
  obtain ⟨hLocDelLtInst, u_locDel, hLocRecv, hLocHere⟩ :=
    inbox_occurrence_label_is_delivery W.toLinks (hInstallHead ▸ List.mem_cons_self ..)
  have hOlderDel : trace.peerDelivery < trace.localInstall.delivery :=
    wire_occurrence_receive_lt_of_send_lt hOlder trace.peerSent trace.ordinal trace.localInstall.ordinal
  have hAtJ : trace.peerDelivery ∈ inboxDeliveryLabels W.toLinks r x j := by
    obtain ⟨rest_j, hH⟩ := trace.labeled
    change inboxOccurrences W.toLinks r x j = (trace.peerDelivery, p, .report trace.value) :: rest_j at hH
    simp [inboxDeliveryLabels, hH]
  have hLocInstLtJ : trace.localInstall.installation < j := trace.localInstall.installedBeforeObservation
  have hPeerDelAtLocDel : trace.peerDelivery ∈ inboxDeliveryLabels W.toLinks r x trace.localInstall.delivery := by
    by_contra hNotMem
    exact inbox_delivery_label_absence_persists W.toLinks hOlderDel (by omega : trace.localInstall.delivery ≤ j) hNotMem hAtJ
  have hInstallLabels : inboxDeliveryLabels W.toLinks r x trace.localInstall.installation =
      trace.localInstall.delivery :: trace.localInstall.deliveryLabels.map Prod.fst := by
    have hH := trace.localInstall.installedHead
    change inboxOccurrences W.toLinks r x trace.localInstall.installation =
      (trace.localInstall.delivery, p, .initiate l trace.localInstall.core trace.localInstall.mode) ::
        trace.localInstall.deliveryLabels at hH
    simp [inboxDeliveryLabels, hH]
  obtain ⟨j_0, hLocDelLtJ0, hj0LtInst, u_0, rest_0, hEvJ0, hLblJ0⟩ :=
    pending_label_serviced_after_delivery W.toLinks hPeerDelAtLocDel hLocRecv hLocHere hLocDelLtInst hInstallLabels
  have hLocSentLtDel : trace.localInstall.sentAt < trace.localInstall.delivery := by
    obtain ⟨s', hs'Lt, _, hSend', hOrd'⟩ := receive_has_wire_occurrence run hLocRecv
    have hEq := wire_occurrence_send_unique trace.localInstall.sent hSend' trace.localInstall.ordinal hOrd'
    omega
  -- Extract `(r.stateAt j_0 (.inl x)).parent = some p ∧ (r.stateAt j_0 (.inl x)).phase = .searching`.
  have hParSearchJ0 : (r.stateAt j_0 (.inl x)).parent = some p ∧ (r.stateAt j_0 (.inl x)).phase = .searching := by
    cases hFront : inboxOccurrences W.toLinks r x j_0 with
    | nil => simp [inboxDeliveryLabels, hFront] at hLblJ0
    | cons entry labels =>
      obtain ⟨d, q, pkt⟩ := entry
      have hdEq : d = trace.peerDelivery := by
        simpa [inboxDeliveryLabels, hFront] using congrArg List.head? hLblJ0
      subst d
      obtain ⟨_, _, hActual, _⟩ := inbox_occurrence_label_is_delivery W.toLinks (hFront ▸ List.mem_cons_self ..)
      obtain ⟨hRev, hPkt⟩ := PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (hActual.symm.trans trace.peerDelivered)))
      have hqEq : q = p := by
        have h := congrArg W.reverse hRev
        simpa only [W.toLinks.reverse_reverse] using h
      subst q; subst pkt
      have hPar0 : (r.stateAt j_0 (.inl x)).parent = some p := by
        by_contra hNonPar
        exact nonparent_report_debit_label_cannot_recur run hEvJ0 hFront hNonPar (by omega : j_0 < j) hAtJ
      have hSearch0 : (r.stateAt j_0 (.inl x)).phase = .searching := by
        by_contra hOther
        have hRaw := (inbox_occurrences_erase W.toLinks run x j_0).symm
        rw [hFront, List.map_cons] at hRaw
        have hPopped : (u_0 (.inl x)).inbox = labels.map Prod.snd := by
          rw [service_head_effect run.2 hEvJ0 hRaw]
          simp [dispatch, receiveReport, hPar0, hOther]
          split
          · unfold followBest; split; · rfl
            · split <;> rfl
          · split <;> rfl
        exact consumed_head_label_cannot_recur hEvJ0 hFront hPopped (by omega : j_0 < j) hAtJ
      exact ⟨hPar0, hSearch0⟩
  obtain ⟨hParJ0, hSearchJ0⟩ := hParSearchJ0
  obtain ⟨old⟩ := latest_parent_has_precise_initiate run hParJ0
  set l_0 := (r.stateAt j_0 (.inl x)).level
  set f_0 := old.core
  have hCoreJ0 : (r.stateAt j_0 (.inl x)).core = some f_0 := old.coreAtObservation
  have hOldInstLtJ0 : old.installation < j_0 := old.installedBeforeObservation
  have hOldSentLtInst : old.sentAt < old.installation := old.sendBeforeInstallation
  have hl0Pos : 0 < l_0 := by
    have hEr := (inbox_occurrences_erase W.toLinks run x old.installation).symm
    rw [old.installedHead, List.map_cons] at hEr
    have hStr := strict_initiate_wave_strict_install run (hEarlier old.installation (by omega)).wave hEr
    change (r.stateAt old.installation (.inl x)).level < l_0 at hStr
    omega
  have hl0LtL : l_0 < l := by
    have hEr := (inbox_occurrences_erase W.toLinks run x trace.localInstall.installation).symm
    rw [hInstallHead, List.map_cons] at hEr
    have hStr := strict_initiate_wave_strict_install run (hEarlier trace.localInstall.installation (by omega)).wave hEr
    change (r.stateAt trace.localInstall.installation (.inl x)).level < l at hStr
    have hM := hMono x hj0LtInst.le (by omega)
    omega
  -- Helper: if `y` is in `(l_0, some f_0)` at some `t_y ≤ trace.localInstall.sentAt`, contradiction!
  have hContradictFromYInCore : ∀ t_y, t_y ≤ trace.localInstall.sentAt →
      (r.stateAt t_y (.inl y)).level = l_0 → (r.stateAt t_y (.inl y)).core = some f_0 → False := by
    intro t_y htyLe hLevTy hCoreTy
    have hSendYX := trace.localInstall.sent
    have hCaseHigh : l_0 < (r.stateAt trace.localInstall.sentAt (.inl y)).level → False := by
      intro hGt
      obtain ⟨z_y, htyLeZy, hzyLtSyx, hLevZyLt, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy, _, _⟩ :=
        level_threshold_crossing_has_initiate run htyLe (by omega : (r.stateAt t_y (.inl y)).level < l_0 + 1)
          (by omega : l_0 + 1 ≤ (r.stateAt trace.localInstall.sentAt (.inl y)).level)
      have hMonZy := hMono y htyLeZy (by omega)
      have hLevZyEq : (r.stateAt z_y (.inl y)).level = l_0 := by omega
      have hNoInstTyZy := hNoInstOfEq y htyLeZy (by omega) (by omega)
      have hCoreZy : (r.stateAt z_y (.inl y)).core = some f_0 :=
        (metadata_preserved_without_installation run htyLeZy hNoInstTyZy).1.trans hCoreTy
      obtain ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLtMin, hSrcMin, hSendC, hCoreC⟩ :=
        wave_boundary_fragment_exit_at_connect run distinct onePort hjLe (by omega : z_y < j) hl0Pos
          hEarlier forestA hNoDouble hCRPar hFreshAll hLevZyEq hCoreZy hEvZy hHdZy
      obtain ⟨k_w, hkwLt, x_w, hWinW, hLevW, hCoreW⟩ :=
        wave_boundary_connect_has_earlier_winning_report run hjLe (by omega : s_c < j) hl0Pos
          hEarlier hCRPar hSendC (by rwa [hSrcMin])
      exact wave_boundary_winning_report_excludes_searching run distinct onePort hjLe (by omega : k_w < j) hl0Pos
        hEarlier forestA hNoDouble hCRPar hFreshAll hWinW hLevW hCoreW
        (by omega : k_w ≤ j_0) (by omega : j_0 < a) rfl hCoreJ0 hSearchJ0
    rcases sent_initiate_advertises_current_tag_or_successor run hSendYX with ⟨_, hLevSyx⟩ | ⟨hSuccSyx, _, _⟩
    · rw [W.source_reverse] at hLevSyx
      have hLevSyx' : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l := hLevSyx
      exact hCaseHigh (by omega)
    · rw [W.source_reverse] at hSuccSyx
      have hLevSyx' : l = (r.stateAt trace.localInstall.sentAt (.inl y)).level + 1 := hSuccSyx
      by_cases hGt : l_0 < (r.stateAt trace.localInstall.sentAt (.inl y)).level
      · exact hCaseHigh hGt
      · have hLevSyxEq : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l_0 := by omega
        -- `trace.localInstall.sent` is `announce` at `c_y < trace.localInstall.sentAt` with `level(c_y, y) = l_0`,
        -- so `x` sent `(p, .connect tag_x)` at `s_cx < c_y < trace.localInstall.sentAt < j_0` with `tag_x ≥ l_0`!
        obtain ⟨c_y, hcyLt, u_cy, hEvCy, hWinCy, hCauseCy⟩ := sent_initiate_handler_cases run hSendYX
        rw [W.source_reverse] at hEvCy hWinCy hCauseCy
        rcases hCauseCy with ⟨hEq, _⟩ | ⟨tag_x, tl_cy, hHdCy, _, hAbsOrAnn⟩
        · have hEq' : l = (r.stateAt trace.localInstall.sentAt (.inl y)).level := hEq; omega
        · rcases hAbsOrAnn with ⟨_, hEq⟩ | ⟨hTagGe, _, _, _⟩
          · have hEq' : l = (r.stateAt trace.localInstall.sentAt (.inl y)).level := hEq; omega
          · have hWakeLevY : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy}).level =
                (r.stateAt c_y (.inl y)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hAsl))
            rw [hWakeLevY] at hTagGe
            have hLevCyEq : (r.stateAt c_y (.inl y)).level = l_0 := by
              have hNoInstCy : NoInstallation r y (c_y + 1) trace.localInstall.sentAt := by
                intro z hz1 hz2 u_z _ _ _ _ _ hEvZ _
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
                generalize wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl_cy} = wY at hWakeLevY ⊢
                split
                · cases wY.core with
                  | none => exact hWakeLevY
                  | some _ => by_cases hPh : wY.phase = .searching <;> simp [hPh, emit, select, hWakeLevY]
                · split <;> simp [defer, emit, hWakeLevY]
              have hMeta := (metadata_preserved_without_installation run (by omega : c_y + 1 ≤ trace.localInstall.sentAt) hNoInstCy).2.1
              rw [hMeta, hLevCy1] at hLevSyxEq; exact hLevSyxEq
            obtain ⟨_, s_cx, hscxLt, u_scx, hSendCx, hLevScx, _⟩ :=
              inbox_connect_has_level_witness run (hHdCy ▸ List.mem_cons_self ..)
            rw [W.reverse_reverse] at hSendCx
            have hLevScx' : (r.stateAt s_cx (.inl x)).level = tag_x := by
              have hEq : W.target (W.reverse p) = x := W.target_reverse p
              exact hEq ▸ hLevScx
            have hMonX := hMono x (by omega : s_cx ≤ j_0) (by omega)
            have hTagEq : tag_x = l_0 := by omega
            rw [hTagEq] at hSendCx hLevScx'
            have hNoInstScxJ0 := hNoInstOfEq x (by omega : s_cx ≤ j_0) (by omega) (by omega)
            have hCoreScx : (r.stateAt s_cx (.inl x)).core = some f_0 := by
              have hMeta := (metadata_preserved_without_installation run (by omega : s_cx ≤ j_0) hNoInstScxJ0).1
              rw [hCoreJ0] at hMeta; exact hMeta.symm
            obtain ⟨k_w, hkwLt, x_w, hWinW, hLevW, hCoreW⟩ :=
              wave_boundary_connect_has_earlier_winning_report run hjLe (by omega : s_cx < j) hl0Pos
                hEarlier hCRPar hSendCx hCoreScx
            exact wave_boundary_winning_report_excludes_searching run distinct onePort hjLe (by omega : k_w < j) hl0Pos
              hEarlier forestA hNoDouble hCRPar hFreshAll hWinW hLevW hCoreW
              (by omega : k_w ≤ j_0) (by omega : j_0 < a) rfl hCoreJ0 hSearchJ0
  -- Now classify `old.sent` (`sent_initiate_advertises_current_tag_or_successor`):
  rcases sent_initiate_advertises_current_tag_or_successor run old.sent with ⟨hCoreOld, hLevOld⟩ | ⟨hSuccOld, hWgtOld, _⟩
  · -- Case 1: `y` was already in `(l_0, some f_0)` at `old.sentAt`!
    rw [W.source_reverse] at hCoreOld hLevOld
    have hLevOld' : (r.stateAt old.sentAt (.inl y)).level = l_0 := hLevOld
    by_cases hOldLeSyx : old.sentAt ≤ trace.localInstall.sentAt
    · exact hContradictFromYInCore old.sentAt hOldLeSyx hLevOld' hCoreOld
    · -- `trace.localInstall.sentAt < old.sentAt`, so `level(s_yx, y) ≤ l_0` while `l > l_0`,
      -- hence `trace.localInstall.sent` is `announce` with `level(s_yx, y) = l_0 = level(old.sentAt, y)`!
      have hMonY := hMono y (by omega : trace.localInstall.sentAt ≤ old.sentAt) (by omega)
      rcases sent_initiate_advertises_current_tag_or_successor run trace.localInstall.sent with ⟨_, hLevSyx⟩ | ⟨hSuccSyx, _, _⟩
      · rw [W.source_reverse] at hLevSyx
        have hLevSyx' : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l := hLevSyx; omega
      · rw [W.source_reverse] at hSuccSyx
        have hLevSyx' : l = (r.stateAt trace.localInstall.sentAt (.inl y)).level + 1 := hSuccSyx
        have hLevSyxEq : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l_0 := by omega
        have hNoInstSyxOld := hNoInstOfEq y (by omega : trace.localInstall.sentAt ≤ old.sentAt) (by omega) (by omega)
        have hCoreSyx : (r.stateAt trace.localInstall.sentAt (.inl y)).core = some f_0 := by
          have hMeta := (metadata_preserved_without_installation run (by omega : trace.localInstall.sentAt ≤ old.sentAt) hNoInstSyxOld).1
          rw [hCoreOld] at hMeta; exact hMeta.symm
        exact hContradictFromYInCore trace.localInstall.sentAt (le_refl _) hLevSyxEq hCoreSyx
  · -- Case 2: `old.sent` is `announce` (`l_0 = level(old.sentAt, y) + 1`, `f_0 = W.weight (W.reverse p)`)!
    rw [W.source_reverse] at hSuccOld
    have hLevOld' : l_0 = (r.stateAt old.sentAt (.inl y)).level + 1 := hSuccOld
    have hSyxLevGe : l_0 ≤ (r.stateAt trace.localInstall.sentAt (.inl y)).level := by
      rcases sent_initiate_advertises_current_tag_or_successor run trace.localInstall.sent with ⟨_, hL⟩ | ⟨hS, _, _⟩
      · rw [W.source_reverse] at hL; have hL' : (r.stateAt trace.localInstall.sentAt (.inl y)).level = l := hL; omega
      · rw [W.source_reverse] at hS; have hS' : l = (r.stateAt trace.localInstall.sentAt (.inl y)).level + 1 := hS; omega
    have hOldLtSyx : old.sentAt < trace.localInstall.sentAt := by
      by_contra hGe; have hM := hMono y (by omega : trace.localInstall.sentAt ≤ old.sentAt) (by omega); omega
    -- Extract the `announce` completion `c_0 < old.sentAt` at `y` on `W.reverse p`.
    obtain ⟨c_0, hc0Lt, u_c0, hEvC0, hWinC0, hCauseC0⟩ := sent_initiate_handler_cases run old.sent
    rw [W.source_reverse] at hEvC0 hWinC0 hCauseC0
    have hC0Info : ∃ tag_0 tl_0, (r.stateAt c_0 (.inl y)).inbox = (W.reverse p, .connect tag_0) :: tl_0 ∧
        CompletedConnect (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0} (W.reverse p) tag_0 ∧
        (r.stateAt c_0 (.inl y)).level ≤ tag_0 ∧ (r.stateAt c_0 (.inl y)).level = l_0 - 1 := by
      rcases hCauseC0 with ⟨hEq, _⟩ | ⟨tag_0, tl_0, hHd0, hComp0, hAbsOrAnn0⟩
      · have hEq' : l_0 = (r.stateAt old.sentAt (.inl y)).level := hEq; omega
      · rcases hAbsOrAnn0 with ⟨_, hEq⟩ | ⟨hTagGe0, _, _, _⟩
        · have hEq' : l_0 = (r.stateAt old.sentAt (.inl y)).level := hEq; omega
        · have hWakeLev0 : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).level =
              (r.stateAt c_0 (.inl y)).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run c_0 y (sleeping_core_invariant.stateAt run c_0 y hAsl))
          rw [hWakeLev0] at hTagGe0
          have hNoInstC0 : NoInstallation r y (c_0 + 1) old.sentAt := by
            intro z hz1 hz2 u_z _ _ _ _ _ hEvZ _
            have hStepZ := run.2 z _ u_z hEvZ
            have hLocalZ : localStep W.toLinks y (r.stateAt z (.inl y)) (.internal y ()) (u_z (.inl y)) := by
              have hP := hStepZ.2 (.inl y); unfold Participates at hP; split at hP
              · rename_i hAbs
                simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
              · exact hP
            have hInZ := hWinC0 z (by omega) hz2.le
            rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
          have hPostC0 : r.stateAt (c_0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
          have hLevC01 : (r.stateAt (c_0 + 1) (.inl y)).level = (r.stateAt c_0 (.inl y)).level := by
            rw [hPostC0, service_head_effect run.2 hEvC0 hHd0]
            simp only [dispatch, receiveConnect]
            generalize wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0} = w0 at hWakeLev0 ⊢
            split
            · cases w0.core with
              | none => exact hWakeLev0
              | some _ => by_cases hPh : w0.phase = .searching <;> simp [hPh, emit, select, hWakeLev0]
            · by_cases hB : w0.status (W.reverse p) = .basic <;> simp [hB, defer, emit, hWakeLev0]
          have hMeta := (metadata_preserved_without_installation run (by omega : c_0 + 1 ≤ old.sentAt) hNoInstC0).2.1
          exact ⟨tag_0, tl_0, hHd0, hComp0, hTagGe0, by omega⟩
    obtain ⟨tag_0, tl_0, hHdC0, hCompC0, hTagGe0, hLevC0⟩ := hC0Info
    -- Since `c_0` is `announce` with `level(c_0, y) = l_0 - 1 ≤ tag_0`, `y` has `HasBranch` on `W.reverse p` at `c_0` (after wake),
    -- and `x` sent `(p, .connect tag_0)` at `s_x0 < c_0` with `tag_0 = l_0 - 1`!
    obtain ⟨_, s_x0, hsx0Lt, u_sx0, hSendX0, hLevSx0, _⟩ :=
      inbox_connect_has_level_witness run (hHdC0 ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hSendX0
    have hLevSx0' : (r.stateAt s_x0 (.inl x)).level = tag_0 := by
      have hEq : W.target (W.reverse p) = x := W.target_reverse p
      exact hEq ▸ hLevSx0
    have hTag0Eq : tag_0 = l_0 - 1 := by
      have hEr := (inbox_occurrences_erase W.toLinks run x old.installation).symm
      rw [old.installedHead, List.map_cons] at hEr
      have hStr := strict_initiate_wave_strict_install run (hEarlier old.installation (by omega)).wave hEr
      change (r.stateAt old.installation (.inl x)).level < l_0 at hStr
      have hM := hMono x (by omega : s_x0 ≤ old.installation) (by omega)
      omega
    rw [hTag0Eq] at hSendX0 hHdC0 hCompC0 hTagGe0 hLevSx0'
    -- Also `y` sent `(W.reverse p, .connect (l_0 - 1))` at some `s_y0 < old.sentAt`!
    -- Wait: let's check via `branch_has_pending_or_completed_join` at `c_0` (or `old.sentAt`):
    -- `c_0` is `CompletedConnect` on `W.reverse p` with `l_0 - 1 ≤ tag_0`, so `status(wake c_0, y) (W.reverse p) = .branch`!
    have hBrOldY : HasBranch (r.stateAt old.sentAt) y (W.reverse p) := by
      have hAdj := (hEarlier old.sentAt (by omega)).ext.boundary.completedInitiate _ _ _ _ _ old.sent
      have h := (completed_link_marks_both_ends run distinct onePort hAdj
        (forestA.anti (branch_graph_mono W run.2 (by omega : old.sentAt ≤ a)))
        (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
      rwa [W.source_reverse] at h
    -- Actually, at `c_0` itself, `CompletedConnect` with `level(c_0, y) ≤ tag_0` requires `status (wake c_0) (W.reverse p) = .branch`!
    -- Even better: `y` crossed from `l_0 - 1` (at `old.sentAt`) to `≥ l_0` (at `trace.localInstall.sentAt`) at some `z_y ∈ [old.sentAt, trace.localInstall.sentAt)`.
    -- Let `z_y` be that threshold crossing:
    obtain ⟨z_y, holdLeZy, hzyLtSyx, hLevZyLt, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy, hLevZy1, hGeZy⟩ :=
      level_threshold_crossing_has_initiate run hOldLtSyx.le (by omega : (r.stateAt old.sentAt (.inl y)).level < l_0)
        hSyxLevGe
    have hPostZy : r.stateAt (z_y + 1) = u_zy := by simp only [Path.stateAt, hEvZy]
    have hMonZy := hMono y holdLeZy (by omega)
    have hLevZyEq : (r.stateAt z_y (.inl y)).level = l_0 - 1 := by omega
    -- Show `q_zy = W.reverse p`!
    -- First show `y` sent `(W.reverse p, .connect (l_0 - 1))` at some `s_y0 < z_y` (then earlier GHS gives `q_zy = W.reverse p` immediately!).
    have hYSentConnect : ∃ s_y0 < z_y, ∃ u_sy0,
        r.events.get? s_y0 = some (.send (W.reverse p) (.connect (l_0 - 1)), u_sy0) := by
      -- At `c_0`, `CompletedConnect` on `W.reverse p` with `¬ (l_0 - 1 < level(c_0, y))` implies `status (wake c_0) (W.reverse p) = .branch`.
      have hBrWakeC0 : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).status (W.reverse p) = .branch := by
        unfold CompletedConnect at hCompC0
        have hWakeLev0 : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).level = l_0 - 1 := by
          have hW := wake_keeps_level_of_sleep_zero (ports := W.incident y) (w := W.weight)
            (s := {r.stateAt c_0 (.inl y) with inbox := tl_0})
            (fun hAsl => coreless_level_invariant.stateAt run c_0 y (sleeping_core_invariant.stateAt run c_0 y hAsl))
          exact hW.trans hLevC0
        rcases hCompC0 with hLt | hNotB
        · omega
        · cases hSt : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).status (W.reverse p) with
          | branch => rfl
          | basic => exact (hNotB hSt).elim
          | rejected =>
            have hPostC0 : r.stateAt (c_0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
            have hRej1 : (r.stateAt (c_0 + 1) (.inl y)).status (W.reverse p) = .rejected := by
              rw [hPostC0, service_head_effect run.2 hEvC0 hHdC0]
              simp only [dispatch, receiveConnect]
              generalize wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0} = w0 at hWakeLev0 hSt ⊢
              rw [ite_eq_right (by omega)]
              simp [hSt, emit]
            have hNotAslC01 : (r.stateAt (c_0 + 1) (.inl y)).phase ≠ .asleep := by
              rw [hPostC0, service_head_effect run.2 hEvC0 hHdC0]
              simp only [dispatch, receiveConnect]
              have hWN : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).phase ≠ .asleep := by
                unfold wake; split; · cases least _ _ <;> simp [emit, select]
                · assumption
              generalize wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0} = w0 at hWakeLev0 hSt hWN ⊢
              rw [ite_eq_right (by omega)]
              simp [hSt, emit, hWN]
            have hStay : ∀ d, c_0 + 1 + d ≤ old.sentAt →
                (r.stateAt (c_0 + 1 + d) (.inl y)).status (W.reverse p) = .rejected ∧
                (r.stateAt (c_0 + 1 + d) (.inl y)).phase ≠ .asleep := by
              intro d
              induction d with
              | zero => intro _; exact ⟨hRej1, hNotAslC01⟩
              | succ d ih =>
                intro hd
                obtain ⟨hPrevR, hPrevA⟩ := ih (by omega)
                cases hEv : r.events.get? (c_0 + 1 + d) with
                | none => simp [Path.stateAt, hEv, hPrevR, hPrevA]
                | some next =>
                  obtain ⟨act, u_k⟩ := next
                  have hPostK : r.stateAt (c_0 + 1 + (d + 1)) = u_k := by
                    change r.stateAt (c_0 + 1 + d + 1) = u_k; simp only [Path.stateAt, hEv]
                  rw [hPostK]
                  have hStep := run.2 (c_0 + 1 + d) act u_k hEv
                  have hP := hStep.2 (.inl y); unfold Participates at hP; split at hP
                  · change u_k (.inl y) = r.stateAt (c_0 + 1 + d) (.inl y) at hP; rw [hP]; exact ⟨hPrevR, hPrevA⟩
                  · cases act with
                    | respond _ x' => exact nomatch x'
                    | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact ⟨hPrevR, hPrevA⟩
                    | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact ⟨hPrevR, hPrevA⟩
                    | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact ⟨hPrevR, hPrevA⟩
                    | invoke _ _ =>
                      rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
                      by_cases hSt' : (r.stateAt (c_0 + 1 + d) (.inl y)).stopped = true
                      · simp [hSt', hPrevR, hPrevA]
                      · simp [hSt', wake, hPrevA, hPrevR]
                    | internal actor x' =>
                      cases x'
                      by_cases hAct : actor = y
                      · subst actor
                        have hIn := hWinC0 (c_0 + 1 + d) (by omega) (by omega)
                        rw [hP.2.2.2.2.1] at hIn; cases hIn
                      · rw [internal_other_node W.toLinks hStep hAct]; exact ⟨hPrevR, hPrevA⟩
            have hSub : c_0 + 1 + (old.sentAt - (c_0 + 1)) = old.sentAt := by omega
            have hRejOld := (hStay (old.sentAt - (c_0 + 1)) (by omega)).1
            rw [hSub, hBrOldY] at hRejOld; cases hRejOld
      by_cases hAsl0 : (r.stateAt c_0 (.inl y)).phase = .asleep
      · have hLev0 : l_0 - 1 = 0 := by
          rw [← hLevC0]; exact coreless_level_invariant.stateAt run c_0 y (sleeping_core_invariant.stateAt run c_0 y hAsl0)
        have hInOutC0 : (W.reverse p, Packet.connect (l_0 - 1)) ∈ (r.stateAt (c_0 + 1) (.inl y)).outbox := by
          have hPostC0 : r.stateAt (c_0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
          rw [hPostC0, service_head_effect run.2 hEvC0 hHdC0]
          simp only [dispatch, receiveConnect]
          have hWakeLev0 : (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).level = 0 := by
            have hW := wake_keeps_level_of_sleep_zero (ports := W.incident y) (w := W.weight)
              (s := {r.stateAt c_0 (.inl y) with inbox := tl_0})
              (fun _ => coreless_level_invariant.stateAt run c_0 y (sleeping_core_invariant.stateAt run c_0 y hAsl0))
            rw [hW, hLevC0, hLev0]
          have hNotLt : ¬ (l_0 - 1 < (wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).level) := by omega
          have hNotB : ¬ ((wake (W.incident y) W.weight {r.stateAt c_0 (.inl y) with inbox := tl_0}).status (W.reverse p) = .basic) := by
            rw [hBrWakeC0]; simp
          rw [ite_eq_right hNotLt, ite_eq_right hNotB]
          simp only [emit, List.mem_append]
          left
          have hBasC0 : (r.stateAt c_0 (.inl y)).status (W.reverse p) = .basic :=
            (sleeping_quiet_at run c_0 y hAsl0).2.2 (W.reverse p)
          unfold wake at hBrWakeC0 ⊢
          simp only [hAsl0, ↓reduceIte] at hBrWakeC0 ⊢
          cases hLeast : least W.weight (W.incident y) with
          | none => rw [hLeast] at hBrWakeC0; simp [hBasC0] at hBrWakeC0
          | some q0 =>
            rw [hLeast] at hBrWakeC0
            have hAsl0' : (r.stateAt c_0 (.inl (W.target p))).phase = .asleep := hAsl0
            simp only [hAsl0', ↓reduceIte, emit, select, Function.update] at hBrWakeC0 ⊢
            by_cases hEqQ : W.reverse p = q0
            · subst q0; simp [hLev0]
            · simp [hEqQ, hBasC0] at hBrWakeC0
        have hNotInZy : (W.reverse p, Packet.connect (l_0 - 1)) ∉ (r.stateAt z_y (.inl y)).outbox := by
          have hStepZy := run.2 z_y _ u_zy hEvZy
          have hLocalZy : localStep W.toLinks y (r.stateAt z_y (.inl y)) (.internal y ()) (u_zy (.inl y)) := by
            have hP := hStepZy.2 (.inl y); unfold Participates at hP; split at hP
            · rename_i hAbs
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
            · exact hP
          rw [hLocalZy.2.2.2.2.1]; simp
        obtain ⟨s_y0, _, hsLtZy, u_sy0, hSendY0⟩ :=
          outgoing_disappearance_has_send run (by omega : c_0 + 1 ≤ z_y) hInOutC0 hNotInZy
        exact ⟨s_y0, hsLtZy, u_sy0, hSendY0⟩
      · have hBrC0 : HasBranch (r.stateAt c_0) (W.source (W.reverse p)) (W.reverse p) := by
          have hB : HasBranch (r.stateAt c_0) y (W.reverse p) := by
            unfold HasBranch; unfold wake at hBrWakeC0; simpa [hAsl0] using hBrWakeC0
          have hEq : y = W.source (W.reverse p) := (W.source_reverse p).symm
          exact hEq ▸ hB
        have hStepC0 := run.2 c_0 _ u_c0 hEvC0
        have hLocalC0 : localStep W.toLinks y (r.stateAt c_0 (.inl y)) (.internal y ()) (u_c0 (.inl y)) := by
          have hP := hStepC0.2 (.inl y); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, y] at hAbs
          · exact hP
        rcases branch_has_pending_or_completed_join run hBrC0 with
            hPenY | hCompY | hCompX
        · rcases hPenY with ⟨k_y, hOutY | hWireY | hInbY⟩
          · rw [W.source_reverse] at hOutY
            change (W.reverse p, Packet.connect k_y) ∈ (r.stateAt c_0 (.inl y)).outbox at hOutY
            rw [hLocalC0.2.2.2.2.1] at hOutY; cases hOutY
          · obtain ⟨s_y0, hsy0Lt, u_sy0, hSendY0⟩ := wire_packet_has_send W.toLinks run c_0 hWireY
            have hLevY0 : (r.stateAt s_y0 (.inl y)).level = k_y := by
              obtain ⟨st_y0, hstLt, _, _, _, _, hWinY0⟩ := sent_connect_has_staging_snapshot run hSendY0
              have hL := (hWinY0 s_y0 hstLt (le_refl s_y0)).2.2.1
              have hEqSrc : W.source (W.reverse p) = y := W.source_reverse p
              exact hEqSrc ▸ hL
            have hKyLe : k_y ≤ l_0 - 1 := by
              have hM := hMono y hsy0Lt.le (by omega); omega
            rcases eq_or_lt_of_le hKyLe with rfl | hKyLt
            · exact ⟨s_y0, by omega, u_sy0, hSendY0⟩
            · obtain ⟨inst_y', hsy0LeI, hiLtC0, hLevI'Lt, u_iy', q_iy', l_iy', f_iy', m_iy', tl_iy', hEvIy', hHdIy', _, _⟩ :=
                level_threshold_crossing_has_initiate run hsy0Lt.le (by omega : (r.stateAt s_y0 (.inl y)).level < k_y + 1)
                  (by omega : k_y + 1 ≤ (r.stateAt c_0 (.inl y)).level)
              have hSy0LtI : s_y0 < inst_y' := by
                rcases eq_or_lt_of_le hsy0LeI with rfl | hlt
                · rw [hSendY0] at hEvIy'; cases hEvIy'
                · exact hlt
              have hMonIy' := hMono y hsy0LeI (by omega)
              have hLevIy'Eq : (r.stateAt inst_y' (.inl y)).level = k_y := by omega
              have hQiy'Eq : q_iy' = W.reverse p :=
                wave_boundary_connect_sender_exits_on_connect_port run distinct onePort hjLe hSy0LtI (by omega : inst_y' < j)
                  hEarlier forestA hNoDouble hCRPar hFreshAll hSendY0
                  (by rw [W.source_reverse]; exact hNoInstOfEq y hsy0LeI (by omega) (by omega))
                  (by rw [W.source_reverse]; exact hEvIy') (by rw [W.source_reverse]; exact hHdIy')
              -- `x` sent `Initiate l_iy' f_iy' m_iy'` on `p` at `s_xy' < inst_y' < c_0`, marking `p` `.branch` at `x` by `s_xy'`!
              obtain ⟨_, d_iy', hdiy'Lt, _, hRecvIy'⟩ := inbox_packet_has_receive run inst_y' (hHdIy' ▸ List.mem_cons_self ..)
              rw [hQiy'Eq, W.reverse_reverse] at hRecvIy'
              obtain ⟨s_xy', hsxy'Lt, u_sxy', hSendXy', _⟩ := receive_has_wire_occurrence run hRecvIy'
              have hAdjSxy' : (CompletedJoinGraph W r s_xy').Adj (W.source p) (W.target p) :=
                (hEarlier s_xy' (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendXy'
              have hBrSxy' : HasBranch (r.stateAt s_xy') x p :=
                (completed_link_marks_both_ends run distinct onePort hAdjSxy'
                  (forestA.anti (branch_graph_mono W run.2 (by omega : s_xy' ≤ a)))
                  (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
              -- Now `s_x0` (`x` sent `Connect(l_0 - 1)` on `p`) was staged at `st_x0 < s_x0` where `status(st_x0, x) p ≠ .branch`,
              -- so `st_x0 < s_xy' < inst_y'`, while `level(inst_y', y) = k_y < l_0 - 1` — contradicting `staged_basic_connect_level_le_or_target_drop`!
              obtain ⟨st_x0, hstx0Lt, _, v_x0, hEvStx0, hAbsStx0, hWinStx0⟩ := sent_connect_has_staging_snapshot run hSendX0
              have hPostStx0 : r.stateAt (st_x0 + 1) = v_x0 := by simp only [Path.stateAt, hEvStx0]
              have hInStx0 : (p, Packet.connect (l_0 - 1)) ∈ (v_x0 (.inl x)).outbox :=
                hPostStx0 ▸ (hWinStx0 (st_x0 + 1) (Nat.lt_succ_self st_x0) hstx0Lt).1
              have hNotBrStx0 : (r.stateAt st_x0 (.inl x)).status p ≠ .branch :=
                connect_generation_requires_unselected run hEvStx0 hAbsStx0 hInStx0
              have hStx0LtSxy' : st_x0 < s_xy' := by
                by_contra hGe; exact hNotBrStx0 (branch_persists run.2 (by omega) hBrSxy')
              cases hStStatus : (r.stateAt st_x0 (.inl x)).status p with
              | branch => exact (hNotBrStx0 hStStatus).elim
              | basic =>
                rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
                  (by omega : st_x0 ≤ inst_y') hEvStx0 hAbsStx0 hInStx0 hStStatus
                  (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
                  (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, _, hDrop⟩
                · change l_0 - 1 ≤ (r.stateAt inst_y' (.inl y)).level at hTagLe; omega
                · have hND := hNoDrop d (by omega) (W.target p); omega
              | rejected =>
                have hBestSt : (r.stateAt st_x0 (.inl x)).bestHop = some p := by
                  rcases actual_connect_generation run hEvStx0 hAbsStx0 hInStx0 with
                    ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
                  · have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                  · cases hCauseSt with
                    | wakingConnect hW | wakingTest hW =>
                      have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                    | changeRoot hF | parentReport hF _ _ _ => exact hF.1
                have hReachSt : (CompletedJoinGraph W r st_x0).Reachable x y :=
                  (wave_boundary_rejected_best_hop_connected run distinct onePort
                    (by omega : st_x0 ≤ a) hEarlier forestA hBestSt hStStatus).1
                have hAdjSt : (CompletedJoinGraph W r st_x0).Adj x y := by
                  by_contra hNotAdj
                  have hSubA : CompletedJoinGraph W r st_x0 ≤ BranchGraph W (r.stateAt a) :=
                    (completed_join_graph_mono W (by omega : st_x0 ≤ a)).trans (completed_join_graph_le_branch W run a)
                  have hEdgeA : (BranchGraph W (r.stateAt a)).Adj x y :=
                    Or.inl ⟨p, rfl, rfl, branch_persists run.2 (by omega : s_xy' ≤ a) hBrSxy'⟩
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
                have hBrSt : HasBranch (r.stateAt st_x0) x p :=
                  (completed_link_marks_both_ends run distinct onePort hAdjSt
                    (forestA.anti (branch_graph_mono W run.2 (by omega : st_x0 ≤ a)))
                    (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
                exact (hNotBrStx0 hBrSt).elim
          · obtain ⟨_, s_y0, hsy0Lt, u_sy0, hSendY0, hLevY0, _⟩ := inbox_connect_has_level_witness run hInbY
            rw [W.reverse_reverse] at hSendY0
            have hLevY0' : (r.stateAt s_y0 (.inl y)).level = k_y := by
              have hEq : W.target (W.reverse (W.reverse p)) = y := by rw [W.reverse_reverse]
              exact hEq ▸ hLevY0
            have hKyLe : k_y ≤ l_0 - 1 := by
              have hM := hMono y hsy0Lt.le (by omega); omega
            rcases eq_or_lt_of_le hKyLe with rfl | hKyLt
            · exact ⟨s_y0, by omega, u_sy0, hSendY0⟩
            · obtain ⟨inst_y', hsy0LeI, hiLtC0, hLevI'Lt, u_iy', q_iy', l_iy', f_iy', m_iy', tl_iy', hEvIy', hHdIy', _, _⟩ :=
                level_threshold_crossing_has_initiate run hsy0Lt.le (by omega : (r.stateAt s_y0 (.inl y)).level < k_y + 1)
                  (by omega : k_y + 1 ≤ (r.stateAt c_0 (.inl y)).level)
              have hSy0LtI : s_y0 < inst_y' := by
                rcases eq_or_lt_of_le hsy0LeI with rfl | hlt
                · rw [hSendY0] at hEvIy'; cases hEvIy'
                · exact hlt
              have hMonIy' := hMono y hsy0LeI (by omega)
              have hLevIy'Eq : (r.stateAt inst_y' (.inl y)).level = k_y := by omega
              have hQiy'Eq : q_iy' = W.reverse p :=
                wave_boundary_connect_sender_exits_on_connect_port run distinct onePort hjLe hSy0LtI (by omega : inst_y' < j)
                  hEarlier forestA hNoDouble hCRPar hFreshAll hSendY0
                  (by rw [W.source_reverse]; exact hNoInstOfEq y hsy0LeI (by omega) (by omega))
                  (by rw [W.source_reverse]; exact hEvIy') (by rw [W.source_reverse]; exact hHdIy')
              obtain ⟨_, d_iy', hdiy'Lt, _, hRecvIy'⟩ := inbox_packet_has_receive run inst_y' (hHdIy' ▸ List.mem_cons_self ..)
              rw [hQiy'Eq, W.reverse_reverse] at hRecvIy'
              obtain ⟨s_xy', hsxy'Lt, u_sxy', hSendXy', _⟩ := receive_has_wire_occurrence run hRecvIy'
              have hAdjSxy' : (CompletedJoinGraph W r s_xy').Adj (W.source p) (W.target p) :=
                (hEarlier s_xy' (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendXy'
              have hBrSxy' : HasBranch (r.stateAt s_xy') x p :=
                (completed_link_marks_both_ends run distinct onePort hAdjSxy'
                  (forestA.anti (branch_graph_mono W run.2 (by omega : s_xy' ≤ a)))
                  (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
              obtain ⟨st_x0, hstx0Lt, _, v_x0, hEvStx0, hAbsStx0, hWinStx0⟩ := sent_connect_has_staging_snapshot run hSendX0
              have hPostStx0 : r.stateAt (st_x0 + 1) = v_x0 := by simp only [Path.stateAt, hEvStx0]
              have hInStx0 : (p, Packet.connect (l_0 - 1)) ∈ (v_x0 (.inl x)).outbox :=
                hPostStx0 ▸ (hWinStx0 (st_x0 + 1) (Nat.lt_succ_self st_x0) hstx0Lt).1
              have hNotBrStx0 : (r.stateAt st_x0 (.inl x)).status p ≠ .branch :=
                connect_generation_requires_unselected run hEvStx0 hAbsStx0 hInStx0
              have hStx0LtSxy' : st_x0 < s_xy' := by
                by_contra hGe; exact hNotBrStx0 (branch_persists run.2 (by omega) hBrSxy')
              cases hStStatus : (r.stateAt st_x0 (.inl x)).status p with
              | branch => exact (hNotBrStx0 hStStatus).elim
              | basic =>
                rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
                  (by omega : st_x0 ≤ inst_y') hEvStx0 hAbsStx0 hInStx0 hStStatus
                  (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
                  (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, _, hDrop⟩
                · change l_0 - 1 ≤ (r.stateAt inst_y' (.inl y)).level at hTagLe; omega
                · have hND := hNoDrop d (by omega) (W.target p); omega
              | rejected =>
                have hBestSt : (r.stateAt st_x0 (.inl x)).bestHop = some p := by
                  rcases actual_connect_generation run hEvStx0 hAbsStx0 hInStx0 with
                    ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
                  · have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                  · cases hCauseSt with
                    | wakingConnect hW | wakingTest hW =>
                      have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                    | changeRoot hF | parentReport hF _ _ _ => exact hF.1
                have hReachSt : (CompletedJoinGraph W r st_x0).Reachable x y :=
                  (wave_boundary_rejected_best_hop_connected run distinct onePort
                    (by omega : st_x0 ≤ a) hEarlier forestA hBestSt hStStatus).1
                have hAdjSt : (CompletedJoinGraph W r st_x0).Adj x y := by
                  by_contra hNotAdj
                  have hSubA : CompletedJoinGraph W r st_x0 ≤ BranchGraph W (r.stateAt a) :=
                    (completed_join_graph_mono W (by omega : st_x0 ≤ a)).trans (completed_join_graph_le_branch W run a)
                  have hEdgeA : (BranchGraph W (r.stateAt a)).Adj x y :=
                    Or.inl ⟨p, rfl, rfl, branch_persists run.2 (by omega : s_xy' ≤ a) hBrSxy'⟩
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
                have hBrSt : HasBranch (r.stateAt st_x0) x p :=
                  (completed_link_marks_both_ends run distinct onePort hAdjSt
                    (forestA.anti (branch_graph_mono W run.2 (by omega : st_x0 ≤ a)))
                    (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
                exact (hNotBrStx0 hBrSt).elim
        · obtain ⟨h, hhLt, k_y, u_h, tl_h, hEvH, hHdH, hDoneH⟩ := hCompY
          rw [W.target_reverse] at hEvH hHdH hDoneH
          rw [W.reverse_reverse] at hHdH hDoneH
          obtain ⟨_, s_y0, hsy0Lt, u_sy0, hSendY0, hLevY0, _⟩ :=
            inbox_connect_has_level_witness run (hHdH ▸ List.mem_cons_self ..)
          have hLevY0' : (r.stateAt s_y0 (.inl y)).level = k_y := hLevY0
          have hKyLe : k_y ≤ l_0 - 1 := by have hM := hMono y (by omega : s_y0 ≤ c_0) (by omega); omega
          rcases eq_or_lt_of_le hKyLe with rfl | hKyLt
          · exact ⟨s_y0, by omega, u_sy0, hSendY0⟩
          · -- Same `inst_y' < c_0` contradiction via the preceding GHS lemma (`wave_boundary_connect_sender_exits_on_connect_port`)!
            obtain ⟨inst_y', hsy0LeI, hiLtC0, hLevI'Lt, u_iy', q_iy', l_iy', f_iy', m_iy', tl_iy', hEvIy', hHdIy', _, _⟩ :=
              level_threshold_crossing_has_initiate run (by omega : s_y0 ≤ c_0) (by omega : (r.stateAt s_y0 (.inl y)).level < k_y + 1)
                (by omega : k_y + 1 ≤ (r.stateAt c_0 (.inl y)).level)
            have hSy0LtI : s_y0 < inst_y' := by
              rcases eq_or_lt_of_le hsy0LeI with rfl | hlt
              · rw [hSendY0] at hEvIy'; cases hEvIy'
              · exact hlt
            have hMonIy' := hMono y hsy0LeI (by omega)
            have hLevIy'Eq : (r.stateAt inst_y' (.inl y)).level = k_y := by omega
            have hQiy'Eq : q_iy' = W.reverse p :=
              wave_boundary_connect_sender_exits_on_connect_port run distinct onePort hjLe hSy0LtI (by omega : inst_y' < j)
                hEarlier forestA hNoDouble hCRPar hFreshAll hSendY0
                (by rw [W.source_reverse]; exact hNoInstOfEq y hsy0LeI (by omega) (by omega))
                (by rw [W.source_reverse]; exact hEvIy') (by rw [W.source_reverse]; exact hHdIy')
            obtain ⟨_, d_iy', hdiy'Lt, _, hRecvIy'⟩ := inbox_packet_has_receive run inst_y' (hHdIy' ▸ List.mem_cons_self ..)
            rw [hQiy'Eq, W.reverse_reverse] at hRecvIy'
            obtain ⟨s_xy', hsxy'Lt, u_sxy', hSendXy', _⟩ := receive_has_wire_occurrence run hRecvIy'
            have hAdjSxy' : (CompletedJoinGraph W r s_xy').Adj (W.source p) (W.target p) :=
              (hEarlier s_xy' (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendXy'
            have hBrSxy' : HasBranch (r.stateAt s_xy') x p :=
              (completed_link_marks_both_ends run distinct onePort hAdjSxy'
                (forestA.anti (branch_graph_mono W run.2 (by omega : s_xy' ≤ a)))
                (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
            obtain ⟨st_x0, hstx0Lt, _, v_x0, hEvStx0, hAbsStx0, hWinStx0⟩ := sent_connect_has_staging_snapshot run hSendX0
            have hPostStx0 : r.stateAt (st_x0 + 1) = v_x0 := by simp only [Path.stateAt, hEvStx0]
            have hInStx0 : (p, Packet.connect (l_0 - 1)) ∈ (v_x0 (.inl x)).outbox :=
              hPostStx0 ▸ (hWinStx0 (st_x0 + 1) (Nat.lt_succ_self st_x0) hstx0Lt).1
            have hNotBrStx0 : (r.stateAt st_x0 (.inl x)).status p ≠ .branch :=
              connect_generation_requires_unselected run hEvStx0 hAbsStx0 hInStx0
            have hStx0LtSxy' : st_x0 < s_xy' := by
              by_contra hGe; exact hNotBrStx0 (branch_persists run.2 (by omega) hBrSxy')
            cases hStStatus : (r.stateAt st_x0 (.inl x)).status p with
            | branch => exact (hNotBrStx0 hStStatus).elim
            | basic =>
              rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
                (by omega : st_x0 ≤ inst_y') hEvStx0 hAbsStx0 hInStx0 hStStatus
                (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
                (fun z hz => (hEarlier z (by omega)).ext.quietWave) with hTagLe | ⟨_, _, _, d, _, _, hDrop⟩
              · change l_0 - 1 ≤ (r.stateAt inst_y' (.inl y)).level at hTagLe; omega
              · have hND := hNoDrop d (by omega) (W.target p); omega
            | rejected =>
              have hBestSt : (r.stateAt st_x0 (.inl x)).bestHop = some p := by
                rcases actual_connect_generation run hEvStx0 hAbsStx0 hInStx0 with
                  ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
                · have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                · cases hCauseSt with
                  | wakingConnect hW | wakingTest hW =>
                    have hB := (sleeping_quiet_at run st_x0 x hW.1).2.2 p; rw [hStStatus] at hB; cases hB
                  | changeRoot hF | parentReport hF _ _ _ => exact hF.1
              have hReachSt : (CompletedJoinGraph W r st_x0).Reachable x y :=
                (wave_boundary_rejected_best_hop_connected run distinct onePort
                  (by omega : st_x0 ≤ a) hEarlier forestA hBestSt hStStatus).1
              have hAdjSt : (CompletedJoinGraph W r st_x0).Adj x y := by
                by_contra hNotAdj
                have hSubA : CompletedJoinGraph W r st_x0 ≤ BranchGraph W (r.stateAt a) :=
                  (completed_join_graph_mono W (by omega : st_x0 ≤ a)).trans (completed_join_graph_le_branch W run a)
                have hEdgeA : (BranchGraph W (r.stateAt a)).Adj x y :=
                  Or.inl ⟨p, rfl, rfl, branch_persists run.2 (by omega : s_xy' ≤ a) hBrSxy'⟩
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
              have hBrSt : HasBranch (r.stateAt st_x0) x p :=
                (completed_link_marks_both_ends run distinct onePort hAdjSt
                  (forestA.anti (branch_graph_mono W run.2 (by omega : st_x0 ≤ a)))
                  (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).1
              exact (hNotBrStx0 hBrSt).elim
        · obtain ⟨h, hhLt, k_x, u_h, tl_h, hEvH, hHdH, hDoneH⟩ := hCompX
          rw [W.reverse_reverse] at hEvH hHdH hDoneH
          have hEq := completed_connect_index_unique run hEvH hHdH hDoneH hEvC0 hHdC0 hCompC0
          omega
    -- Now `y` sent `(W.reverse p, .connect (l_0 - 1))` at `s_y0 < z_y`, so by the preceding GHS lemma, `q_zy = W.reverse p`!
    obtain ⟨s_y0, hsy0LtZy, u_sy0, hSendY0⟩ := hYSentConnect
    have hLevSy0 : (r.stateAt s_y0 (.inl y)).level = l_0 - 1 := by
      obtain ⟨st_y0, hstLt, _, _, _, _, hWinY0⟩ := sent_connect_has_staging_snapshot run hSendY0
      have hL := (hWinY0 s_y0 hstLt (le_refl s_y0)).2.2.1
      have hEq : W.source (W.reverse p) = y := W.source_reverse p
      exact hEq ▸ hL
    have hQzyEq : q_zy = W.reverse p :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort hjLe hsy0LtZy (by omega : z_y < j)
        hEarlier forestA hNoDouble hCRPar hFreshAll hSendY0
        (by rw [W.source_reverse]; exact hNoInstOfEq y hsy0LtZy.le (by omega) (by omega))
        (by rw [W.source_reverse]; exact hEvZy) (by rw [W.source_reverse]; exact hHdZy)
    -- `x` sent `(p, .initiate l_zy f_zy m_zy)` at `s_xy < z_y < j_0`!
    obtain ⟨_, d_zy, hdzyLt, _, hRecvZy⟩ := inbox_packet_has_receive run z_y (hHdZy ▸ List.mem_cons_self ..)
    rw [hQzyEq, W.reverse_reverse] at hRecvZy
    obtain ⟨s_xy, hsxyLt, u_sxy, hSendXy, _⟩ := receive_has_wire_occurrence run hRecvZy
    -- Classify `hSendXy`: since `s_xy < z_y < j_0`, `level(s_xy, x) ≤ l_0`!
    -- Moreover, `l_zy = l_0` and `f_zy = f_0`!
    have hLzyEq : l_zy = l_0 := by
      have hMonX := hMono x (by omega : s_xy ≤ j_0) (by omega)
      rcases sent_initiate_advertises_current_tag_or_successor run hSendXy with ⟨_, hL⟩ | ⟨hS, _, _⟩
      · change (r.stateAt s_xy (.inl x)).level = l_zy at hL; omega
      · change l_zy = (r.stateAt s_xy (.inl x)).level + 1 at hS
        -- Could `level(s_xy, x) = l_0` and `l_zy = l_0 + 1`?
        -- If `hSendXy` is `announce` with `level(s_xy, x) = l_0`, then `y` sent `(W.reverse p, .connect tag_y)` at `s_cy < s_xy < z_y` with `tag_y ≥ l_0`,
        -- contradicting `level(z_y, y) = l_0 - 1 < l_0`!
        by_cases hEqL : (r.stateAt s_xy (.inl x)).level = l_0
        · exfalso
          obtain ⟨c_x, hcxLt, u_cx, hEvCx, hWinCx, hCauseCx⟩ := sent_initiate_handler_cases run hSendXy
          rcases hCauseCx with ⟨hEq, _⟩ | ⟨tag_y, tl_cx, hHdCx, _, hAbsOrAnnX⟩
          · have hEq' : l_zy = (r.stateAt s_xy (.inl x)).level := hEq; omega
          · rcases hAbsOrAnnX with ⟨_, hEq⟩ | ⟨hTagGeX, _, _, _⟩
            · have hEq' : l_zy = (r.stateAt s_xy (.inl x)).level := hEq; omega
            · have hWakeLevX : (wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx}).level =
                  (r.stateAt c_x (.inl x)).level :=
                wake_keeps_level_of_sleep_zero (fun hAsl =>
                  coreless_level_invariant.stateAt run c_x x (sleeping_core_invariant.stateAt run c_x x hAsl))
              rw [hWakeLevX] at hTagGeX
              have hNoInstCx : NoInstallation r x (c_x + 1) s_xy := by
                intro z hz1 hz2 u_z _ _ _ _ _ hEvZ _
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
                generalize wake (W.incident x) W.weight {r.stateAt c_x (.inl x) with inbox := tl_cx} = wX at hWakeLevX ⊢
                split
                · cases wX.core with
                  | none => exact hWakeLevX
                  | some _ => by_cases hPh : wX.phase = .searching <;> simp [hPh, emit, select, hWakeLevX]
                · by_cases hB : wX.status p = .basic <;> simp [hB, defer, emit, hWakeLevX]
              have hMeta := (metadata_preserved_without_installation run (by omega : c_x + 1 ≤ s_xy) hNoInstCx).2.1
              obtain ⟨_, s_cy, hscyLt, _, _, hLevScy, _⟩ :=
                inbox_connect_has_level_witness run (hHdCx ▸ List.mem_cons_self ..)
              have hLevScy' : (r.stateAt s_cy (.inl y)).level = tag_y := hLevScy
              have hMonY := hMono y (by omega : s_cy ≤ z_y) (by omega)
              omega
        · omega
    have hFzyEq : f_zy = f_0 := by
      rw [hLzyEq] at hSendXy
      rcases sent_initiate_advertises_current_tag_or_successor run hSendXy with ⟨hC, hL⟩ | ⟨_, hWgt, _⟩
      · have hL' : (r.stateAt s_xy (.inl x)).level = l_0 := hL
        have hNoInstX := hNoInstOfEq x (by omega : s_xy ≤ j_0) (by omega) hL'
        have hMeta := (metadata_preserved_without_installation run (by omega : s_xy ≤ j_0) hNoInstX).1
        rw [hCoreJ0, hC] at hMeta; exact Option.some.inj hMeta.symm
      · rw [hWgt, ← W.weight_reverse, ← hWgtOld]
    have hLevZy1' : (r.stateAt (z_y + 1) (.inl y)).level = l_0 := by rw [hPostZy, hLevZy1, hLzyEq]
    have hCoreZy1' : (r.stateAt (z_y + 1) (.inl y)).core = some f_0 := by
      rw [hPostZy, service_head_effect run.2 hEvZy hHdZy, dispatch_initiate_stores_core, hFzyEq]
    exact hContradictFromYInCore (z_y + 1) hzyLtSyx hLevZy1' hCoreZy1'

/-- **Master Unconditional Trigger Theorem**: under `distinct`, `onePort`,
`∀ b < a, WaveBoundaryCertificate W r b`, and acyclic `BranchGraph W (r.stateAt a)`,
all three trigger invariants (`NoDoubleTriggerAt`, `ChangeRootFromParentAt`, and
`FreshWinningPeerReportAt`) hold unconditionally for every `j < a`. -/
theorem wave_boundary_trigger_master
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ∀ j < a, NoDoubleTriggerAt r j ∧ ChangeRootFromParentAt W r j ∧ FreshWinningPeerReportAt W r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjLt
    have hNoDouble : ∀ k < j, NoDoubleTriggerAt r k := fun k hk => (ih k hk (by omega)).1
    have hCRPar : ∀ k < j, ChangeRootFromParentAt W r k := fun k hk => (ih k hk (by omega)).2.1
    have hFresh : ∀ k < j, FreshWinningPeerReportAt W r k := fun k hk => (ih k hk (by omega)).2.2
    have hCRJ : ChangeRootFromParentAt W r j :=
      wave_boundary_changeRoot_from_parent_step run distinct onePort hjLt.le hEarlier forestA hNoDouble hCRPar hFresh
    have hFreshJ : FreshWinningPeerReportAt W r j :=
      wave_boundary_fresh_winning_peer_report_step run distinct onePort hjLt.le hEarlier forestA hNoDouble hCRPar hFresh
    have hNoDoubleJ : NoDoubleTriggerAt r j :=
      wave_boundary_no_double_trigger_of_changeRoot_from_parent run distinct onePort hjLt hEarlier forestA
        hNoDouble
        (fun k hk => match lt_or_eq_of_le hk with | Or.inl hlt => hCRPar k hlt | Or.inr hEq => hEq ▸ hCRJ)
        (fun k hk => match lt_or_eq_of_le hk with | Or.inl hlt => hFresh k hlt | Or.inr hEq => hEq ▸ hFreshJ)
    exact ⟨hNoDoubleJ, hCRJ, hFreshJ⟩

/-- At the boundary step `a` itself, both `ChangeRootFromParentAt W r a` and
`FreshWinningPeerReportAt W r a` hold unconditionally under
`WaveBoundaryCertificate < a` and acyclic `BranchGraph` at `a`. -/
theorem wave_boundary_trigger_at_boundary
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ChangeRootFromParentAt W r a ∧ FreshWinningPeerReportAt W r a := by
  have hM := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  exact ⟨wave_boundary_changeRoot_from_parent_step run distinct onePort (le_refl a) hEarlier forestA
      (fun k hk => (hM k hk).1) (fun k hk => (hM k hk).2.1) (fun k hk => (hM k hk).2.2),
    wave_boundary_fresh_winning_peer_report_step run distinct onePort (le_refl a) hEarlier forestA
      (fun k hk => (hM k hk).1) (fun k hk => (hM k hk).2.1) (fun k hk => (hM k hk).2.2)⟩


end DistributedAlgorithms.GHS.Protocol

