import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveForwardV1
import DistributedAlgorithms.IOA.AsyncGHSDoubleChangeRootTriggerReduction
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Helper: under `∀ b < a, WaveBoundaryCertificate W r b`, if port `p` is
already `.branch` at `(b_i, W.source p)` (`b_i < a`) and `W.source p` sends
`(p, .connect tag)` at `s_c`, then `tag ≤ (r.stateAt b_i (.inl (W.source p))).level`. -/
private theorem connect_tag_le_of_branch_at
    (run : r.IsExecution (network W.toLinks)) {a b_i s_c p tag u_c}
    (hbLt : b_i < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hBr : (r.stateAt b_i (.inl (W.source p))).status p = .branch)
    (hSend : r.events.get? s_c = some (.send p (.connect tag), u_c)) :
    tag ≤ (r.stateAt b_i (.inl (W.source p))).level := by
  obtain ⟨stage, hStLt, act, v, hEvSt, hAbs, hWin⟩ := sent_connect_has_staging_snapshot run hSend
  have hPostSt : r.stateAt (stage + 1) = v := by simp only [Path.stateAt, hEvSt]
  have hInSt : (p, Packet.connect tag) ∈ (v (.inl (W.source p))).outbox :=
    hPostSt ▸ (hWin (stage + 1) (Nat.lt_succ_self stage) hStLt).1
  have hNotBr : (r.stateAt stage (.inl (W.source p))).status p ≠ .branch :=
    connect_generation_requires_unselected run hEvSt hAbs hInSt
  have hStLtB : stage < b_i := by
    by_contra hGe
    exact hNotBr (branch_persists run.2 (by omega) hBr)
  by_cases hLe : s_c ≤ b_i
  · have hNoDrop : ∀ z < a, (r.stateAt z (.inl (W.source p))).level ≤
        (r.stateAt (z + 1) (.inl (W.source p))).level :=
      fun z hz => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave (W.source p)
    have hInd : ∀ d, s_c + d ≤ b_i →
        (r.stateAt s_c (.inl (W.source p))).level ≤ (r.stateAt (s_c + d) (.inl (W.source p))).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (s_c + d) (by omega))
    have hMon := hInd (b_i - s_c) (by omega)
    have hSub : s_c + (b_i - s_c) = b_i := by omega
    rw [hSub] at hMon
    have hTagEq : (r.stateAt s_c (.inl (W.source p))).level = tag :=
      (hWin s_c hStLt (le_refl s_c)).2.2.1
    omega
  · have hEq : (r.stateAt b_i (.inl (W.source p))).level = tag :=
      (hWin b_i hStLtB (by omega)).2.2.1
    omega

/-- Helper: any step changing `i.parent` to `some p` is an `.internal i ()`
servicing `(p, .initiate l f mode) :: tail`. -/
private theorem parent_change_is_initiate
    (run : r.IsExecution (network W.toLinks)) {n i p}
    (hOld : (r.stateAt n (.inl i)).parent ≠ some p)
    (hNew : (r.stateAt (n + 1) (.inl i)).parent = some p) :
    ∃ u l f mode tail, r.events.get? n = some (.internal i (), u) ∧
      (r.stateAt n (.inl i)).inbox = (p, .initiate l f mode) :: tail := by
  by_contra hNo
  have hNoInst : ∀ k, n ≤ k → k < n + 1 → ∀ t q l f mode tail,
      r.events.get? k = some (.internal i (), t) →
      (r.stateAt k (.inl i)).inbox ≠ (q, .initiate l f mode) :: tail := by
    intro k hk1 hk2 t q l f mode tail hEv hHead
    have hkn : k = n := by omega
    subst k
    by_cases hqp : q = p
    · subst hqp; exact hNo ⟨t, l, f, mode, tail, hEv, hHead⟩
    · have hPost : r.stateAt (n + 1) = t := by simp only [Path.stateAt, hEv]
      have hParQ : (r.stateAt (n + 1) (.inl i)).parent = some q := by
        rw [hPost, service_head_effect run.2 hEv hHead]
        simp only [dispatch, receiveInitiate]
        cases mode with
        | searching =>
          simp only [↓reduceIte]
          unfold probe
          cases least _ _ with
          | none =>
            unfold relayReport
            split
            · split <;> rfl
            · rfl
          | some _ => rfl
        | settled => simp only [reduceCtorEq, ↓reduceIte]
      exact hqp (Option.some.inj (hParQ.symm.trans hNew))
  have hEq := (metadata_preserved_without_installation run (Nat.le_succ n) hNoInst).2.2
  exact hOld (hEq.symm.trans hNew)

/-- Helper: under `∀ b < a, WaveBoundaryCertificate W r b`, if `c < s2 < j_serv < a`,
`W.source p1 = i`, `(r.stateAt (c + 1) (.inl i)).level = l_m`,
`(r.stateAt (c + 1) (.inl i)).parent ≠ some p1`,
`(r.stateAt s2 (.inl (W.target p1))).level = l_m`, some `b_i ≤ c` has
`(r.stateAt b_i (.inl i)).status p1 = .branch` and `(r.stateAt b_i (.inl i)).level < l_m`,
and `orig : ConsumedRoutingInput W.toLinks r j_serv` consumes `W.target p1`'s report
sent at `orig.sentAt = s2` on `orig.wire = W.reverse p1` while
`(r.stateAt j_serv (.inl i)).parent = some p1`, then `False`. -/
private theorem nonparent_epoch_consumes_report_before_parent_install
    (run : r.IsExecution (network W.toLinks)) {a c s2 j_serv b_i i p1 l_m v}
    (hcs2 : c < s2) (hs2j : s2 < j_serv) (hjLe : j_serv ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc : W.source p1 = i)
    (hLevC1 : (r.stateAt (c + 1) (.inl i)).level = l_m)
    (hParC1 : (r.stateAt (c + 1) (.inl i)).parent ≠ some p1)
    (hLevS2 : (r.stateAt s2 (.inl (W.target p1))).level = l_m)
    (hbiLe : b_i ≤ c)
    (hBrBi : (r.stateAt b_i (.inl i)).status p1 = .branch)
    (hLevBi : (r.stateAt b_i (.inl i)).level < l_m)
    (hParJ : (r.stateAt j_serv (.inl i)).parent = some p1)
    (orig : ConsumedRoutingInput W.toLinks r j_serv)
    (hWire : orig.wire = W.reverse p1)
    (hPkt : orig.packet = .report v)
    (hSentAt : orig.sentAt = s2) : False := by
  classical
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 ≤ j_serv →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
    intro m1 m2 x h12 h2j
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  -- Earliest `d0` with `c + 1 + d0 ≤ j_serv` and `parent(c + 1 + d0, i) = some p1`.
  have hExD : ∃ d, c + 1 + d ≤ j_serv ∧ (r.stateAt (c + 1 + d) (.inl i)).parent = some p1 :=
    ⟨j_serv - (c + 1), by omega, by rwa [show c + 1 + (j_serv - (c + 1)) = j_serv by omega]⟩
  let d0 := Nat.find hExD
  have hd0Spec : c + 1 + d0 ≤ j_serv ∧ (r.stateAt (c + 1 + d0) (.inl i)).parent = some p1 :=
    Nat.find_spec hExD
  have hd0Pos : 0 < d0 := by
    by_contra hZero
    have hEq0 : d0 = 0 := by omega
    have hP0 := hd0Spec.2
    rw [hEq0, Nat.add_zero] at hP0
    exact hParC1 hP0
  let inst1 := c + 1 + (d0 - 1)
  have hInst1Succ : inst1 + 1 = c + 1 + d0 := by omega
  have hInst1LtJ : inst1 < j_serv := by omega
  have hParBeforeInst1 : ∀ z, c + 1 ≤ z → z ≤ inst1 → (r.stateAt z (.inl i)).parent ≠ some p1 := by
    intro z hz1 hz2 hPz
    have hLtD0 : z - (c + 1) < d0 := by omega
    exact Nat.find_min hExD hLtD0 ⟨by omega, by rwa [show c + 1 + (z - (c + 1)) = z by omega]⟩
  obtain ⟨u1, l1, f1, mode1, tl1, hEv1, hHead1⟩ :=
    parent_change_is_initiate run (hParBeforeInst1 inst1 (by omega) (le_refl inst1))
      (hInst1Succ ▸ hd0Spec.2)
  have hStrict1 : (r.stateAt inst1 (.inl i)).level < l1 :=
    strict_initiate_wave_strict_install run (hEarlier inst1 (by omega)).wave hHead1
  have hLmLtL1 : l_m < l1 := by
    have hMonI := hMono i (by omega : c + 1 ≤ inst1) hInst1LtJ.le
    omega
  -- Trace `(p1, .initiate l1 f1 mode1)` at `inst1` to its delivery `d_y1` and send `s_y1`.
  obtain ⟨d_y1, hd_y1Lt, labels1, v_y1, hOcc1, hRecvY1⟩ :=
    inbox_head_occurrence_has_delivery W.toLinks run hHead1
  obtain ⟨s_y1, hs_y1Lt, u_y1, hSendY1, hMatchY1⟩ := receive_has_wire_occurrence run hRecvY1
  have hHeadLbl1 : inboxDeliveryLabels W.toLinks r i inst1 = d_y1 :: labels1.map Prod.fst := by
    simp [inboxDeliveryLabels, hOcc1]
  -- Show `s2 < s_y1`.
  have hs2LtSy1 : s2 < s_y1 := by
    by_contra hNotLt
    have hSy1LeS2 : s_y1 ≤ s2 := by omega
    obtain ⟨c_y1, hc_y1Lt, u_cy1, hEvCy1, hWinCy1, hCases⟩ := sent_initiate_handler_cases run hSendY1
    rw [W.source_reverse] at hWinCy1 hCases
    rcases hCases with ⟨hEqL1, _⟩ | ⟨tag_i, tl_cy1, hHeadCy1, _, hAnnOrAbs⟩
    · have hMonY := hMono (W.target p1) hSy1LeS2 hs2j.le
      omega
    · rcases hAnnOrAbs with ⟨_, hEqL1⟩ | ⟨hTagGe, hEqL1, _, _⟩
      · have hMonY := hMono (W.target p1) hSy1LeS2 hs2j.le
        omega
      · rw [W.source_reverse] at hEvCy1
        obtain ⟨_, s_ci, hs_ciLt, u_ci, hSendCi, _, _⟩ :=
          inbox_connect_has_level_witness run (hHeadCy1 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendCi
        have hTagLe : tag_i ≤ (r.stateAt b_i (.inl i)).level := by
          have hRes := connect_tag_le_of_branch_at run (by omega : b_i < a)
            hEarlier (hSrc.symm ▸ hBrBi) hSendCi
          rwa [hSrc] at hRes
        have hWakeLev : (wake (W.incident (W.target p1)) W.weight
            {r.stateAt c_y1 (.inl (W.target p1)) with inbox := tl_cy1}).level =
            (r.stateAt c_y1 (.inl (W.target p1))).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c_y1 (W.target p1)
              (sleeping_core_invariant.stateAt run c_y1 (W.target p1) hAsl))
        have hNoInstCy1 : ∀ k, c_y1 + 1 ≤ k → k < s_y1 → ∀ t q l f mode tail,
            r.events.get? k = some (.internal (W.target p1) (), t) →
            (r.stateAt k (.inl (W.target p1))).inbox ≠ (q, .initiate l f mode) :: tail := by
          intro k hk1 hk2 t q l f mode tail hEvK _
          have hStepK := run.2 k _ t hEvK
          have hLocalK : localStep W.toLinks (W.target p1) (r.stateAt k (.inl (W.target p1)))
              (.internal (W.target p1) ()) (t (.inl (W.target p1))) := by
            have hP := hStepK.2 (.inl (W.target p1))
            unfold Participates at hP; split at hP
            · rename_i hAbs
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
            · exact hP
          have hInOut := hWinCy1 k (by omega) hk2.le
          rw [hLocalK.2.2.2.2.1] at hInOut
          cases hInOut
        have hLevCy1Post : (r.stateAt (c_y1 + 1) (.inl (W.target p1))).level =
            (r.stateAt c_y1 (.inl (W.target p1))).level := by
          have hPostCy1 : r.stateAt (c_y1 + 1) = u_cy1 := by simp only [Path.stateAt, hEvCy1]
          rw [hPostCy1, service_head_effect run.2 hEvCy1 hHeadCy1]
          simp only [dispatch, receiveConnect]
          split
          · split
            · exact hWakeLev
            · split <;> exact hWakeLev
          · split <;> exact hWakeLev
        have hLevSy1Eq : (r.stateAt s_y1 (.inl (W.target p1))).level =
            (r.stateAt c_y1 (.inl (W.target p1))).level := by
          have hMeta := (metadata_preserved_without_installation run (by omega : c_y1 + 1 ≤ s_y1) hNoInstCy1).2.1
          rw [hMeta, hLevCy1Post]
        omega
  -- By FIFO on `W.reverse p1`, `s2 < s_y1` implies `orig.receivedAt < d_y1`.
  have hSentS2 : r.events.get? s2 = some (.send (W.reverse p1) (.report v), orig.sendState) := by
    have h := orig.sent; rwa [hWire, hPkt, hSentAt] at h
  obtain ⟨d2', hd2'Gt, hd2'Lt, u_d2', hRecvD2', hMatchD2'⟩ :=
    wire_occurrence_earlier_sends_matched run hs_y1Lt hMatchY1 hs2LtSy1 hSentS2
  have hOrdOrig : WireOccurrenceMatch r (W.reverse p1) s2 orig.receivedAt := by
    have h := orig.ordinal; rwa [hWire, hSentAt] at h
  have hRecvOrig : r.events.get? orig.receivedAt = some (.receive (W.reverse p1) (.report v), orig.receiveState) := by
    have h := orig.received; rwa [hWire, hPkt] at h
  have hd2Eq : d2' = orig.receivedAt := by
    rcases lt_trichotomy d2' orig.receivedAt with hLt | hEq | hGt
    · exact (wire_occurrence_send_ne_of_receive_lt hLt hRecvD2' hMatchD2' hOrdOrig rfl).elim
    · exact hEq
    · exact (wire_occurrence_send_ne_of_receive_lt hGt hRecvOrig hOrdOrig hMatchD2' rfl).elim
  subst hd2Eq
  have hTgtRev : W.target (W.reverse p1) = i := (W.target_reverse p1).trans hSrc
  -- `earlier_delivery_serviced_before_later_head` gives a service `pop2` of `orig.receivedAt` before `inst1`!
  obtain ⟨pop2, hPop2Gt, hPop2Lt, u_pop2, rest_pop2, hEvPop2, hLblPop2⟩ :=
    earlier_delivery_serviced_before_later_head W.toLinks hRecvOrig hRecvY1 hTgtRev hTgtRev
      hd2'Lt hd_y1Lt hHeadLbl1
  have hParPop2 : (r.stateAt pop2 (.inl i)).parent ≠ some p1 :=
    hParBeforeInst1 pop2 (by omega) (by omega)
  -- At `pop2`, `orig.receivedAt` is at the head of `inboxOccurrences` and `inbox` is `(p1, .report v) :: tl_pop2`.
  cases hOccPop2 : inboxOccurrences W.toLinks r i pop2 with
  | nil => simp [inboxDeliveryLabels, hOccPop2] at hLblPop2
  | cons entry occ_tl =>
    obtain ⟨lbl_p, q_p, pkt_p⟩ := entry
    have hLblEq : lbl_p = orig.receivedAt := by
      rw [inboxDeliveryLabels, hOccPop2, List.map_cons] at hLblPop2
      exact (List.cons.inj hLblPop2).1
    subst hLblEq
    have hMemPop2 : (orig.receivedAt, q_p, pkt_p) ∈ inboxOccurrences W.toLinks r i pop2 := by
      simp [hOccPop2]
    obtain ⟨_, u_chk, hEvChk, _⟩ := inbox_occurrence_label_is_delivery W.toLinks hMemPop2
    rw [hRecvOrig] at hEvChk
    injection hEvChk with hPair
    injection hPair with hAct _
    injection hAct with hPortEq hPktEq
    have hqp : q_p = p1 := by
      have := congrArg W.reverse hPortEq
      rw [W.reverse_reverse, W.reverse_reverse] at this
      exact this.symm
    subst q_p
    subst hPktEq
    have hInbPop2 : (r.stateAt pop2 (.inl i)).inbox = (p1, .report v) :: occ_tl.map Prod.snd := by
      have hEr := inbox_occurrences_erase W.toLinks run i pop2
      rw [hOccPop2, List.map_cons] at hEr
      exact hEr.symm
    have hPoppedPop2 : (u_pop2 (.inl i)).inbox = occ_tl.map Prod.snd := by
      rw [service_head_effect run.2 hEvPop2 hInbPop2]
      simp only [dispatch, receiveReport]
      rw [ite_eq_left hParPop2]
      unfold relayReport updateBest
      split
      · split
        · split <;> rfl
        · rfl
      · split
        · split <;> rfl
        · rfl
    have hGone := consumed_head_label_cannot_recur hEvPop2 hOccPop2 hPoppedPop2 (by omega : pop2 < j_serv)
    have hInJ : orig.receivedAt ∈ inboxDeliveryLabels W.toLinks r i j_serv := by
      have hOrigHead := orig.head
      rw [hWire, hTgtRev] at hOrigHead
      simp [inboxDeliveryLabels, hOrigHead]
    exact hGone hInJ

/-- Under distinct edge weights (`distinct`), unique oriented ports (`onePort`),
`∀ b < a, WaveBoundaryCertificate W r b`, and acyclic
`BranchGraph W (r.stateAt a)`, no process `i` can service two
`WinningParentReportAt` triggers at `j1 < j2 < a` separated by
`NoInstallation r i (j1 + 1) j2`. -/
theorem wave_boundary_no_double_winning_parent_report_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i j1 j2}
    (h12 : j1 < j2) (hj2Le : j2 ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (noInst : NoInstallation r i (j1 + 1) j2)
    (hWin1 : WinningParentReportAt r i j1)
    (hWin2 : WinningParentReportAt r i j2) : False := by
  classical
  rcases hWin1 with ⟨p1, v1, u1, tail1, ev1, head1, par1, ns1, imp1⟩
  rcases hWin2 with ⟨p2, v2, u2, tail2, ev2, head2, par2, ns2, imp2⟩
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 ≤ j2 →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
    intro m1 m2 x h12' h2j
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  -- Both triggers arrive on the same parent port `p1`.
  have hCounts : ∀ k < j2, ProbeMessageInvariant W.toLinks (r.stateAt k) :=
    fun k hk => (hEarlier k (hk.trans_le hj2Le)).ext.boundary.counts
  have hOrigins : ∀ actor k, k < j2 → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k) :=
    fun actor k hk deb => (hEarlier k (hk.trans_le hj2Le)).ext.boundary.origins actor deb
  have hp21 : p2 = p1 :=
    (double_winning_parent_report_triggers_require_peer_installation run h12 noInst
      ev1 head1 par1 ns1 imp1 ev2 head2 par2 ns2 imp2 hCounts hOrigins).1
  subst p2
  have hSrc : W.source p1 = i :=
    (inbox_packet_has_receive run j1 (head1 ▸ List.mem_cons_self ..)).1
  -- Extract both `ConsumedRoutingInput` origins and order them as `s1 < s2`.
  obtain ⟨orig1, hwire1, hpkt1, _⟩ :=
    routing_input_origin run ev1 head1 (Or.inr ⟨v1, rfl, par1, ns1, imp1⟩)
  obtain ⟨orig2, hwire2, hpkt2, _⟩ :=
    routing_input_origin run ev2 head2 (Or.inr ⟨v2, rfl, par2, ns2, imp2⟩)
  have hNeSend : orig1.sentAt ≠ orig2.sentAt := by
    intro hEq; have := orig1.same_send_same_service orig2 hEq; omega
  have hLt1 : orig1.sentAt < j1 := by
    obtain ⟨a', ha'Lt, _, _, hord'⟩ := receive_has_wire_occurrence run orig1.received
    have hEq := wire_occurrence_send_unique orig1.sent (by assumption) orig1.ordinal hord'
    exact (hEq ▸ ha'Lt).trans
      (inbox_occurrence_label_is_delivery W.toLinks (orig1.head ▸ List.mem_cons_self ..)).1
  have hLt2 : orig2.sentAt < j2 := by
    obtain ⟨a', ha'Lt, _, _, hord'⟩ := receive_has_wire_occurrence run orig2.received
    have hEq := wire_occurrence_send_unique orig2.sent (by assumption) orig2.ordinal hord'
    exact (hEq ▸ ha'Lt).trans
      (inbox_occurrence_label_is_delivery W.toLinks (orig2.head ▸ List.mem_cons_self ..)).1
  -- Unify the two orderings into `(s1, v_lo, u_lo, s2, v_hi, j_hi, orig_hi)` with `s1 < s2 < j_hi < a`.
  have hOrdered : ∃ s1 v_lo u_lo s2 v_hi j_hi,
      s1 < s2 ∧ s2 < j_hi ∧ j_hi ≤ j2 ∧
      r.events.get? s1 = some (.send (W.reverse p1) (.report v_lo), u_lo) ∧
      (r.stateAt j_hi (.inl i)).parent = some p1 ∧
      ∃ orig_hi : ConsumedRoutingInput W.toLinks r j_hi,
        orig_hi.wire = W.reverse p1 ∧ orig_hi.packet = .report v_hi ∧ orig_hi.sentAt = s2 := by
    rcases lt_or_gt_of_ne hNeSend with h1lt2 | h2lt1
    · exact ⟨orig1.sentAt, v1, orig1.sendState, orig2.sentAt, v2, j2, h1lt2, hLt2, le_refl j2,
        by simpa only [hwire1, hpkt1] using orig1.sent, par2, orig2, hwire2, hpkt2, rfl⟩
    · exact ⟨orig2.sentAt, v2, orig2.sendState, orig1.sentAt, v1, j1, h2lt1, hLt1, h12.le,
        by simpa only [hwire2, hpkt2] using orig2.sent, par1, orig1, hwire1, hpkt1, rfl⟩
  obtain ⟨s1, v_lo, u_lo, s2, v_hi, j_hi, hs12, hs2j, hjhiLe, hSent1, hParHi, orig_hi, hWireHi, hPktHi, hSentAtHi⟩ := hOrdered
  have hSent2 : r.events.get? s2 = some (.send (W.reverse p1) (.report v_hi), orig_hi.sendState) := by
    have h := orig_hi.sent; rwa [hWireHi, hPktHi, hSentAtHi] at h
  -- `y := W.target p1` must have an installation in `(s1, s2)` by `no_second_report_without_installation`.
  have hNotNoInstY : ¬ NoInstallation r (W.target p1) (s1 + 1) s2 := by
    intro hNoY
    have hSrcRev : W.source (W.reverse p1) = W.target p1 := W.source_reverse p1
    exact no_second_report_without_installation run hSent1 hSent2 rfl hs12
      (hSrcRev ▸ hNoY)
      (fun k hk => hCounts k (hk.trans (hs2j.trans_le hjhiLe)))
      (fun actor k hk deb => hOrigins actor k (hk.trans (hs2j.trans_le hjhiLe)) deb)
  -- Take the LAST installation `m` at `W.target p1` in `[s1 + 1, s2)`.
  have hExInstY : ∃ m, s1 + 1 ≤ m ∧ m < s2 ∧
      (∃ u_m q_m l_m f_m mode_m tl_m,
        r.events.get? m = some (.internal (W.target p1) (), u_m) ∧
        (r.stateAt m (.inl (W.target p1))).inbox = (q_m, .initiate l_m f_m mode_m) :: tl_m) ∧
      NoInstallation r (W.target p1) (m + 1) s2 := by
    have hSome : ∃ m, s1 + 1 ≤ m ∧ m < s2 ∧
        ∃ u_m q_m l_m f_m mode_m tl_m,
          r.events.get? m = some (.internal (W.target p1) (), u_m) ∧
          (r.stateAt m (.inl (W.target p1))).inbox = (q_m, .initiate l_m f_m mode_m) :: tl_m := by
      by_contra hNone
      apply hNotNoInstY
      intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
      exact hNone ⟨k, hk1, hk2, u_k, q_k, l_k, f_k, mode_k, tl_k, hEvK, hHeadK⟩
    -- Maximize `m` by minimizing `s2 - 1 - m`.
    have hExDist : ∃ d, d < s2 - (s1 + 1) ∧
        ∃ u_m q_m l_m f_m mode_m tl_m,
          r.events.get? (s2 - 1 - d) = some (.internal (W.target p1) (), u_m) ∧
          (r.stateAt (s2 - 1 - d) (.inl (W.target p1))).inbox = (q_m, .initiate l_m f_m mode_m) :: tl_m := by
      obtain ⟨m, hm1, hm2, rest⟩ := hSome
      refine ⟨s2 - 1 - m, by omega, ?_⟩
      rwa [show s2 - 1 - (s2 - 1 - m) = m by omega]
    let dLast := Nat.find hExDist
    have hdSpec := Nat.find_spec hExDist
    refine ⟨s2 - 1 - dLast, by omega, by omega, hdSpec.2, ?_⟩
    intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
    have hLtD : s2 - 1 - k < dLast := by omega
    exact Nat.find_min hExDist hLtD ⟨by omega, u_k, q_k, l_k, f_k, mode_k, tl_k,
      by rwa [show s2 - 1 - (s2 - 1 - k) = k by omega],
      by rwa [show s2 - 1 - (s2 - 1 - k) = k by omega]⟩
  obtain ⟨m, hmGe, hmLt, ⟨u_m, q_m, l_m, f_m, mode_m, tl_m, hEvM, hHeadM⟩, hNoInstMS2⟩ := hExInstY
  -- At `s2`, `y.parent = some (W.reverse p1)`, so `q_m = W.reverse p1` and `level(s2, y) = l_m`.
  have hParS2 : (r.stateAt s2 (.inl (W.target p1))).parent = some (W.reverse p1) := by
    have hSnap := (sent_report_has_ready_minimum run hSent2).2.2.2.2
    rwa [W.source_reverse] at hSnap
  have hPostM : r.stateAt (m + 1) = u_m := by simp only [Path.stateAt, hEvM]
  have hParM1 : (r.stateAt (m + 1) (.inl (W.target p1))).parent = some q_m := by
    rw [hPostM, service_head_effect run.2 hEvM hHeadM]
    simp only [dispatch, receiveInitiate]
    cases mode_m with
    | searching =>
      simp only [↓reduceIte]; unfold probe
      cases least _ _ with
      | none => unfold relayReport; split; · split <;> rfl
                · rfl
      | some _ => rfl
    | settled => simp only [reduceCtorEq, ↓reduceIte]
  have hLevM1 : (r.stateAt (m + 1) (.inl (W.target p1))).level = l_m := by
    rw [hPostM, service_head_effect run.2 hEvM hHeadM]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have hMetaMS2 := metadata_preserved_without_installation run (by omega : m + 1 ≤ s2) hNoInstMS2
  have hqm : q_m = W.reverse p1 := Option.some.inj (hParM1.symm.trans (hMetaMS2.2.2.symm.trans hParS2))
  subst hqm
  have hLevS2 : (r.stateAt s2 (.inl (W.target p1))).level = l_m := hMetaMS2.2.1.trans hLevM1
  have hStrictM : (r.stateAt m (.inl (W.target p1))).level < l_m :=
    strict_initiate_wave_strict_install run (hEarlier m (by omega)).wave hHeadM
  -- At `s1`, `y.parent = some (W.reverse p1)`, while `y.parent = none` at `0`, giving an earlier installation `m0 < s1` on `W.reverse p1`.
  have hParS1 : (r.stateAt s1 (.inl (W.target p1))).parent = some (W.reverse p1) := by
    have hSnap := (sent_report_has_ready_minimum run hSent1).2.2.2.2
    rwa [W.source_reverse] at hSnap
  have hPar0 : (r.stateAt 0 (.inl (W.target p1))).parent ≠ some (W.reverse p1) := by
    have hInit : r.start (.inl (W.target p1)) = initial := run.1 (.inl (W.target p1))
    simp [Path.stateAt, hInit, initial]
  have hExP0 : ∃ d, d ≤ s1 ∧ (r.stateAt d (.inl (W.target p1))).parent = some (W.reverse p1) :=
    ⟨s1, le_refl s1, hParS1⟩
  let dP0 := Nat.find hExP0
  have hdP0Spec := Nat.find_spec hExP0
  have hdP0Pos : 0 < dP0 := by
    by_contra hZ; have hEq0 : dP0 = 0 := by omega
    exact hPar0 (hEq0 ▸ hdP0Spec.2)
  let m0 := dP0 - 1
  have hm0Succ : m0 + 1 = dP0 := by omega
  have hm0Lt : m0 < s1 := by omega
  have hParBeforeM0 : (r.stateAt m0 (.inl (W.target p1))).parent ≠ some (W.reverse p1) :=
    fun hP => Nat.find_min hExP0 (by omega : m0 < dP0) ⟨by omega, hP⟩
  obtain ⟨u_m0, l_0, f_s1, mode_m0, tl_m0, hEvM0, hHeadM0⟩ :=
    parent_change_is_initiate run hParBeforeM0 (hm0Succ ▸ hdP0Spec.2)
  have hPostM0 : r.stateAt (m0 + 1) = u_m0 := by simp only [Path.stateAt, hEvM0]
  have hLevM01 : (r.stateAt (m0 + 1) (.inl (W.target p1))).level = l_0 := by
    rw [hPostM0, service_head_effect run.2 hEvM0 hHeadM0]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have hStrictM0 : (r.stateAt m0 (.inl (W.target p1))).level < l_0 :=
    strict_initiate_wave_strict_install run (hEarlier m0 (by omega)).wave hHeadM0
  -- `ordered_initiate_services_have_ordered_sends` on `m0 < m` gives `s_in0 < s_in` on `p1`.
  have hEvM0' : r.events.get? m0 = some (.internal (W.source (W.reverse p1)) (), u_m0) := by
    rwa [W.source_reverse]
  have hEvM' : r.events.get? m = some (.internal (W.source (W.reverse p1)) (), u_m) := by
    rwa [W.source_reverse]
  have hHeadM0' : (r.stateAt m0 (.inl (W.source (W.reverse p1)))).inbox =
      (W.reverse p1, .initiate l_0 f_s1 mode_m0) :: tl_m0 := by rwa [W.source_reverse]
  have hHeadM' : (r.stateAt m (.inl (W.source (W.reverse p1)))).inbox =
      (W.reverse p1, .initiate l_m f_m mode_m) :: tl_m := by rwa [W.source_reverse]
  obtain ⟨_, _, _, _, _, _, _, _, _, s_in0, hs_in0LtD, s_in, hs_inLtD, hSinOrd, v_in0, v_in, hSendIn0, hSendIn⟩ :=
    ordered_initiate_services_have_ordered_sends run (by omega : m0 < m) hEvM0' hEvM' hHeadM0' hHeadM'
  rw [W.reverse_reverse] at hSendIn0 hSendIn
  -- Classify `s_in` via `sent_initiate_handler_cases_with_branch`.
  obtain ⟨c, hcLt, u_c, hEvC, hWinC, hCauseC⟩ := sent_initiate_handler_cases_with_branch run hSendIn
  rw [hSrc] at hEvC hWinC hCauseC
  rcases hCauseC with ⟨hLevCEq, hBrC, r_c, tl_c, hDiffC, hHeadC⟩ | ⟨tag_y, tl_c, hHeadC, hCompC, hAbsOrAnn⟩
  · -- Case 1: `forward` at `c < s_in < m < s2`!
    have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
    have hLevC1 : (r.stateAt (c + 1) (.inl i)).level = l_m := by
      rw [hPostC, service_head_effect run.2 hEvC hHeadC]
      exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hParC1 : (r.stateAt (c + 1) (.inl i)).parent ≠ some p1 := by
      have hParR : (r.stateAt (c + 1) (.inl i)).parent = some r_c := by
        rw [hPostC, service_head_effect run.2 hEvC hHeadC]
        simp only [dispatch, receiveInitiate]
        cases mode_m with
        | searching =>
          simp only [↓reduceIte]; unfold probe
          cases least _ _ with
          | none => unfold relayReport; split; · split <;> rfl
                    · rfl
          | some _ => rfl
        | settled => simp only [reduceCtorEq, ↓reduceIte]
      rw [hParR]; intro hEq; exact hDiffC (Option.some.inj hEq)
    have hStrictC : (r.stateAt c (.inl i)).level < l_m :=
      strict_initiate_wave_strict_install run (hEarlier c (by omega)).wave hHeadC
    exact nonparent_epoch_consumes_report_before_parent_install run
      (by omega : c < s2) hs2j (by omega : j_hi ≤ a) hEarlier hSrc
      hLevC1 hParC1 hLevS2 (le_refl c) hBrC hStrictC hParHi orig_hi hWireHi hPktHi hSentAtHi
  · -- Case 2: `absorb` or `announce` at `c < s_in < m < s2`!
    -- Classify `s_in0` via `sent_initiate_handler_cases_with_branch`.
    obtain ⟨c0, hc0Lt, u_c0, hEvC0, hWinC0, hCauseC0⟩ := sent_initiate_handler_cases_with_branch run hSendIn0
    rw [hSrc] at hEvC0 hWinC0 hCauseC0
    rcases hCauseC0 with ⟨_, hBrC0, r_c0, tl_c0, hDiffC0, hHeadC0⟩ | ⟨tag_y0, tl_c0, hHeadC0, hCompC0, _⟩
    · -- `s_in0` came from `forward` at `c0 < s_in0 < s_in`.
      -- First show `c0 < c` (since `c0 ≠ c` and `c0` cannot fire while `outbox ≠ []` on `(c, s_in]`).
      have hc0LtC : c0 < c := by
        by_contra hGe
        have hNe : c0 ≠ c := by
          intro hEq; subst hEq; rw [hEvC] at hEvC0; injection hEvC0 with hPair
          rw [hHeadC] at hHeadC0; cases hHeadC0
        have hcLtC0 : c < c0 := by omega
        have hStepC0 := run.2 c0 _ u_c0 hEvC0
        have hLocalC0 : localStep W.toLinks i (r.stateAt c0 (.inl i))
            (.internal i ()) (u_c0 (.inl i)) := by
          have hP := hStepC0.2 (.inl i)
          unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hInOut := hWinC c0 hcLtC0 (by omega)
        rw [hLocalC0.2.2.2.2.1] at hInOut
        cases hInOut
      -- `c0` forwards on `p1`, so `p1` is already completed at `c0`.
      have hCompAtC0 : (CompletedJoinGraph W r c0).Adj (W.source p1) (W.target p1) := by
        have hRes := wave_boundary_forward_uses_completed_link run distinct onePort
          (a := c0 + 1) (fun b hb => hEarlier b (by omega))
          (hEarlier (c0 + 1) (by omega)).ext.boundary.upper
          (forestA.anti (branch_graph_mono W run.2 (by omega : c0 + 1 ≤ a)))
          (Nat.lt_succ_self c0) hSrc hEvC0 hHeadC0 hBrC0
        rwa [← hSrc] at hRes
      obtain ⟨h, hhLtC0, hFreshH, hCompH⟩ := completed_edge_has_first_service onePort hCompAtC0
      -- `h` cannot be `JoinCompletedAt W.toLinks r (W.reverse p1) h` (contradicts `completed_connect_index_unique` vs `c`).
      have hBrRevH1 : (r.stateAt (h + 1) (.inl (W.target p1))).status (W.reverse p1) = .branch := by
        rcases hCompH with ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩
        · have hPostH : r.stateAt (h + 1) = u_h := by simp only [Path.stateAt, evH]
          rw [hPostH, service_head_effect run.2 evH headH]
          set wH := wake (W.incident (W.target p1)) W.weight
            {r.stateAt h (.inl (W.target p1)) with inbox := tl_h}
          simp only [dispatch, receiveConnect]
          change (if tag_h < wH.level then
            match wH.core with
            | none => select wH (W.reverse p1)
            | some f => if wH.phase = .searching then
                emit {select wH (W.reverse p1) with reportsDue := wH.reportsDue + 1} (W.reverse p1) (.initiate wH.level f .searching)
              else emit (select wH (W.reverse p1)) (W.reverse p1) (.initiate wH.level f .settled)
            else if wH.status (W.reverse p1) = .basic then defer wH (W.reverse p1) (.connect tag_h)
            else emit wH (W.reverse p1) (.initiate (wH.level + 1) (W.weight (W.reverse p1)) .searching)).status (W.reverse p1) = .branch
          by_cases hLow : tag_h < wH.level
          · simp only [hLow, ↓reduceIte]
            cases wH.core with
            | none => simp [select]
            | some _ => by_cases hPh : wH.phase = .searching <;> simp [hPh, emit, select]
          · simp only [hLow, ↓reduceIte]
            have hMk : wH.status (W.reverse p1) ≠ .basic := by
              rcases hDoneH with hL | hM
              · exact (hLow hL).elim
              · exact hM
            have hNotRejH := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl h)
              ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ hFreshH
              (forestA.anti (branch_graph_mono W run.2 (by omega : h ≤ a)))
              (fun z hz => (hEarlier z (by omega)).ext.boundary.completedInitiate)).2
            have hWakeNotRej : wH.status (W.reverse p1) ≠ .rejected := by
              dsimp only [wH]; unfold wake
              by_cases hAsl : (r.stateAt h (.inl (W.target p1))).phase = .asleep
              · simp only [hAsl, ↓reduceIte]
                cases least _ _ with
                | none => exact hNotRejH
                | some q =>
                  by_cases hq : q = W.reverse p1
                  · subst hq; simp [emit, select]
                  · simp [emit, select, Function.update_of_ne (Ne.symm hq)]; exact hNotRejH
              · simp only [hAsl, ↓reduceIte]; exact hNotRejH
            have hWakeIsBr : wH.status (W.reverse p1) = .branch := by
              cases hSt : wH.status (W.reverse p1) with
              | basic => exact (hMk hSt).elim
              | branch => rfl
              | rejected => exact (hWakeNotRej hSt).elim
            simp [emit, hWakeIsBr]
        · rw [W.target_reverse] at evH headH hDoneH
          rw [W.reverse_reverse] at headH hDoneH
          rw [hSrc] at evH headH hDoneH
          have hhEqC := completed_connect_index_unique run evH headH hDoneH hEvC hHeadC hCompC
          omega
      have hBrRevM0 : (r.stateAt m0 (.inl (W.target p1))).status (W.reverse p1) = .branch :=
        branch_persists run.2 (by omega : h + 1 ≤ m0) hBrRevH1
      -- `y` sent `(W.reverse p1, .connect tag_y)` at `s_cy < c`, so `tag_y ≤ level(m0, y) < l_0 ≤ level(c, i)`.
      obtain ⟨_, s_cy, hs_cyLt, u_cy, hSendCy, _, _⟩ :=
        inbox_connect_has_level_witness run (hHeadC ▸ List.mem_cons_self ..)
      have hTagYLt : tag_y < (r.stateAt c (.inl i)).level := by
        have hTagLeM0 : tag_y ≤ (r.stateAt m0 (.inl (W.target p1))).level := by
          have hRes := connect_tag_le_of_branch_at run (by omega : m0 < a)
            hEarlier (by rwa [W.source_reverse]) hSendCy
          rwa [W.source_reverse] at hRes
        have hPostC0 : r.stateAt (c0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
        have hLevC01 : (r.stateAt (c0 + 1) (.inl i)).level = l_0 := by
          rw [hPostC0, service_head_effect run.2 hEvC0 hHeadC0]
          exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hMonI := hMono i (by omega : c0 + 1 ≤ c) (by omega : c ≤ j2)
        omega
      -- Therefore `c` MUST be `absorb` (not `announce`), with `l_m = level(c, i) = level(c + 1, i)`!
      have hWakeLevC : (wake (W.incident i) W.weight {r.stateAt c (.inl i) with inbox := tl_c}).level =
          (r.stateAt c (.inl i)).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run c i (sleeping_core_invariant.stateAt run c i hAsl))
      have hLmEqC : l_m = (r.stateAt c (.inl i)).level := by
        have hLevCEqSin : (r.stateAt s_in (.inl i)).level = (r.stateAt c (.inl i)).level := by
          have hNoInstC : ∀ k, c + 1 ≤ k → k < s_in → ∀ t q l f mode tail,
              r.events.get? k = some (.internal i (), t) →
              (r.stateAt k (.inl i)).inbox ≠ (q, .initiate l f mode) :: tail := by
            intro k hk1 hk2 t q l f mode tail hEvK _
            have hStepK := run.2 k _ t hEvK
            have hLocalK : localStep W.toLinks i (r.stateAt k (.inl i))
                (.internal i ()) (t (.inl i)) := by
              have hP := hStepK.2 (.inl i)
              unfold Participates at hP; split at hP
              · rename_i hAbs
                simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
              · exact hP
            have hInOut := hWinC k (by omega) hk2.le
            rw [hLocalK.2.2.2.2.1] at hInOut; cases hInOut
          have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
          have hLevC1 : (r.stateAt (c + 1) (.inl i)).level = (r.stateAt c (.inl i)).level := by
            rw [hPostC, service_head_effect run.2 hEvC hHeadC]
            simp only [dispatch, receiveConnect]
            split
            · split
              · exact hWakeLevC
              · split <;> exact hWakeLevC
            · split <;> exact hWakeLevC
          have hMeta := (metadata_preserved_without_installation run (by omega : c + 1 ≤ s_in) hNoInstC).2.1
          rw [hMeta, hLevC1]
        rcases hAbsOrAnn with ⟨_, hEqSin⟩ | ⟨hGe, _, _, _⟩
        · omega
        · omega
      have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hLevC1 : (r.stateAt (c + 1) (.inl i)).level = l_m := by
        have hEq : (r.stateAt (c + 1) (.inl i)).level = (r.stateAt c (.inl i)).level := by
          rw [hPostC, service_head_effect run.2 hEvC hHeadC]
          simp only [dispatch, receiveConnect]
          split
          · split
            · exact hWakeLevC
            · split <;> exact hWakeLevC
          · split <;> exact hWakeLevC
        omega
      have hStrictC0 : (r.stateAt c0 (.inl i)).level < l_0 :=
        strict_initiate_wave_strict_install run (hEarlier c0 (by omega)).wave hHeadC0
      have hL0LeLm : l_0 ≤ l_m := by
        have hPostC0 : r.stateAt (c0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
        have hLevC01 : (r.stateAt (c0 + 1) (.inl i)).level = l_0 := by
          rw [hPostC0, service_head_effect run.2 hEvC0 hHeadC0]
          exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hMonI := hMono i (by omega : c0 + 1 ≤ c) (by omega : c ≤ j2)
        omega
      by_cases hParC1 : (r.stateAt (c + 1) (.inl i)).parent = some p1
      · -- `i.parent = some p1` at `c + 1`, so `i.parent = some p1` at `c`, while `i.parent = some r_c0 ≠ some p1` at `c0 + 1`!
        have hParC : (r.stateAt c (.inl i)).parent = some p1 := by
          have hWakePar : (wake (W.incident i) W.weight {r.stateAt c (.inl i) with inbox := tl_c}).parent =
              (r.stateAt c (.inl i)).parent := by
            unfold wake; split; · cases least _ _ <;> rfl
            · rfl
          have hParEq : (r.stateAt (c + 1) (.inl i)).parent = (r.stateAt c (.inl i)).parent := by
            rw [hPostC, service_head_effect run.2 hEvC hHeadC]
            simp only [dispatch, receiveConnect]
            split
            · split
              · exact hWakePar
              · split <;> exact hWakePar
            · split <;> exact hWakePar
          exact hParEq.symm.trans hParC1
        have hParC01 : (r.stateAt (c0 + 1) (.inl i)).parent ≠ some p1 := by
          have hPostC0 : r.stateAt (c0 + 1) = u_c0 := by simp only [Path.stateAt, hEvC0]
          have hParR : (r.stateAt (c0 + 1) (.inl i)).parent = some r_c0 := by
            rw [hPostC0, service_head_effect run.2 hEvC0 hHeadC0]
            simp only [dispatch, receiveInitiate]
            cases mode_m0 with
            | searching =>
              simp only [↓reduceIte]; unfold probe
              cases least _ _ with
              | none => unfold relayReport; split; · split <;> rfl
                        · rfl
              | some _ => rfl
            | settled => simp only [reduceCtorEq, ↓reduceIte]
          rw [hParR]; intro hEq; exact hDiffC0 (Option.some.inj hEq)
        -- Take the LAST installation `inst_mid` at `i` in `(c0, c)`.
        have hExMid : ∃ d, d < c - (c0 + 1) ∧
            ∃ u_mid q_mid l_mid f_mid mode_mid tl_mid,
              r.events.get? (c - 1 - d) = some (.internal i (), u_mid) ∧
              (r.stateAt (c - 1 - d) (.inl i)).inbox = (q_mid, .initiate l_mid f_mid mode_mid) :: tl_mid := by
          by_contra hNone
          have hNoInstMid : NoInstallation r i (c0 + 1) c := by
            intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
            exact hNone ⟨c - 1 - k, by omega, u_k, q_k, l_k, f_k, mode_k, tl_k,
              by rwa [show c - 1 - (c - 1 - k) = k by omega],
              by rwa [show c - 1 - (c - 1 - k) = k by omega]⟩
          have hEq := (metadata_preserved_without_installation run (by omega : c0 + 1 ≤ c) hNoInstMid).2.2
          exact hParC01 (hEq.symm.trans hParC)
        let dMid := Nat.find hExMid
        have hdMidSpec := Nat.find_spec hExMid
        let inst_mid := c - 1 - dMid
        obtain ⟨u_mid, q_mid, l_mid, f_mid, mode_mid, tl_mid, hEvMid, hHeadMid⟩ := hdMidSpec.2
        have hNoInstAfterMid : NoInstallation r i (inst_mid + 1) c := by
          intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
          exact Nat.find_min hExMid (by omega : c - 1 - k < dMid)
            ⟨by omega, u_k, q_k, l_k, f_k, mode_k, tl_k,
              by rwa [show c - 1 - (c - 1 - k) = k by omega],
              by rwa [show c - 1 - (c - 1 - k) = k by omega]⟩
        have hPostMid : r.stateAt (inst_mid + 1) = u_mid := by dsimp only [Path.stateAt]; rw [hEvMid]
        have hParMid1 : (r.stateAt (inst_mid + 1) (.inl i)).parent = some q_mid := by
          rw [hPostMid, service_head_effect run.2 hEvMid hHeadMid]
          simp only [dispatch, receiveInitiate]
          cases mode_mid with
          | searching =>
            simp only [↓reduceIte]; unfold probe
            cases least _ _ with
            | none => unfold relayReport; split; · split <;> rfl
                      · rfl
            | some _ => rfl
          | settled => simp only [reduceCtorEq, ↓reduceIte]
        have hLevMid1 : (r.stateAt (inst_mid + 1) (.inl i)).level = l_mid := by
          rw [hPostMid, service_head_effect run.2 hEvMid hHeadMid]
          exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hMetaMid := metadata_preserved_without_installation run (by omega : inst_mid + 1 ≤ c) hNoInstAfterMid
        have hqMid : q_mid = p1 := Option.some.inj (hParMid1.symm.trans (hMetaMid.2.2.symm.trans hParC))
        subst q_mid
        have hlMid : l_mid = l_m := by rw [← hLevMid1, ← hMetaMid.2.1, hLmEqC]
        subst l_mid
        -- Trace `(p1, .initiate l_m ...)` at `inst_mid < c < m` to physical send `s_ymid < inst_mid < m` by `y`!
        obtain ⟨_, d_ymid, hd_ymidLt, _, hRecvYMid⟩ :=
          inbox_packet_has_receive run inst_mid (hHeadMid ▸ List.mem_cons_self ..)
        obtain ⟨s_ymid, hs_ymidLt, u_ymid, hSendYMid, _⟩ := receive_has_wire_occurrence run hRecvYMid
        obtain ⟨c_y, hc_yLt, u_cy', hEvCy', hWinCy', hCasesY⟩ := sent_initiate_handler_cases run hSendYMid
        rw [W.source_reverse] at hWinCy' hCasesY
        rcases hCasesY with ⟨hEqLm, _⟩ | ⟨tag_i, tl_cy', hHeadCy', _, hAnnOrAbsY⟩
        · have hMonY := hMono (W.target p1) (by omega : s_ymid ≤ m) (by omega : m ≤ j2)
          omega
        · rcases hAnnOrAbsY with ⟨_, hEqLm⟩ | ⟨hTagGeY, hEqLm, _, _⟩
          · have hMonY := hMono (W.target p1) (by omega : s_ymid ≤ m) (by omega : m ≤ j2)
            omega
          · rw [W.source_reverse] at hEvCy'
            obtain ⟨_, s_ci, hs_ciLt, u_ci, hSendCi, _, _⟩ :=
              inbox_connect_has_level_witness run (hHeadCy' ▸ List.mem_cons_self ..)
            rw [W.reverse_reverse] at hSendCi
            have hTagLeC0 : tag_i ≤ (r.stateAt c0 (.inl i)).level := by
              have hRes := connect_tag_le_of_branch_at run (by omega : c0 < a)
                hEarlier (hSrc.symm ▸ hBrC0) hSendCi
              rwa [hSrc] at hRes
            have hWakeLevCy' : (wake (W.incident (W.target p1)) W.weight
                {r.stateAt c_y (.inl (W.target p1)) with inbox := tl_cy'}).level =
                (r.stateAt c_y (.inl (W.target p1))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_y (W.target p1)
                  (sleeping_core_invariant.stateAt run c_y (W.target p1) hAsl))
            have hNoInstCy' : ∀ k, c_y + 1 ≤ k → k < s_ymid → ∀ t q l f mode tail,
                r.events.get? k = some (.internal (W.target p1) (), t) →
                (r.stateAt k (.inl (W.target p1))).inbox ≠ (q, .initiate l f mode) :: tail := by
              intro k hk1 hk2 t q l f mode tail hEvK _
              have hStepK := run.2 k _ t hEvK
              have hLocalK : localStep W.toLinks (W.target p1) (r.stateAt k (.inl (W.target p1)))
                  (.internal (W.target p1) ()) (t (.inl (W.target p1))) := by
                have hP := hStepK.2 (.inl (W.target p1))
                unfold Participates at hP; split at hP
                · rename_i hAbs
                  simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                · exact hP
              have hInOut := hWinCy' k (by omega) hk2.le
              rw [hLocalK.2.2.2.2.1] at hInOut; cases hInOut
            have hPostCy' : r.stateAt (c_y + 1) = u_cy' := by simp only [Path.stateAt, hEvCy']
            have hLevCy1 : (r.stateAt (c_y + 1) (.inl (W.target p1))).level =
                (r.stateAt c_y (.inl (W.target p1))).level := by
              rw [hPostCy', service_head_effect run.2 hEvCy' hHeadCy']
              simp only [dispatch, receiveConnect]
              split
              · split
                · exact hWakeLevCy'
                · split <;> exact hWakeLevCy'
              · split <;> exact hWakeLevCy'
            have hMetaCy' := (metadata_preserved_without_installation run (by omega : c_y + 1 ≤ s_ymid) hNoInstCy').2.1
            have hMonY0 := hMono (W.target p1) (by omega : m0 + 1 ≤ m) (by omega : m ≤ j2)
            omega
      · -- `i.parent ≠ some p1` at `c + 1`: apply `nonparent_epoch_consumes_report_before_parent_install` with `b_i := c0`!
        exact nonparent_epoch_consumes_report_before_parent_install run
          (by omega : c < s2) hs2j (by omega : j_hi ≤ a) hEarlier hSrc
          hLevC1 hParC1 hLevS2 hc0LtC.le hBrC0 (by omega : (r.stateAt c0 (.inl i)).level < l_m)
          hParHi orig_hi hWireHi hPktHi hSentAtHi
    · -- `s_in0` came from `absorb`/`announce` at `c0`: `completed_connect_index_unique` gives `c0 = c`!
      have hc0Eq : c0 = c := completed_connect_index_unique run hEvC0 hHeadC0 hCompC0 hEvC hHeadC hCompC
      subst c0
      have hStepC := run.2 c _ u_c hEvC
      have hLocalC : localStep W.toLinks i (r.stateAt c (.inl i))
          (.internal i ()) (u_c (.inl i)) := by
        have hP := hStepC.2 (.inl i)
        unfold Participates at hP; split at hP
        · rename_i hAbs
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
        · exact hP
      have hOutEmptyC : (r.stateAt c (.inl i)).outbox = [] := hLocalC.2.2.2.2.1
      have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hOutC1Count : ((r.stateAt (c + 1) (.inl i)).outbox.filter fun x =>
          match x.2 with | .initiate _ _ _ => true | _ => false).length ≤ 1 := by
        rw [hPostC, service_head_effect run.2 hEvC hHeadC]
        have hWakeNoInit : ((wake (W.incident i) W.weight {r.stateAt c (.inl i) with inbox := tl_c}).outbox.filter
            fun x => match x.2 with | .initiate _ _ _ => true | _ => false) = [] := by
          unfold wake; split
          · cases least _ _ with
            | none => simp [hOutEmptyC]
            | some _ => simp [emit, select, hOutEmptyC]
          · simp [hOutEmptyC]
        simp only [dispatch, receiveConnect]
        split
        · split
          · simp [select, hWakeNoInit]
          · split <;> simp [emit, select, hWakeNoInit]
        · split
          · simp [defer, hWakeNoInit]
          · simp [emit, hWakeNoInit]
      -- On `(c, s_in]`, `i.outbox` is non-empty (`hWinC`), so no `.internal i ()` and no `.invoke i ()` (if awake; `c` is awake after `wake`)
      -- can add an `Initiate` to `i.outbox`, while `.send` at `s_in0` strictly decreases the `Initiate` filter length!
      have hNoAdd : ∀ z, c + 1 ≤ z → z < s_in →
          ((r.stateAt (z + 1) (.inl i)).outbox.filter fun x =>
            match x.2 with | .initiate _ _ _ => true | _ => false).length ≤
          ((r.stateAt z (.inl i)).outbox.filter fun x =>
            match x.2 with | .initiate _ _ _ => true | _ => false).length -
          (if z = s_in0 then 1 else 0) := by
        intro z hz1 hz2
        have hNonEmptyZ : (r.stateAt z (.inl i)).outbox ≠ [] := by
          intro hE; have hIn := hWinC z (by omega) hz2.le; rw [hE] at hIn; cases hIn
        cases hEvZ : r.events.get? z with
        | none =>
          have hNe : z ≠ s_in0 := by intro hEq; subst hEq; rw [hSendIn0] at hEvZ; cases hEvZ
          simp [Path.stateAt, hEvZ, hNe]
        | some next =>
          obtain ⟨actZ, uZ⟩ := next
          have hPostZ : r.stateAt (z + 1) = uZ := by simp only [Path.stateAt, hEvZ]
          rw [hPostZ]
          have hPart := (run.2 z actZ uZ hEvZ).2 (.inl i)
          unfold Participates at hPart
          split at hPart
          · have hNe : z ≠ s_in0 := by
              intro hEq; subst hEq; rw [hSendIn0] at hEvZ; injection hEvZ with hPair
              injection hPair with hAct _; subst hAct
              rename_i hAbs
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, hSrc] at hAbs
            simp [hNe, hPart]
          · have hLocalZ : localStep W.toLinks i (r.stateAt z (.inl i)) actZ (uZ (.inl i)) := hPart
            cases actZ with
            | send q pkt =>
              rcases hLocalZ with ⟨_, _, rest, hOut, hEq⟩
              rw [hEq, hOut]
              by_cases hzs : z = s_in0
              · subst hzs; rw [hSendIn0] at hEvZ; injection hEvZ with hPair
                injection hPair with hAct _; injection hAct with _ hPktEq; subst hPktEq
                simp
              · simp only [hzs, ↓reduceIte, Nat.sub_zero, List.filter_cons]
                split <;> simp
            | receive q pkt =>
              have hNe : z ≠ s_in0 := by intro hEq; subst hEq; rw [hSendIn0] at hEvZ; cases hEvZ
              rcases hLocalZ with ⟨_, hEq⟩
              simp [hNe, hEq]
            | invoke j _ =>
              have hNe : z ≠ s_in0 := by intro hEq; subst hEq; rw [hSendIn0] at hEvZ; cases hEvZ
              rcases hLocalZ with ⟨rfl, hEq⟩
              have hEq' : (uZ (.inl j) : State Port) = wakeInput W.toLinks j (r.stateAt z (.inl j)) := hEq
              simp only [hNe, ↓reduceIte, Nat.sub_zero, hEq', wakeInput]
              by_cases hSt : (r.stateAt z (.inl j)).stopped = true
              · simp [hSt]
              · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
                by_cases hAsl : (r.stateAt z (.inl j)).phase = .asleep
                · simp only [hAsl, ↓reduceIte]
                  cases least _ _ with
                  | none => exact le_refl _
                  | some _ => simp [emit, select]
                · simp [hAsl]
            | respond j y => exact nomatch y
            | stop j =>
              have hNe : z ≠ s_in0 := by intro hEq; subst hEq; rw [hSendIn0] at hEvZ; cases hEvZ
              rcases hLocalZ with ⟨_, hEq⟩; simp [hNe, hEq]
            | internal j u =>
              cases u
              rcases hLocalZ with ⟨rfl, _, _, _, hEmp, _⟩
              exact (hNonEmptyZ hEmp).elim
      -- Telescope from `c + 1` to `s_in` passing through `s_in0` (`c + 1 ≤ s_in0 < s_in`):
      have hDec : ∀ d, c + 1 + d ≤ s_in →
          ((r.stateAt (c + 1 + d) (.inl i)).outbox.filter fun x =>
            match x.2 with | .initiate _ _ _ => true | _ => false).length ≤
          if s_in0 < c + 1 + d then 0 else 1 := by
        intro d
        induction d with
        | zero => intro _; simp [show ¬ s_in0 < c + 1 by omega, hOutC1Count]
        | succ d ih =>
          intro hd
          have hPrev := ih (by omega)
          have hStep := hNoAdd (c + 1 + d) (by omega) (by omega)
          have hAssoc : c + 1 + (d + 1) = c + 1 + d + 1 := by omega
          rw [hAssoc]
          by_cases hEqS : c + 1 + d = s_in0
          · simp only [hEqS, ↓reduceIte] at hStep
            simp only [hEqS, Nat.lt_irrefl, ↓reduceIte] at hPrev
            rw [hEqS]
            simp only [Nat.lt_succ_self, ↓reduceIte]
            omega
          · simp only [hEqS, ↓reduceIte, Nat.sub_zero] at hStep
            by_cases hLtS : s_in0 < c + 1 + d
            · simp only [hLtS, ↓reduceIte] at hPrev
              simp only [show s_in0 < c + 1 + d + 1 by omega, ↓reduceIte]
              omega
            · simp only [hLtS, ↓reduceIte] at hPrev
              simp only [show ¬ s_in0 < c + 1 + d + 1 by omega, ↓reduceIte]
              omega
      have hZeroAtSin := hDec (s_in - (c + 1)) (by omega)
      have hSub : c + 1 + (s_in - (c + 1)) = s_in := by omega
      rw [hSub] at hZeroAtSin
      simp only [hSinOrd, ↓reduceIte] at hZeroAtSin
      have hMemSin : (p1, Packet.initiate l_m f_m mode_m) ∈ (r.stateAt s_in (.inl i)).outbox :=
        hWinC s_in hcLt (le_refl s_in)
      have hPosSin : 0 < ((r.stateAt s_in (.inl i)).outbox.filter fun x =>
          match x.2 with | .initiate _ _ _ => true | _ => false).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hMemSin, rfl⟩)
      omega

theorem wave_boundary_no_double_winning_parent_report
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i j1 j2}
    (h12 : j1 < j2) (hj2Lt : j2 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (noInst : NoInstallation r i (j1 + 1) j2)
    (hWin1 : WinningParentReportAt r i j1)
    (hWin2 : WinningParentReportAt r i j2) : False :=
  wave_boundary_no_double_winning_parent_report_le run distinct onePort h12 hj2Lt.le hEarlier forestA noInst hWin1 hWin2


end DistributedAlgorithms.GHS.Protocol

