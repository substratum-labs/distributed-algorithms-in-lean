import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryChangeRootReportArm
import DistributedAlgorithms.IOA.AsyncGHSRoutingCharge

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- No process `i` can service two `ChangeRootTrigger` events `j1 < j`
separated by `NoInstallation r i (j1 + 1) j`. -/
def NoDoubleTriggerAt (r : Path (Config Node Port) (Action Node Port)) (j : Nat) : Prop :=
  ∀ i j1 u1 p1 m1 tail1 u2 p2 m2 tail2,
    j1 < j →
    NoInstallation r i (j1 + 1) j →
    r.events.get? j1 = some (.internal i (), u1) →
    (r.stateAt j1 (.inl i)).inbox = (p1, m1) :: tail1 →
    ChangeRootTrigger (r.stateAt j1 (.inl i)) p1 m1 →
    r.events.get? j = some (.internal i (), u2) →
    (r.stateAt j (.inl i)).inbox = (p2, m2) :: tail2 →
    ChangeRootTrigger (r.stateAt j (.inl i)) p2 m2 → False

/-- Every `.changeRoot` serviced at `j` on port `p_cr` arrives from the
receiver's current parent `p_cr`, without any intervening installation at `i`
since `i`'s non-parent `Report (some v)` send `s_rep` that originated the
parent's best hop at `a_bh < j_y < s_cr < j`. -/
def ChangeRootFromParentAt (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) : Prop :=
  ∀ i p_cr u tail,
    r.events.get? j = some (.internal i (), u) →
    (r.stateAt j (.inl i)).inbox = (p_cr, .changeRoot) :: tail →
    (r.stateAt j (.inl i)).parent = some p_cr ∧
    ∃ (orig_cr : ConsumedRoutingInput W.toLinks r j),
      orig_cr.wire = W.reverse p_cr ∧
      orig_cr.packet = .changeRoot ∧
      ∃ s_rep d_rep a_bh j_y u_rep u_drep u_a u_y v tail_a labels_a p_y m_y tail_y,
        s_rep < d_rep ∧ d_rep < a_bh ∧ a_bh < j_y ∧ j_y < orig_cr.sentAt ∧ orig_cr.sentAt < j ∧
        NoInstallation r i s_rep j ∧
        NoInstallation r (W.target p_cr) a_bh j_y ∧
        r.events.get? s_rep = some (.send p_cr (.report (some v)), u_rep) ∧
        r.events.get? d_rep = some (.receive p_cr (.report (some v)), u_drep) ∧
        WireOccurrenceMatch r p_cr s_rep d_rep ∧
        r.events.get? a_bh = some (.internal (W.target p_cr) (), u_a) ∧
        inboxOccurrences W.toLinks r (W.target p_cr) a_bh = (d_rep, W.reverse p_cr, .report (some v)) :: labels_a ∧
        (r.stateAt a_bh (.inl (W.target p_cr))).inbox = (W.reverse p_cr, .report (some v)) :: tail_a ∧
        (r.stateAt a_bh (.inl (W.target p_cr))).parent ≠ some (W.reverse p_cr) ∧
        r.events.get? j_y = some (.internal (W.target p_cr) (), u_y) ∧
        (r.stateAt j_y (.inl (W.target p_cr))).inbox = (p_y, m_y) :: tail_y ∧
        ChangeRootTrigger (r.stateAt j_y (.inl (W.target p_cr))) p_y m_y ∧
        (∀ k, j_y < k → k ≤ orig_cr.sentAt →
          (W.reverse p_cr, Packet.changeRoot) ∈ (r.stateAt k (.inl (W.target p_cr))).outbox)

/-- Every `WinningComparisonReportTrace` at `j` consumes a peer `Report` sent
strictly after the local `ParentInstallation`'s `Initiate` send. -/
def FreshWinningPeerReportAt (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) : Prop :=
  ∀ root (trace : WinningComparisonReportTrace W r root j),
    trace.localInstall.sentAt < trace.peerSend

/-- Helper: a non-parent `Report` service at `a_bh` pops its inbox head without
deferring, so two such services consuming the same `s_rep` send must be equal. -/
private theorem nonparent_report_service_unique_of_same_send
    (run : r.IsExecution (network W.toLinks))
    {y e v s_rep d1 d2 a1 a2 u1 u2 ud1 ud2 labels1 labels2 tail1 tail2}
    (hRecv1 : r.events.get? d1 = some (.receive e (.report v), ud1))
    (hRecv2 : r.events.get? d2 = some (.receive e (.report v), ud2))
    (hMatch1 : WireOccurrenceMatch r e s_rep d1)
    (hMatch2 : WireOccurrenceMatch r e s_rep d2)
    (hEv1 : r.events.get? a1 = some (.internal y (), u1))
    (hEv2 : r.events.get? a2 = some (.internal y (), u2))
    (hOcc1 : inboxOccurrences W.toLinks r y a1 = (d1, W.reverse e, .report v) :: labels1)
    (hOcc2 : inboxOccurrences W.toLinks r y a2 = (d2, W.reverse e, .report v) :: labels2)
    (hHead1 : (r.stateAt a1 (.inl y)).inbox = (W.reverse e, .report v) :: tail1)
    (hHead2 : (r.stateAt a2 (.inl y)).inbox = (W.reverse e, .report v) :: tail2)
    (hNotPar1 : (r.stateAt a1 (.inl y)).parent ≠ some (W.reverse e))
    (hNotPar2 : (r.stateAt a2 (.inl y)).parent ≠ some (W.reverse e)) :
    a1 = a2 := by
  have hdEq : d1 = d2 := by
    rcases lt_trichotomy d1 d2 with hLt | hEq | hGt
    · exact (wire_occurrence_send_ne_of_receive_lt hLt hRecv1 hMatch1 hMatch2 rfl).elim
    · exact hEq
    · exact (wire_occurrence_send_ne_of_receive_lt hGt hRecv2 hMatch2 hMatch1 rfl).elim
  subst hdEq
  have hPop : ∀ {a u labels tail},
      r.events.get? a = some (.internal y (), u) →
      inboxOccurrences W.toLinks r y a = (d1, W.reverse e, .report v) :: labels →
      (r.stateAt a (.inl y)).inbox = (W.reverse e, .report v) :: tail →
      (r.stateAt a (.inl y)).parent ≠ some (W.reverse e) →
      (u (.inl y)).inbox = labels.map Prod.snd := by
    intro a u labels tail hEv hOcc hHead hNotPar
    have hEr := inbox_occurrences_erase W.toLinks run y a
    rw [hOcc, List.map_cons, hHead] at hEr
    have hTl : tail = labels.map Prod.snd := (List.cons.inj hEr).2.symm
    rw [service_head_effect run.2 hEv hHead, hTl]
    simp only [dispatch, receiveReport]
    rw [ite_eq_left hNotPar]
    unfold relayReport updateBest
    split
    · split
      · split <;> rfl
      · rfl
    · split
      · split <;> rfl
      · rfl
  rcases lt_trichotomy a1 a2 with hLt | hEq | hGt
  · have hGone := consumed_head_label_cannot_recur hEv1 hOcc1 (hPop hEv1 hOcc1 hHead1 hNotPar1) hLt
    exact (hGone (by simp [inboxDeliveryLabels, hOcc2])).elim
  · exact hEq
  · have hGone := consumed_head_label_cannot_recur hEv2 hOcc2 (hPop hEv2 hOcc2 hHead2 hNotPar2) hGt
    exact (hGone (by simp [inboxDeliveryLabels, hOcc1])).elim

/-- Helper: under `∀ b < a, WaveBoundaryCertificate W r b`, if `a_bh < j_hi < a`
is a non-parent `Report (some v)` service at `W.target p1`, `j_w` has a
`WinningComparisonReportTrace W r i j_w` on `p1` with `FreshWinningPeerReportAt W r j_w`
and `NoInstallation r i (j_w + 1) j_hi`, then `trace.peerSend < a_bh` is impossible. -/
private theorem winning_peer_report_not_before_child_debit
    (run : r.IsExecution (network W.toLinks))
    {a i p1 j_w j_hi a_bh u_a v tail_a}
    (hjhiLt : j_hi < a) (habhLt : a_bh < j_hi)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc : W.source p1 = i)
    (hFreshW : FreshWinningPeerReportAt W r j_w)
    (hNoInstWin : NoInstallation r i (j_w + 1) j_hi)
    (hEvA : r.events.get? a_bh = some (.internal (W.target p1) (), u_a))
    (hHeadA : (r.stateAt a_bh (.inl (W.target p1))).inbox = (W.reverse p1, .report (some v)) :: tail_a)
    (hNotParA : (r.stateAt a_bh (.inl (W.target p1))).parent ≠ some (W.reverse p1))
    (hOrigin : ∃ (trace : WinningComparisonReportTrace W r i j_w),
      trace.parent = p1 ∧ trace.peerSend < a_bh) : False := by
  obtain ⟨trace, hTracePar, hPeerLt⟩ := hOrigin
  rcases hTracePar with rfl
  have hFresh : trace.localInstall.sentAt < trace.peerSend := hFreshW i trace
  -- `a_bh` is a `ChildReportDebit` at `y := W.target p1`, so `CountedDebitOrigin` gives `s_req < a_bh`!
  have hDebA : ChildReportDebit r (W.target trace.parent) a_bh :=
    ⟨W.reverse trace.parent, some v, u_a, tail_a, hEvA, hHeadA, hNotParA⟩
  obtain ⟨orig⟩ := (hEarlier a_bh (by omega)).ext.boundary.origins (W.target trace.parent) hDebA
  have hReqLtA : orig.epoch.requestSend < a_bh := orig.before
  have hPeerLeReq : trace.peerSend ≤ orig.epoch.requestSend := by
    by_contra hGt
    have hReqLtPeer : orig.epoch.requestSend < trace.peerSend := by omega
    have hDueZero : (r.stateAt trace.peerSend (.inl (W.target trace.parent))).reportsDue = 0 := by
      have hSnap := (sent_report_has_ready_minimum run trace.peerSent).2.1
      rwa [W.source_reverse] at hSnap
    obtain ⟨j_d, hjdLt, orig_d, hSameReq⟩ := counted_request_has_debit_at_zero run
      (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
      (fun actor k hk deb => (hEarlier k (by omega)).ext.boundary.origins actor deb)
      hDueZero orig.counted hReqLtPeer
    obtain ⟨k0, hk0Lt, actor0, hZeroDue, ⟨d0⟩⟩ := repeated_request_debit_requires_earlier_zero_debit run
      (by omega : j_d < a_bh) orig_d.debit orig.debit orig_d.epoch orig.epoch hSameReq
      (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
    have hZeroDeb : ChildReportDebit r actor0 k0 := by
      have hEr := inbox_occurrences_erase W.toLinks run actor0 k0
      rw [d0.head, List.map_cons] at hEr
      exact ⟨d0.port, d0.value, d0.serviceState, _, d0.serviceEvent, hEr.symm, d0.nonparent⟩
    have hPosDue := counted_origins_exclude_zero_debit run
      (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
      (fun actor k hk deb => (hEarlier k (by omega)).ext.boundary.origins actor deb) hZeroDeb
    omega
  -- Therefore `trace.localInstall.sentAt < trace.peerSend ≤ orig.epoch.requestSend`!
  have hSentLtReq : trace.localInstall.sentAt < orig.epoch.requestSend := by omega
  have hOrigPort : orig.debit.port = W.reverse trace.parent := by
    have hEr := inbox_occurrences_erase W.toLinks run (W.target trace.parent) a_bh
    rw [orig.debit.head, List.map_cons, hHeadA] at hEr
    exact (Prod.mk.inj (List.cons.inj hEr).1).1
  have hOrigTgt : W.target orig.debit.port = i := by rw [hOrigPort, W.target_reverse, hSrc]
  have hOrigRevPort : W.reverse orig.debit.port = trace.parent := by rw [hOrigPort, W.reverse_reverse]
  have hOrigInstHead : (r.stateAt orig.epoch.installation (.inl i)).inbox =
      (trace.parent, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) :: orig.epoch.installationLabels.map Prod.snd := by
    have hEr := inbox_occurrences_erase W.toLinks run i orig.epoch.installation
    have hH := orig.epoch.installationHead
    rw [hOrigTgt, hOrigRevPort] at hH
    rw [hH, List.map_cons] at hEr
    exact hEr.symm
  have hOrigInstEv : r.events.get? orig.epoch.installation = some (.internal i (), orig.epoch.installedState) := by
    have h := orig.epoch.installationEvent; rwa [hOrigTgt] at h
  -- `orig.epoch.installation < j_w` (since `NoInstallation r i (j_w + 1) j_hi` and `j_w` services `.report`).
  have hOrigInstLtJw : orig.epoch.installation < j_w := by
    by_contra hGe
    have hNe : orig.epoch.installation ≠ j_w := by
      intro hEq
      rw [hEq] at hOrigInstEv hOrigInstHead
      have hEvW := trace.comparison; rw [trace.owner] at hEvW
      rw [hEvW] at hOrigInstEv; injection hOrigInstEv with hPair
      have hHdW := trace.head; rw [trace.owner] at hHdW
      rw [hHdW] at hOrigInstHead; cases hOrigInstHead
    exact hNoInstWin orig.epoch.installation (by omega)
      (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans (orig.debit.deliveryBeforeService.trans habhLt)))
      orig.epoch.installedState trace.parent orig.epoch.level orig.epoch.core orig.epoch.mode _ hOrigInstEv hOrigInstHead
  -- Since `trace.localInstall.epoch` has `NoInstallation r i (trace.localInstall.installation + 1) j_w`,
  -- we must have `orig.epoch.installation ≤ trace.localInstall.installation`!
  have hOrigInstLeLoc : orig.epoch.installation ≤ trace.localInstall.installation := by
    by_contra hGt
    have hEp := trace.localInstall.epoch
    rw [trace.owner] at hEp
    exact hEp orig.epoch.installation (by omega) hOrigInstLtJw
      orig.epoch.installedState trace.parent orig.epoch.level orig.epoch.core orig.epoch.mode _ hOrigInstEv hOrigInstHead
  -- Compare `orig.epoch.installation` and `trace.localInstall.installation`!
  rcases hOrigInstLeLoc.eq_or_lt with hEqInst | hLtInst
  · -- Same installation: so `orig.epoch.requestSend = trace.localInstall.sentAt`, contradicting `hSentLtReq`!
    have hDelEq : orig.epoch.requestDelivery = trace.localInstall.delivery := by
      have hH1 := orig.epoch.installationHead
      have hH2 := trace.localInstall.installedHead
      rw [hOrigTgt] at hH1; rw [trace.owner] at hH2
      rw [hEqInst] at hH1; rw [hH1] at hH2
      exact (Prod.mk.inj (List.cons.inj hH2).1).1
    have hOrd1 : WireOccurrenceMatch r (W.reverse trace.parent) orig.epoch.requestSend trace.localInstall.delivery := by
      have h := orig.epoch.matchOrdinal; rwa [hOrigPort, hDelEq] at h
    have hSend1 : r.events.get? orig.epoch.requestSend =
        some (.send (W.reverse trace.parent) (.initiate orig.epoch.level orig.epoch.core orig.epoch.mode), orig.epoch.sendState) := by
      have h := orig.epoch.sendEvent; rwa [hOrigPort] at h
    have hSendEq := wire_occurrence_send_unique hSend1 trace.localInstall.sent hOrd1 trace.localInstall.ordinal
    omega
  · -- `orig.epoch.installation < trace.localInstall.installation`:
    -- `trace.localInstall.sentAt < orig.epoch.requestSend` forces `trace.localInstall.delivery < orig.epoch.requestDelivery`!
    have hOrd1 : WireOccurrenceMatch r (W.reverse trace.parent) orig.epoch.requestSend orig.epoch.requestDelivery :=
      hOrigPort ▸ orig.epoch.matchOrdinal
    have hDelLt : trace.localInstall.delivery < orig.epoch.requestDelivery :=
      wire_occurrence_receive_lt_of_send_lt hSentLtReq trace.localInstall.sent trace.localInstall.ordinal hOrd1
    have hRecvLoc := (inbox_occurrence_label_is_delivery W.toLinks (trace.localInstall.installedHead ▸ List.mem_cons_self ..)).2.choose_spec.1
    have hRecvOrig : r.events.get? orig.epoch.requestDelivery =
        some (.receive (W.reverse trace.parent) (.initiate orig.epoch.level orig.epoch.core orig.epoch.mode), orig.epoch.deliveryState) := by
      have h := orig.epoch.deliveryEvent; rwa [hOrigPort] at h
    have hTgtRev : W.target (W.reverse trace.parent) = i := (W.target_reverse trace.parent).trans hSrc
    have hLblOrig : inboxDeliveryLabels W.toLinks r i orig.epoch.installation =
        orig.epoch.requestDelivery :: orig.epoch.installationLabels.map Prod.fst := by
      have h := orig.epoch.installationHead; rw [hOrigTgt] at h
      simp [inboxDeliveryLabels, h]
    obtain ⟨pop, _, hPopLt, u_pop, rest_pop, hEvPop, hLblPop⟩ :=
      earlier_delivery_serviced_before_later_head W.toLinks hRecvLoc hRecvOrig hTgtRev hTgtRev
        hDelLt orig.epoch.beforeInstallation hLblOrig
    -- At `pop`, `i` services `Initiate` (which NEVER defers!), contradicting `trace.localInstall.installedHead` at `trace.localInstall.installation > pop`!
    cases hOccPop : inboxOccurrences W.toLinks r i pop with
    | nil => simp [inboxDeliveryLabels, hOccPop] at hLblPop
    | cons entry occ_tl =>
      obtain ⟨lbl_p, q_p, pkt_p⟩ := entry
      have hLblEq : lbl_p = trace.localInstall.delivery := by
        rw [inboxDeliveryLabels, hOccPop, List.map_cons] at hLblPop
        exact (List.cons.inj hLblPop).1
      subst hLblEq
      have hMemPop : (trace.localInstall.delivery, q_p, pkt_p) ∈ inboxOccurrences W.toLinks r i pop := by
        simp [hOccPop]
      obtain ⟨_, u_chk, hEvChk, _⟩ := inbox_occurrence_label_is_delivery W.toLinks hMemPop
      rw [hRecvLoc] at hEvChk; injection hEvChk with hPair; injection hPair with hAct _
      injection hAct with hPEq hPktEq
      subst hPktEq
      have hInbPop : (r.stateAt pop (.inl i)).inbox =
          (q_p, Packet.initiate (r.stateAt j_w (.inl (W.source trace.parent))).level
            trace.localInstall.core trace.localInstall.mode) :: occ_tl.map Prod.snd := by
        have hEr := inbox_occurrences_erase W.toLinks run i pop
        rw [hOccPop, List.map_cons] at hEr; exact hEr.symm
      have hPoppedPop : (u_pop (.inl i)).inbox = occ_tl.map Prod.snd := by
        rw [service_head_effect run.2 hEvPop hInbPop]
        simp only [dispatch, receiveInitiate]
        cases trace.localInstall.mode with
        | searching =>
          simp only [↓reduceIte]; unfold probe
          cases least _ _ with
          | none => unfold relayReport; split; · split <;> rfl
                    · rfl
          | some _ => rfl
        | settled => simp only [reduceCtorEq, ↓reduceIte]
      have hGone := consumed_head_label_cannot_recur hEvPop hOccPop hPoppedPop
        (hPopLt.trans hLtInst)
      have hInLoc : trace.localInstall.delivery ∈ inboxDeliveryLabels W.toLinks r i trace.localInstall.installation := by
        have h := trace.localInstall.installedHead; rw [trace.owner] at h
        simp [inboxDeliveryLabels, h]
      exact hGone hInLoc

/-- Inductive step for `NoDoubleTriggerAt`: under `distinct`, `onePort`,
`∀ b < a, WaveBoundaryCertificate W r b`, and acyclic `BranchGraph W (r.stateAt a)`,
if `NoDoubleTriggerAt r k` holds for all `k < j`, `ChangeRootFromParentAt W r k`
holds for all `k ≤ j`, and `FreshWinningPeerReportAt W r k` holds for all `k ≤ j`
(with `j < a`), then `NoDoubleTriggerAt r j` holds. -/
theorem wave_boundary_no_double_trigger_of_changeRoot_from_parent
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j} (hjLt : j < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hIHNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hFromParent : ∀ k ≤ j, ChangeRootFromParentAt W r k)
    (hFreshPeer : ∀ k ≤ j, FreshWinningPeerReportAt W r k) :
    NoDoubleTriggerAt r j := by
  intro i j1 u1 p1 m1 tail1 u2 p2 m2 tail2 h12 hNoInst hEv1 hHead1 hTrig1 hEv2 hHead2 hTrig2
  -- Helper: `i.parent` is preserved across `[j1, j]` (since `j1` is a `ChangeRootTrigger`, not an `Initiate`).
  have hParPres : (r.stateAt j (.inl i)).parent = (r.stateAt j1 (.inl i)).parent := by
    have hPar1 : (r.stateAt (j1 + 1) (.inl i)).parent = (r.stateAt j1 (.inl i)).parent := by
      have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEv1]
      rw [hPost1, service_head_effect run.2 hEv1 hHead1]
      rcases hTrig1 with rfl | ⟨v1, rfl, hP1, hNS1, hImp1⟩
      · simp only [dispatch]; unfold followBest; split; · rfl
        · split <;> rfl
      · simp only [dispatch, receiveReport]
        rw [ite_eq_right (not_not_intro hP1), ite_eq_right hNS1, ite_eq_left hImp1]
        unfold followBest; split; · rfl
        · split <;> rfl
    have hMeta := (metadata_preserved_without_installation run (Nat.succ_le_of_lt h12) hNoInst).2.2
    rw [hMeta, hPar1]
  have hCounts : ∀ k < j, ProbeMessageInvariant W.toLinks (r.stateAt k) :=
    fun k hk => (hEarlier k (hk.trans hjLt)).ext.boundary.counts
  have hOrigins : ∀ actor k, k < j → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k) :=
    fun actor k hk deb => (hEarlier k (hk.trans hjLt)).ext.boundary.origins actor deb
  rcases hTrig1 with rfl | ⟨v1, rfl, hPar1, hNS1, hImp1⟩
  · -- `j1` is `.changeRoot` on `p1`!
    obtain ⟨hPar1, orig_cr1, hWire1, hPkt1, s_rep1, d_rep1, a_bh1, j_y1, u_rep1, u_drep1, u_a1, u_y1,
      v_1, tl_a1, lbl_a1, p_y1, m_y1, tl_y1, hsrep1, hdrep1, habh1, hjy1, hscr1,
      hNoInstS1, hNoInstY1, hSendRep1, hRecvRep1, hMatchRep1, hEvA1, hOccA1, hHeadA1, hNotParA1,
      hEvY1, hHeadY1, hTrigY1, hWinCR1⟩ := hFromParent j1 h12.le i p1 u1 tail1 hEv1 hHead1
    have hSrc1 : W.source p1 = i := (inbox_packet_has_receive run j1 (hHead1 ▸ List.mem_cons_self ..)).1
    rcases hTrig2 with rfl | ⟨v2, rfl, hPar2, hNS2, hImp2⟩
    · -- Case (CR, CR): `j` is also `.changeRoot` on `p2`!
      obtain ⟨hPar2, orig_cr2, hWire2, hPkt2, s_rep2, d_rep2, a_bh2, j_y2, u_rep2, u_drep2, u_a2, u_y2,
        v_2, tl_a2, lbl_a2, p_y2, m_y2, tl_y2, hsrep2, hdrep2, habh2, hjy2, hscr2,
        hNoInstS2, hNoInstY2, hSendRep2, hRecvRep2, hMatchRep2, hEvA2, hOccA2, hHeadA2, hNotParA2,
        hEvY2, hHeadY2, hTrigY2, hWinCR2⟩ := hFromParent j (le_refl j) i p2 u2 tail2 hEv2 hHead2
      have hp21 : p2 = p1 := Option.some.inj (hPar2.symm.trans (hParPres.trans hPar1))
      subst p2
      -- `s_rep1 = s_rep2` (otherwise `no_second_report_without_installation` contradicts `NoInstallation` on `[min, max]`).
      have hsrepEq : s_rep1 = s_rep2 := by
        rcases lt_trichotomy s_rep1 s_rep2 with hLt | hEq | hGt
        · have hNoMid : NoInstallation r (W.source p1) (s_rep1 + 1) s_rep2 := by
            rw [hSrc1]
            intro k hk1 hk2
            by_cases hkLt1 : k < j1
            · exact hNoInstS1 k (by omega) hkLt1
            · by_cases hkEq1 : k = j1
              · subst k
                intro t q l f mode tl hEvK hHdK
                rw [hEv1] at hEvK; injection hEvK with _; rw [hHead1] at hHdK; cases hHdK
              · exact hNoInst k (by omega) (by omega)
          exact (no_second_report_without_installation run hSendRep1 hSendRep2 rfl hLt hNoMid
            (fun k hk => hCounts k (by omega))
            (fun actor k hk deb => hOrigins actor k (by omega) deb)).elim
        · exact hEq
        · have hNoMid : NoInstallation r (W.source p1) (s_rep2 + 1) s_rep1 := by
            rw [hSrc1]
            intro k hk1 hk2
            exact hNoInstS2 k (by omega) (by omega)
          exact (no_second_report_without_installation run hSendRep2 hSendRep1 rfl hGt hNoMid
            (fun k hk => hCounts k (by omega))
            (fun actor k hk deb => hOrigins actor k (by omega) deb)).elim
      subst hsrepEq
      have hvEq : v_1 = v_2 := by
        rw [hSendRep1] at hSendRep2; injection hSendRep2 with hPair; injection hPair with hAct _
        injection hAct with _ hPkt; injection hPkt with hV; exact Option.some.inj hV
      subst hvEq
      -- Therefore `a_bh1 = a_bh2` by `nonparent_report_service_unique_of_same_send`!
      have haEq : a_bh1 = a_bh2 := nonparent_report_service_unique_of_same_send run
        hRecvRep1 hRecvRep2 hMatchRep1 hMatchRep2 hEvA1 hEvA2 hOccA1 hOccA2 hHeadA1 hHeadA2 hNotParA1 hNotParA2
      subst haEq
      -- And `orig_cr1.sentAt ≠ orig_cr2.sentAt` (`same_send_same_service`), hence `j_y1 ≠ j_y2`!
      have hScrNe : orig_cr1.sentAt ≠ orig_cr2.sentAt := by
        intro hEq; have := orig_cr1.same_send_same_service orig_cr2 hEq; omega
      have hjyNe : j_y1 ≠ j_y2 := by
        intro hEq; subst hEq
        -- If `orig_cr1.sentAt < orig_cr2.sentAt`, `physical_changeRoot_drains_source` at `orig_cr1.sentAt`
        -- contradicts `hWinCR2 (orig_cr1.sentAt + 1)`!
        rcases lt_or_gt_of_ne hScrNe with hLt | hGt
        · have hSent1 : r.events.get? orig_cr1.sentAt = some (.send (W.reverse p1) .changeRoot, orig_cr1.sendState) := by
            have h := orig_cr1.sent; rwa [hWire1, hPkt1] at h
          have hDrain := physical_changeRoot_drains_source run hSent1 (W.reverse p1)
          rw [W.source_reverse] at hDrain
          have hPost1 : r.stateAt (orig_cr1.sentAt + 1) = orig_cr1.sendState := by simp only [Path.stateAt, hSent1]
          exact hDrain (hPost1 ▸ hWinCR2 (orig_cr1.sentAt + 1) (by omega) hLt)
        · have hSent2 : r.events.get? orig_cr2.sentAt = some (.send (W.reverse p1) .changeRoot, orig_cr2.sendState) := by
            have h := orig_cr2.sent; rwa [hWire2, hPkt2] at h
          have hDrain := physical_changeRoot_drains_source run hSent2 (W.reverse p1)
          rw [W.source_reverse] at hDrain
          have hPost2 : r.stateAt (orig_cr2.sentAt + 1) = orig_cr2.sendState := by simp only [Path.stateAt, hSent2]
          exact hDrain (hPost2 ▸ hWinCR1 (orig_cr2.sentAt + 1) (by omega) hGt)
      -- Now `min j_y1 j_y2 < max j_y1 j_y2 < j` in the same `NoInstallation` epoch of `W.target p1`: contradicts `hIHNoDouble`!
      rcases lt_or_gt_of_ne hjyNe with hLt | hGt
      · exact hIHNoDouble j_y2 (by omega) (W.target p1) j_y1 u_y1 p_y1 m_y1 tl_y1 u_y2 p_y2 m_y2 tl_y2
          hLt (fun k hk1 hk2 => hNoInstY2 k (by omega) hk2) hEvY1 hHeadY1 hTrigY1 hEvY2 hHeadY2 hTrigY2
      · exact hIHNoDouble j_y1 (by omega) (W.target p1) j_y2 u_y2 p_y2 m_y2 tl_y2 u_y1 p_y1 m_y1 tl_y1
          hGt (fun k hk1 hk2 => hNoInstY1 k (by omega) hk2) hEvY2 hHeadY2 hTrigY2 hEvY1 hHeadY1 hTrigY1
    · -- Case (CR, W): `j1` is `.changeRoot` on `p1`, `j` is `WinningParentReportAt` on `p2`!
      have hp21 : p2 = p1 := Option.some.inj (hPar2.symm.trans (hParPres.trans hPar1))
      subst p2
      have hWin2 : WinningParentReportAt r i j := ⟨p1, v2, u2, tail2, hEv2, hHead2, hPar2, hNS2, hImp2⟩
      obtain ⟨trace⟩ := hWin2.has_comparison_report_trace run
      have hTracePar : trace.parent = p1 := by
        have hObs := trace.observedParent; rw [trace.owner] at hObs
        exact Option.some.inj (hObs.symm.trans hPar2)
      -- Combine `hNoInstS1` (`[s_rep1, j1)`) and `hNoInst` (`[j1 + 1, j)`) into `NoInstallation r i s_rep1 j`.
      have hNoInstSrepJ : NoInstallation r i s_rep1 j := by
        intro k hk1 hk2
        by_cases hkLt1 : k < j1
        · exact hNoInstS1 k hk1 hkLt1
        · by_cases hkEq1 : k = j1
          · subst k; intro t q l f mode tl hEvK hHdK
            rw [hEv1] at hEvK; injection hEvK with _; rw [hHead1] at hHdK; cases hHdK
          · exact hNoInst k (by omega) hk2
      by_cases hPeerLt : trace.peerSend < a_bh1
      · exact winning_peer_report_not_before_child_debit run hjLt (by omega)
          hEarlier hSrc1 (hFreshPeer j (le_refl j))
          (fun k hk1 hk2 => (by omega : False).elim)
          hEvA1 hHeadA1 hNotParA1 ⟨trace, hTracePar, hPeerLt⟩
      · rcases hTracePar with rfl
        have hPeerSendLtJ : trace.peerSend < j :=
          trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
        have hPeerInstLtJ : trace.peerInstall.installation < j :=
          trace.peerInstall.installedBeforeObservation.trans hPeerSendLtJ
        have hParPeer : (r.stateAt trace.peerSend (.inl (W.target trace.parent))).parent = some (W.reverse trace.parent) := by
          have hSnap := (sent_report_has_ready_minimum run trace.peerSent).2.2.2.2
          rwa [W.source_reverse] at hSnap
        have hPeerInstGt : a_bh1 < trace.peerInstall.installation := by
          by_contra hLe
          have hNe : trace.peerInstall.installation ≠ a_bh1 := by
            intro hEq
            obtain ⟨u_pi, l_pi, f_pi, m_pi, tl_pi, hEvPi, hHdPi⟩ := trace.peerInstall.actual
            rw [W.source_reverse, hEq] at hEvPi hHdPi
            rw [hEvA1] at hEvPi; injection hEvPi with _; rw [hHeadA1] at hHdPi; cases hHdPi
          have hEp := trace.peerInstall.epoch
          rw [W.source_reverse] at hEp
          have hParAtA : (r.stateAt a_bh1 (.inl (W.target trace.parent))).parent = some (W.reverse trace.parent) := by
            have hMeta := (metadata_preserved_without_installation run (by omega : a_bh1 ≤ trace.peerSend)
              (fun k hk1 hk2 => hEp k (by omega) hk2)).2.2
            exact hMeta.symm.trans hParPeer
          exact hNotParA1 hParAtA
        have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
          fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
        have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 < a →
            (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
          intro m1 m2 x h12' h2a
          have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
            intro d
            induction d with
            | zero => intro _; exact le_refl _
            | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
          have hRes := hInd (m2 - m1) (by omega)
          have hSub : m1 + (m2 - m1) = m2 := by omega
          rwa [hSub] at hRes
        have hDebA1 : ChildReportDebit r (W.target trace.parent) a_bh1 :=
          ⟨W.reverse trace.parent, some v_1, u_a1, tl_a1, hEvA1, hHeadA1, hNotParA1⟩
        obtain ⟨orig⟩ := (hEarlier a_bh1 (by omega)).ext.boundary.origins (W.target trace.parent) hDebA1
        have hOrigPort : orig.debit.port = W.reverse trace.parent := by
          have hEr := inbox_occurrences_erase W.toLinks run (W.target trace.parent) a_bh1
          rw [orig.debit.head, List.map_cons, hHeadA1] at hEr
          exact (Prod.mk.inj (List.cons.inj hEr).1).1
        have hOrigTgt : W.target orig.debit.port = i := by rw [hOrigPort, W.target_reverse, hSrc1]
        have hOrigRevPort : W.reverse orig.debit.port = trace.parent := by rw [hOrigPort, W.reverse_reverse]
        have hOrigSentEq : orig.debit.sentAt = s_rep1 := by
          have hDelEq : orig.debit.deliveredAt = d_rep1 := by
            have hH := orig.debit.head
            rw [hOccA1] at hH
            exact (Prod.mk.inj (List.cons.inj hH).1).1.symm
          have hOrdOrig : WireOccurrenceMatch r trace.parent orig.debit.sentAt d_rep1 := by
            have h := orig.debit.matchOrdinal; rwa [hOrigRevPort, hDelEq] at h
          have hValEq : orig.debit.value = some v_1 := by
            have hH := orig.debit.head; rw [hOccA1] at hH
            injection (Prod.mk.inj (Prod.mk.inj (List.cons.inj hH).1).2).2 with hV
            exact hV.symm
          have hSendOrig : r.events.get? orig.debit.sentAt = some (.send trace.parent (.report (some v_1)), orig.debit.sentState) := by
            have h := orig.debit.sendEvent; rwa [hOrigRevPort, hValEq] at h
          exact wire_occurrence_send_unique hSendOrig hSendRep1 hOrdOrig hMatchRep1
        have hReqLtA1 : orig.epoch.requestSend < a_bh1 := orig.before
        obtain ⟨p_cnt, l_cnt, f_cnt, t_cnt, hSendCnt, _, hLevCnt⟩ := orig.counted
        have hSendReq0 : r.events.get? orig.epoch.requestSend =
            some (.send (W.reverse trace.parent) (.initiate orig.epoch.level orig.epoch.core orig.epoch.mode), orig.epoch.sendState) := by
          have h := orig.epoch.sendEvent; rwa [hOrigPort] at h
        have hCntMatch : orig.epoch.level = l_cnt ∧ orig.epoch.mode = .searching := by
          rw [hSendReq0] at hSendCnt
          injection hSendCnt with hPair; injection hPair with hAct _
          injection hAct with _ hPkt; injection hPkt with hL _ hM
          exact ⟨hL, hM⟩
        have hLevReqEq : orig.epoch.level = (r.stateAt orig.epoch.requestSend (.inl (W.target trace.parent))).level := by
          rw [hCntMatch.1, hLevCnt]
        have hSendReq : r.events.get? orig.epoch.requestSend =
            some (.send (W.reverse trace.parent) (.initiate orig.epoch.level orig.epoch.core .searching), orig.epoch.sendState) := by
          rwa [hCntMatch.2] at hSendReq0
        obtain ⟨c_req, hcreqLt, u_creq, hEvCreq, _, hCauseCreq⟩ :=
          sent_initiate_handler_cases_with_branch run hSendReq
        rw [W.source_reverse] at hEvCreq hCauseCreq
        have hLevJeq : (r.stateAt j (.inl i)).level = orig.epoch.level := by
          have hNoInstOrigJ : NoInstallation r i (orig.epoch.installation + 1) j := by
            intro k hk1 hk2
            by_cases hkLtS : k < s_rep1
            · have hEp := orig.epoch.stable
              rw [hOrigTgt, hOrigSentEq] at hEp
              exact hEp k hk1 hkLtS
            · exact hNoInstSrepJ k (by omega) hk2
          have hOrigInstEv : r.events.get? orig.epoch.installation = some (.internal i (), orig.epoch.installedState) := by
            have h := orig.epoch.installationEvent; rwa [hOrigTgt] at h
          have hOrigInstHead : (r.stateAt orig.epoch.installation (.inl i)).inbox =
              (trace.parent, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) :: orig.epoch.installationLabels.map Prod.snd := by
            have hEr := inbox_occurrences_erase W.toLinks run i orig.epoch.installation
            have hH := orig.epoch.installationHead; rw [hOrigTgt, hOrigRevPort] at hH
            rw [hH, List.map_cons] at hEr; exact hEr.symm
          have hPostOi : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by
            simp only [Path.stateAt, hOrigInstEv]
          have hLevOi1 : (r.stateAt (orig.epoch.installation + 1) (.inl i)).level = orig.epoch.level := by
            rw [hPostOi, service_head_effect run.2 hOrigInstEv hOrigInstHead]
            exact dispatch_initiate_sets_level _ _ _ _ _ _ _
          have hOrigInstLtS : orig.epoch.installation < s_rep1 := hOrigSentEq ▸ orig.epoch.beforeReport
          have hM2 := (metadata_preserved_without_installation run (by omega : orig.epoch.installation + 1 ≤ j) hNoInstOrigJ).2.1
          exact hM2.trans hLevOi1
        set l_new := (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level
        have hStrictPeer : (r.stateAt trace.peerInstall.installation (.inl (W.target trace.parent))).level < l_new := by
          have hH := (inbox_occurrences_erase W.toLinks run (W.target trace.parent) trace.peerInstall.installation).symm
          have hOcc := trace.peerInstall.installedHead
          rw [W.source_reverse] at hOcc
          rw [hOcc, List.map_cons] at hH
          exact strict_initiate_wave_strict_install run (hEarlier trace.peerInstall.installation (by omega)).wave hH
        have hLevJLtNew : (r.stateAt j (.inl i)).level < l_new := by
          have hMonY1 := hMono (W.target trace.parent) hReqLtA1.le (by omega : a_bh1 < a)
          have hMonY2 := hMono (W.target trace.parent) hPeerInstGt.le (by omega : trace.peerInstall.installation < a)
          omega
        have hSendPeer : r.events.get? trace.peerInstall.sentAt =
            some (.send trace.parent (.initiate l_new trace.peerInstall.core trace.peerInstall.mode), trace.peerInstall.sentState) := by
          have h := trace.peerInstall.sent
          rw [W.reverse_reverse, W.source_reverse] at h
          exact h
        have hPeerSentLtJ : trace.peerInstall.sentAt < j :=
          trace.peerInstall.sendBeforeInstallation.trans
            (trace.peerInstall.installedBeforeObservation.trans
              (trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison))
        obtain ⟨c_new, hcnewLt, u_cnew, hEvCnew, hWinCnew, hCauseCnew⟩ :=
          sent_initiate_handler_cases run hSendPeer
        rw [hSrc1] at hEvCnew hWinCnew hCauseCnew
        rcases hCauseCnew with ⟨hEqNew, _⟩ | ⟨tag_y, tl_cnew, hHeadCnew, _, hAbsOrAnnNew⟩
        · have hMonI := hMono i hPeerSentLtJ.le hjLt; omega
        · rcases hAbsOrAnnNew with ⟨_, hEqNew⟩ | ⟨hTagGe, hEqNew, _, _⟩
          · have hMonI := hMono i hPeerSentLtJ.le hjLt; omega
          · -- `announce` at `c_new`: `level(c_new, i) ≤ tag_y`, `l_new = level(trace.peerInstall.sentAt, i) + 1`,
            -- and `level(c_new, i) = level(trace.peerInstall.sentAt, i) = level(j, i) = level(orig.epoch.requestSend, y)`!
            have hWakeLevNew : (wake (W.incident i) W.weight {r.stateAt c_new (.inl i) with inbox := tl_cnew}).level =
                (r.stateAt c_new (.inl i)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_new i (sleeping_core_invariant.stateAt run c_new i hAsl))
            have hLevCnewEq : (r.stateAt trace.peerInstall.sentAt (.inl i)).level = (r.stateAt c_new (.inl i)).level := by
              have hNoInstCn : NoInstallation r i (c_new + 1) trace.peerInstall.sentAt := by
                intro k hk1 hk2 t q l f mode tl hEvK _
                have hStepK := run.2 k _ t hEvK
                have hLocalK : localStep W.toLinks i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
                  have hP := hStepK.2 (.inl i)
                  unfold Participates at hP; split at hP
                  · rename_i hAbs
                    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                  · exact hP
                have hInOut := hWinCnew k (by omega) hk2.le
                rw [hLocalK.2.2.2.2.1] at hInOut; cases hInOut
              have hPostCn : r.stateAt (c_new + 1) = u_cnew := by simp only [Path.stateAt, hEvCnew]
              have hLevCn1 : (r.stateAt (c_new + 1) (.inl i)).level = (r.stateAt c_new (.inl i)).level := by
                rw [hPostCn, service_head_effect run.2 hEvCnew hHeadCnew]
                simp only [dispatch, receiveConnect]
                split
                · split
                  · exact hWakeLevNew
                  · split <;> exact hWakeLevNew
                · split <;> exact hWakeLevNew
              have hMeta := (metadata_preserved_without_installation run (by omega : c_new + 1 ≤ trace.peerInstall.sentAt) hNoInstCn).2.1
              rw [hMeta, hLevCn1]
            have hMonI := hMono i hPeerSentLtJ.le hjLt
            have hTagGeReq : (r.stateAt orig.epoch.requestSend (.inl (W.target trace.parent))).level ≤ tag_y := by omega
            -- `y` sent `(W.reverse trace.parent, .connect tag_y)` at `s_cy < c_new`: contradicts `c_req` (`forward` or `absorb`)!
            obtain ⟨_, s_cy, hscyLt, u_cy, hSendCy, _, _⟩ :=
              inbox_connect_has_level_witness run (hHeadCnew ▸ List.mem_cons_self ..)
            rcases hCauseCreq with ⟨_, hBrCreq, _, _, _, hHeadCreq⟩ | ⟨_, tl_creq, hHeadCreq, _, hAbsOrAnnReq⟩
            · -- `forward` at `c_req`: `status(c_req, y) (W.reverse trace.parent) = .branch` and `level(c_req, y) < orig.epoch.level`!
              have hStrictCreq : (r.stateAt c_req (.inl (W.target trace.parent))).level < orig.epoch.level :=
                strict_initiate_wave_strict_install run (hEarlier c_req (by omega)).wave hHeadCreq
              -- `connect_tag_le_of_branch_at` inline: `stage < c_req` so `tag_y ≤ level(c_req, y) < orig.epoch.level`!
              obtain ⟨st_cy, hstLt, _, v_cy, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCy
              have hPostSt : r.stateAt (st_cy + 1) = v_cy := by simp only [Path.stateAt, hEvSt]
              have hInSt : (W.reverse trace.parent, Packet.connect tag_y) ∈ (v_cy (.inl (W.target trace.parent))).outbox := by
                have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).1
                rw [W.source_reverse] at h; exact hPostSt ▸ h
              have hNotBrSt : (r.stateAt st_cy (.inl (W.target trace.parent))).status (W.reverse trace.parent) ≠ .branch :=
                connect_generation_requires_unselected run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt
              have hStLtCreq : st_cy < c_req := by
                by_contra hGe
                exact hNotBrSt (branch_persists run.2 (by omega) hBrCreq)
              by_cases hLeCy : s_cy ≤ c_req
              · have hMonCy := hMono (W.target trace.parent) hLeCy (by omega : c_req < a)
                have hLevCy : (r.stateAt s_cy (.inl (W.target trace.parent))).level = tag_y := by
                  have h := (hWinSt s_cy hstLt (le_refl s_cy)).2.2.1; rwa [W.source_reverse] at h
                omega
              · have hLevCy : (r.stateAt c_req (.inl (W.target trace.parent))).level = tag_y := by
                  have h := (hWinSt c_req hStLtCreq (by omega)).2.2.1; rwa [W.source_reverse] at h
                omega
            · -- `absorb` at `c_req`: `c_req` was `absorb` on `W.reverse trace.parent`, so `level(c_req, y) = orig.epoch.level` and
              -- wait: `c_req` could have `status(c_req, y) (W.reverse trace.parent) = .branch` already, or `.basic`!
              -- Even simpler: if `c_req` had `status(c_req, y) (W.reverse trace.parent) = .basic`, then `st_cy < c_req` is impossible
              -- (since `s_cy` marks `.branch` at `st_cy + 1 ≤ c_req`), and `c_req < st_cy` is impossible (`c_req` marks `.branch` at `c_req + 1`),
              -- and `c_req = st_cy` is impossible (`receiveConnect` doesn't stage `Connect` when awake)!
              -- Wait: what if `status(c_req, y) (W.reverse trace.parent) = .branch` ALREADY at `c_req`?
              -- Then `c_req` is `absorb` with `tag_req < level(c_req, y)`, so `y` was ALREADY awake and `W.reverse trace.parent` was `.branch` at `c_req`!
              -- Wait: CAN `y` send `Connect(level(orig.epoch.requestSend, y))` on `W.reverse trace.parent` at `s_cy` AND ALSO `absorb` on `W.reverse trace.parent` at `c_req`?
              -- Check! If `st_cy < c_req` and `level(st_cy + 1, y) = tag_y ≥ orig.epoch.level = level(c_req, y)`,
              -- then `y` ALREADY sent `Connect(tag_y)` at `s_cy` on `W.reverse trace.parent` (marking `W.reverse trace.parent` `.branch` at `st_cy` via `followBest`!),
              -- and THEN `y` absorbed `i`'s `Connect(tag_i < level(c_req, y))` at `c_req`!
              -- WAIT: if `y` sent `Connect(tag_y)` at `st_cy < c_req` via `followBest` (`tag_y = level(c_req, y)`!),
              -- then `st_cy` was a `ChangeRootTrigger` at `y` with `NoInstallation r y (st_cy + 1) j_y1` (since `level(st_cy + 1, y) = tag_y = orig.epoch.level = level(j_y1, y)`!!)!
              -- THAT IMMEDIATELY CONTRADICTS `hIHNoDouble j_y1` (`st_cy < c_req < orig.epoch.requestSend < a_bh1 < j_y1 < j`)!!
              obtain ⟨st_cy, hstLt, act_st, v_cy, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSendCy
              have hPostSt : r.stateAt (st_cy + 1) = v_cy := by simp only [Path.stateAt, hEvSt]
              have hInSt : (W.reverse trace.parent, Packet.connect tag_y) ∈ (v_cy (.inl (W.target trace.parent))).outbox := by
                have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).1
                rw [W.source_reverse] at h; exact hPostSt ▸ h
              have hNotBrSt : (r.stateAt st_cy (.inl (W.target trace.parent))).status (W.reverse trace.parent) ≠ .branch :=
                connect_generation_requires_unselected run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt
              -- `c_req` marks `W.reverse trace.parent` `.branch` at `c_req + 1` (since `c_req` is `absorb` with `tag_req < level`),
              -- so `st_cy ≤ c_req`! And `st_cy ≠ c_req` because `c_req` is awake (`0 < level(c_req, y)`) and `receiveConnect` doesn't emit `Connect`!
              have hBrCreq1 : (r.stateAt (c_req + 1) (.inl (W.target trace.parent))).status (W.reverse trace.parent) = .branch := by
                have hPostCr : r.stateAt (c_req + 1) = u_creq := by simp only [Path.stateAt, hEvCreq]
                rw [hPostCr, service_head_effect run.2 hEvCreq hHeadCreq]
                simp only [dispatch, receiveConnect]
                rcases hAbsOrAnnReq with ⟨hLowR, _⟩ | ⟨_, hEqPlus, _, _⟩
                · rw [ite_eq_left hLowR]
                  split
                  · simp [select]
                  · split <;> simp [emit, select]
                · omega
              have hStLtCreq : st_cy < c_req := by
                by_contra hGe
                rcases eq_or_lt_of_le (show c_req ≤ st_cy by omega) with hEq | hGt
                · subst st_cy
                  rcases actual_connect_generation run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt with
                    ⟨hActInv, _⟩ | ⟨_, _, _, _, hHdSt, hCauseSt⟩
                  · rw [hEvCreq] at hEvSt; injection hEvSt with hPair; injection hPair with hA _
                    rw [hActInv] at hA; cases hA
                  · rw [hEvCreq] at hEvSt; injection hEvSt with hPair
                    rw [hHeadCreq] at hHdSt
                    cases hCauseSt with
                    | wakingConnect hW =>
                      have hZ : (r.stateAt c_req (.inl (W.target trace.parent))).level = 0 :=
                        coreless_level_invariant.stateAt run c_req (W.target trace.parent)
                          (sleeping_core_invariant.stateAt run c_req (W.target trace.parent) hW.1)
                      rcases hAbsOrAnnReq with ⟨hLowR, _⟩ | ⟨_, hEqPlus, _, _⟩
                      · have hWL : (wake (W.incident (W.target trace.parent)) W.weight {r.stateAt c_req (.inl (W.target trace.parent)) with inbox := tl_creq}).level =
                            (r.stateAt c_req (.inl (W.target trace.parent))).level :=
                          wake_keeps_level_of_sleep_zero (fun hA => coreless_level_invariant.stateAt run c_req (W.target trace.parent)
                            (sleeping_core_invariant.stateAt run c_req (W.target trace.parent) hA))
                        omega
                      · omega
                    | wakingTest _ => cases hHdSt
                    | changeRoot _ => cases hHdSt
                    | parentReport _ _ _ _ => cases hHdSt
                · exact hNotBrSt (branch_persists run.2 (by omega : c_req + 1 ≤ st_cy) hBrCreq1)
              have hLevSt1 : (r.stateAt (st_cy + 1) (.inl (W.target trace.parent))).level = tag_y := by
                have h := (hWinSt (st_cy + 1) (Nat.lt_succ_self st_cy) hstLt).2.2.1
                rwa [W.source_reverse] at h
              have hLevJy1 : (r.stateAt j_y1 (.inl (W.target trace.parent))).level = (r.stateAt a_bh1 (.inl (W.target trace.parent))).level :=
                (metadata_preserved_without_installation run habh1.le hNoInstY1).2.1
              have hNoInstStJy1 : NoInstallation r (W.target trace.parent) (st_cy + 1) j_y1 := by
                intro k hk1 hk2 t q l f mode tl hEvK hHdK
                have hStr := strict_initiate_wave_strict_install run (hEarlier k (by omega)).wave hHdK
                have hPostK : r.stateAt (k + 1) = t := by simp only [Path.stateAt, hEvK]
                have hLevK1 : (r.stateAt (k + 1) (.inl (W.target trace.parent))).level = l := by
                  rw [hPostK, service_head_effect run.2 hEvK hHdK]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                have hM1 := hMono (W.target trace.parent) hk1 (by omega : k < a)
                have hM2 := hMono (W.target trace.parent) (by omega : k + 1 ≤ j_y1) (by omega : j_y1 < a)
                have hM3 := hMono (W.target trace.parent) (by omega : st_cy + 1 ≤ orig.epoch.requestSend) (by omega : orig.epoch.requestSend < a)
                have hM4 := hMono (W.target trace.parent) (by omega : orig.epoch.requestSend ≤ a_bh1) (by omega : a_bh1 < a)
                have hM5 := hMono (W.target trace.parent) hPeerInstGt.le (by omega : trace.peerInstall.installation < a)
                omega
              have hPosTag : 0 < tag_y := by
                rcases hAbsOrAnnReq with ⟨hLowR, _⟩ | ⟨_, hEqPlus, _, _⟩
                · have hWL : (wake (W.incident (W.target trace.parent)) W.weight {r.stateAt c_req (.inl (W.target trace.parent)) with inbox := tl_creq}).level =
                      (r.stateAt c_req (.inl (W.target trace.parent))).level :=
                    wake_keeps_level_of_sleep_zero (fun hA => coreless_level_invariant.stateAt run c_req (W.target trace.parent)
                      (sleeping_core_invariant.stateAt run c_req (W.target trace.parent) hA))
                  have hM := hMono (W.target trace.parent) (by omega : c_req ≤ orig.epoch.requestSend) (by omega : orig.epoch.requestSend < a)
                  omega
                · omega
              have hAwakeSt : (r.stateAt st_cy (.inl (W.target trace.parent))).phase ≠ .asleep := by
                intro hAsl
                rcases actual_connect_generation run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt with
                  ⟨_, hW⟩ | ⟨_, _, _, _, _, hCauseSt⟩
                · have hE := hW.2.2; omega
                · cases hCauseSt with
                  | wakingConnect hW => have hE := hW.2.2; omega
                  | wakingTest hW => have hE := hW.2.2; omega
                  | changeRoot hF =>
                    have hQ := sleeping_quiet_at run st_cy (W.target trace.parent) hAsl
                    rw [hQ.2.1] at hF; cases hF.1
                  | parentReport hF _ _ _ =>
                    have hQ := sleeping_quiet_at run st_cy (W.target trace.parent) hAsl
                    rw [hQ.2.1] at hF; cases hF.1
              rcases actual_connect_generation run hEvSt (by rwa [W.source_reverse] at hAbsSt) hInSt with
                ⟨_, hW⟩ | ⟨p_st, pkt_st, tl_st, hActSt, hHdSt, hCauseSt⟩
              · exact (hAwakeSt hW.1).elim
              · have hEvSt' : r.events.get? st_cy = some (.internal (W.target trace.parent) (), v_cy) := hActSt ▸ hEvSt
                cases hCauseSt with
                | wakingConnect hW => exact (hAwakeSt hW.1).elim
                | wakingTest hW => exact (hAwakeSt hW.1).elim
                | changeRoot _ =>
                  exact hIHNoDouble j_y1 (by omega) (W.target trace.parent) st_cy v_cy p_st .changeRoot tl_st
                    u_y1 p_y1 m_y1 tl_y1 (by omega) hNoInstStJy1 hEvSt' hHdSt (Or.inl rfl) hEvY1 hHeadY1 hTrigY1
                | parentReport _ hP hPh hImp =>
                  exact hIHNoDouble j_y1 (by omega) (W.target trace.parent) st_cy v_cy p_st (.report _) tl_st
                    u_y1 p_y1 m_y1 tl_y1 (by omega) hNoInstStJy1 hEvSt' hHdSt (Or.inr ⟨_, rfl, hP, hPh, hImp⟩) hEvY1 hHeadY1 hTrigY1
  · -- `j1` is `WinningParentReportAt` on `p1`!
    have hWin1 : WinningParentReportAt r i j1 := ⟨p1, v1, u1, tail1, hEv1, hHead1, hPar1, hNS1, hImp1⟩
    rcases hTrig2 with rfl | ⟨v2, rfl, hPar2, hNS2, hImp2⟩
    · -- Case (W, CR): `j1` is `WinningParentReportAt` on `p1`, `j` is `.changeRoot` on `p2`!
      obtain ⟨hPar2, orig_cr2, hWire2, hPkt2, s_rep2, d_rep2, a_bh2, j_y2, u_rep2, u_drep2, u_a2, u_y2,
        v_2, tl_a2, lbl_a2, p_y2, m_y2, tl_y2, hsrep2, hdrep2, habh2, hjy2, hscr2,
        hNoInstS2, hNoInstY2, hSendRep2, hRecvRep2, hMatchRep2, hEvA2, hOccA2, hHeadA2, hNotParA2,
        hEvY2, hHeadY2, hTrigY2, hWinCR2⟩ := hFromParent j (le_refl j) i p2 u2 tail2 hEv2 hHead2
      have hp21 : p2 = p1 := Option.some.inj (hPar2.symm.trans (hParPres.trans hPar1))
      subst p2
      have hSrc1 : W.source p1 = i := (inbox_packet_has_receive run j1 (hHead1 ▸ List.mem_cons_self ..)).1
      obtain ⟨trace⟩ := hWin1.has_comparison_report_trace run
      have hTracePar : trace.parent = p1 := by
        have hObs := trace.observedParent; rw [trace.owner] at hObs
        exact Option.some.inj (hObs.symm.trans hPar1)
      by_cases hPeerLt : trace.peerSend < a_bh2
      · exact winning_peer_report_not_before_child_debit run hjLt (by omega)
          hEarlier hSrc1 (hFreshPeer j1 h12.le) hNoInst
          hEvA2 hHeadA2 hNotParA2 ⟨trace, hTracePar, hPeerLt⟩
      · -- `a_bh2 ≤ trace.peerSend`: `y.parent ≠ some (W.reverse p1)` on `[a_bh2, orig_cr2.sentAt]` while `y.parent = some (W.reverse p1)` at `trace.peerSend`,
        -- forcing `orig_cr2.sentAt < trace.peerSend`, so by FIFO `orig_cr2.receivedAt < trace.peerDelivery < j1 < j`!
        -- `earlier_delivery_serviced_before_later_head` pops `.changeRoot` at `pop < j1`, contradicting `orig_cr2.head` at `j`!
        have hParPeer : (r.stateAt trace.peerSend (.inl (W.target p1))).parent = some (W.reverse p1) := by
          have hSnap := (sent_report_has_ready_minimum run trace.peerSent).2.2.2.2
          rwa [hTracePar, W.source_reverse] at hSnap
        have hNoInstA2Scr : NoInstallation r (W.target p1) a_bh2 orig_cr2.sentAt := by
          intro k hk1 hk2 t q l f mode tl hEvK hHdK
          by_cases hkLtY : k < j_y2
          · exact hNoInstY2 k hk1 hkLtY t q l f mode tl hEvK hHdK
          · by_cases hkEqY : k = j_y2
            · subst k; rw [hEvY2] at hEvK; injection hEvK with _
              rw [hHeadY2] at hHdK
              rcases hTrigY2 with rfl | ⟨_, rfl, _, _, _⟩ <;> cases hHdK
            · have hStepK := run.2 k _ t hEvK
              have hLocalK : localStep W.toLinks (W.target p1) (r.stateAt k (.inl (W.target p1)))
                  (.internal (W.target p1) ()) (t (.inl (W.target p1))) := by
                have hP := hStepK.2 (.inl (W.target p1))
                unfold Participates at hP; split at hP
                · rename_i hAbs
                  simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                · exact hP
              have hInOut := hWinCR2 k (by omega) hk2.le
              rw [hLocalK.2.2.2.2.1] at hInOut; cases hInOut
        have hScrLtPeer : orig_cr2.sentAt < trace.peerSend := by
          by_contra hGe
          have hMeta := (metadata_preserved_without_installation run (by omega : a_bh2 ≤ trace.peerSend)
            (fun k hk1 hk2 => hNoInstA2Scr k hk1 (by omega))).2.2
          exact hNotParA2 (hMeta.symm.trans hParPeer)
        have hSentCR2 : r.events.get? orig_cr2.sentAt = some (.send (W.reverse p1) .changeRoot, orig_cr2.sendState) := by
          have h := orig_cr2.sent; rwa [hWire2, hPkt2] at h
        have hOrdPeer : WireOccurrenceMatch r (W.reverse p1) trace.peerSend trace.peerDelivery :=
          hTracePar ▸ trace.ordinal
        have hOrdCR2 : WireOccurrenceMatch r (W.reverse p1) orig_cr2.sentAt orig_cr2.receivedAt :=
          hWire2 ▸ orig_cr2.ordinal
        have hDelLt : orig_cr2.receivedAt < trace.peerDelivery :=
          wire_occurrence_receive_lt_of_send_lt hScrLtPeer hSentCR2 hOrdCR2 hOrdPeer
        have hRecvCR2 : r.events.get? orig_cr2.receivedAt = some (.receive (W.reverse p1) .changeRoot, orig_cr2.receiveState) := by
          have h := orig_cr2.received; rwa [hWire2, hPkt2] at h
        have hRecvPeer : r.events.get? trace.peerDelivery = some (.receive (W.reverse p1) (.report trace.value), trace.peerDeliveryState) :=
          hTracePar ▸ trace.peerDelivered
        have hTgtRev : W.target (W.reverse p1) = i := (W.target_reverse p1).trans hSrc1
        obtain ⟨rest_tr, hOccTr⟩ := trace.labeled
        rw [trace.owner, hTracePar] at hOccTr
        have hLblTr : inboxDeliveryLabels W.toLinks r i j1 = trace.peerDelivery :: rest_tr.map Prod.fst := by
          simp [inboxDeliveryLabels, hOccTr]
        obtain ⟨pop, _, hPopLt, u_pop, rest_pop, hEvPop, hLblPop⟩ :=
          earlier_delivery_serviced_before_later_head W.toLinks hRecvCR2 hRecvPeer hTgtRev hTgtRev
            hDelLt trace.deliveryBeforeComparison hLblTr
        cases hOccPop : inboxOccurrences W.toLinks r i pop with
        | nil => simp [inboxDeliveryLabels, hOccPop] at hLblPop
        | cons entry occ_tl =>
          obtain ⟨lbl_p, q_p, pkt_p⟩ := entry
          have hLblEq : lbl_p = orig_cr2.receivedAt := by
            rw [inboxDeliveryLabels, hOccPop, List.map_cons] at hLblPop
            exact (List.cons.inj hLblPop).1
          subst hLblEq
          have hMemPop : (orig_cr2.receivedAt, q_p, pkt_p) ∈ inboxOccurrences W.toLinks r i pop := by
            simp [hOccPop]
          obtain ⟨_, u_chk, hEvChk, _⟩ := inbox_occurrence_label_is_delivery W.toLinks hMemPop
          rw [hRecvCR2] at hEvChk; injection hEvChk with hPair; injection hPair with hAct _
          injection hAct with _ hPktEq; subst hPktEq
          have hInbPop : (r.stateAt pop (.inl i)).inbox = (q_p, .changeRoot) :: occ_tl.map Prod.snd := by
            have hEr := inbox_occurrences_erase W.toLinks run i pop
            rw [hOccPop, List.map_cons] at hEr; exact hEr.symm
          have hPoppedPop : (u_pop (.inl i)).inbox = occ_tl.map Prod.snd := by
            rw [service_head_effect run.2 hEvPop hInbPop]
            simp only [dispatch]; unfold followBest; split; · rfl
            · split <;> rfl
          have hGone := consumed_head_label_cannot_recur hEvPop hOccPop hPoppedPop (hPopLt.trans h12)
          have hInJ : orig_cr2.receivedAt ∈ inboxDeliveryLabels W.toLinks r i j := by
            have h := orig_cr2.head; rw [hWire2, hTgtRev] at h
            simp [inboxDeliveryLabels, h]
          exact hGone hInJ
    · -- Case (W, W): killed in 1 line by the preceding GHS lemma (`wave_boundary_no_double_winning_parent_report`)!
      exact wave_boundary_no_double_winning_parent_report run distinct onePort h12 hjLt hEarlier forestA
        hNoInst hWin1 ⟨p2, v2, u2, tail2, hEv2, hHead2, hPar2, hNS2, hImp2⟩


end DistributedAlgorithms.GHS.Protocol

