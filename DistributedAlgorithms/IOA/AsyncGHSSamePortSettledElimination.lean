import DistributedAlgorithms.IOA.AsyncGHSSettledWaveSenderQuiet
import DistributedAlgorithms.IOA.AsyncGHSReportBalance
import DistributedAlgorithms.IOA.AsyncGHSFirstLevelDrop
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ b < a, ExtendedBoundaryCertificate W r b`, if a process `i`
has `(p, .initiate l f .settled)` at the head of its inbox at `a` while still
in its latest `.searching` epoch `s_i < a` that arrived on the SAME port `p_s = p`, then:
1. The physical `.searching` send `k_s < d_s < s_i` on `W.reverse p` CANNOT be
   a `CountedSearchSend` (because `W.target p` is already quiet with
   `reportsDue = 0` at the `.settled` staging step `b_a > k_s`, so
   `counted_request_has_debit_at_zero` would force `i` to have sent a `.report`
   at `sentAt ∈ (s_i, b_a)`, setting `phase = .settled` during `(s_i, a]`).
2. Hence `k_s` MUST come from a `CoreAnnouncementAt W.toLinks r (W.reverse p) j_s l_s`
   (`j_s < k_s < b_a < k_a < a`), and the `.settled` staging handler at `b_a`
   cannot be a `SettledAbsorption` on `W.reverse p` (by `completed_connect_index_unique`
   with `j_s`), so `b_a` MUST be a `.settled` relay on some port `q_a ≠ W.reverse p`
   while `W.target p` is quiet (`testing = none ∧ reportsDue = 0`). -/
theorem nonquiet_settled_same_port_forces_core_announcement_and_relay
    (run : r.IsExecution (network W.toLinks))
    {a i p l f tail s_i t_s l_s f_s tail_s}
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (headA : (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (hsLtA : s_i < a)
    (evS : r.events.get? s_i = some (.internal i (), t_s))
    (headS : (r.stateAt s_i (.inl i)).inbox = (p, .initiate l_s f_s .searching) :: tail_s)
    (hSearch : ∀ h, s_i < h → h ≤ a → (r.stateAt h (.inl i)).phase = .searching) :
    ∃ j_s k_s b_a k_a u_a q_a tail_a,
      j_s < k_s ∧ k_s < b_a ∧ b_a < k_a ∧ k_a < a ∧
      CoreAnnouncementAt W.toLinks r (W.reverse p) j_s l_s ∧
      q_a ≠ W.reverse p ∧
      r.events.get? b_a = some (.internal (W.target p) (), u_a) ∧
      (r.stateAt b_a (.inl (W.target p))).inbox = (q_a, .initiate l f .settled) :: tail_a ∧
      (r.stateAt b_a (.inl (W.target p))).testing = none ∧
      (r.stateAt b_a (.inl (W.target p))).reportsDue = 0 := by
  have hpSrc : W.source p = i :=
    (inbox_packet_has_receive run a (headA ▸ List.mem_cons_self ..)).1
  have hTgtRev : W.target (W.reverse p) = i := (W.target_reverse p).trans hpSrc
  -- Exact head delivery and wire sends for `s_i` and `a`
  obtain ⟨d_s, hdsLtS, labels_s, v_ds, hOccS, hRecvS⟩ :=
    inbox_head_occurrence_has_delivery W.toLinks run headS
  obtain ⟨k_s, hksLtDs, u_ks, hSentS, hOrdS⟩ := receive_has_wire_occurrence run hRecvS
  obtain ⟨d_a, hdaLtA, labels_a, v_da, hOccA, hRecvA⟩ :=
    inbox_head_occurrence_has_delivery W.toLinks run headA
  obtain ⟨k_a, hkaLtDa, u_ka, hSentA, hOrdA⟩ := receive_has_wire_occurrence run hRecvA
  have hkaLtA : k_a < a := hkaLtDa.trans hdaLtA
  have hdsLtDa : d_s < d_a :=
    ordered_installations_have_ordered_deliveries run hsLtA evS hOccS hOccA hRecvS hTgtRev
  have hksLtKa : k_s < k_a :=
    wire_occurrence_send_lt_of_receive_lt hdsLtDa hRecvS hOrdS hOrdA
  -- earlier GHS: staging `b_a < k_a` of `hSentA` has quiet sender `W.target p` and `k_s < b_a`
  obtain ⟨b_a, hbaLtKa, u_a, evBA, hWin, hTestBA, hDueBA, hEarlierSend⟩ :=
    settled_send_staging_sender_quiet run hEarlier hkaLtA hSentA
  rw [W.source_reverse] at evBA hWin hTestBA hDueBA
  have hksLtBA : k_s < b_a := hEarlierSend k_s l_s f_s .searching u_ks hksLtKa hSentS
  have hbaLtA : b_a < a := hbaLtKa.trans hkaLtA
  -- Case split on `k_s`: same-level `CountedSearchSend` vs successor `CoreAnnouncementAt`
  rcases sent_initiate_has_sender_level_or_successor run hSentS with hSameLev | hSuccLev
  · -- `CountedSearchSend` arm: refuted via `counted_request_has_debit_at_zero`
    have hCounted : CountedSearchSend (G := W.toLinks) r (W.target p) k_s :=
      ⟨W.reverse p, l_s, f_s, u_ks, hSentS, W.source_reverse p, by rwa [W.source_reverse] at hSameLev⟩
    obtain ⟨j, hjLtBA, origin, hReqEq⟩ :=
      counted_request_has_debit_at_zero run
        (fun k hk => (hEarlier k (hk.trans hbaLtA)).boundary.counts)
        (fun actor k hk => (hEarlier k (hk.trans hbaLtA)).boundary.origins actor)
        hDueBA hCounted hksLtBA
    -- Match `origin.epoch.sendEvent` to `hSentS`
    have hSendEq := origin.epoch.sendEvent
    rw [hReqEq] at hSendEq
    have hEqSend := Option.some.inj (hSendEq.symm.trans hSentS)
    have hActEq := congrArg Prod.fst hEqSend
    obtain ⟨hPortEq, hPktEq⟩ := PointToPoint.Action.send.inj hActEq
    obtain ⟨hLevEq, hCoreEq, hModeEq⟩ := Packet.initiate.inj hPktEq
    -- Match `origin.epoch.installation` to `s_i` via `request_send_has_unique_installation`
    have hInstEq : origin.epoch.installation = s_i := by
      have hDel1 := origin.epoch.deliveryEvent
      have hOrd1 := origin.epoch.matchOrdinal
      have hHand1 := origin.epoch.installationEvent
      have hHead1 := origin.epoch.installationHead
      rw [hPortEq, hLevEq, hCoreEq, hModeEq] at hDel1 hHead1
      rw [hPortEq, hReqEq] at hOrd1
      rw [hPortEq] at hHand1
      exact request_send_has_unique_installation run hDel1 hRecvS hOrd1 hOrdS
        hHand1 (by rwa [hTgtRev]) hHead1 (by rwa [hTgtRev, W.reverse_reverse])
    have hsLtRep : s_i < origin.debit.sentAt := hInstEq ▸ origin.epoch.beforeReport
    have hRepLtA : origin.debit.sentAt < a :=
      (origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService).trans (hjLtBA.trans hbaLtA)
    have hRepSend := origin.debit.sendEvent
    rw [hPortEq, W.reverse_reverse] at hRepSend
    have hSettledAtRep : (r.stateAt origin.debit.sentAt (.inl i)).phase = .settled := by
      have hSnap := (sent_report_has_ready_minimum run hRepSend).2.2.2.1
      rwa [hpSrc] at hSnap
    have hSearchAtRep := hSearch origin.debit.sentAt hsLtRep hRepLtA.le
    rw [hSettledAtRep] at hSearchAtRep
    cases hSearchAtRep
  · -- Successor arm: `CoreAnnouncementAt` at `j_s < k_s`
    obtain ⟨j_s, hjsLtKs, hAnn⟩ := successor_initiate_send_has_actual_announcement run hSentS hSuccLev
    -- Now `b_a` cannot be a `CompletedConnect` on `W.reverse p` (unique with `hAnn` at `j_s < k_s < b_a`)
    obtain ⟨b_a', hba'LtKa, u_a', evBA', hWin', hCasesBA'⟩ := sent_initiate_handler_cases run hSentA
    rw [W.source_reverse] at evBA' hWin' hCasesBA'
    have hbaEq : b_a' = b_a := by
      have hOutEmptyAt : ∀ {k u'}, r.events.get? k = some (.internal (W.target p) (), u') →
          (r.stateAt k (.inl (W.target p))).outbox = [] := by
        intro k u' ev
        have hPart : Participates (process W.toLinks (W.target p))
            (r.stateAt k (.inl (W.target p))) (.internal (W.target p) ()) (u' (.inl (W.target p))) :=
          (run.2 k _ u' ev).2 (.inl (W.target p))
        have hStep : localStep W.toLinks (W.target p)
            (r.stateAt k (.inl (W.target p))) (.internal (W.target p) ()) (u' (.inl (W.target p))) := by
          simpa [Participates, process, PointToPoint.role, PointToPoint.control] using hPart
        exact hStep.2.2.2.2.1
      rcases lt_trichotomy b_a' b_a with hLt | hEq | hGt
      · have hMem := hWin' b_a hLt hbaLtKa.le
        rw [hOutEmptyAt evBA] at hMem
        exact (List.not_mem_nil hMem).elim
      · exact hEq
      · have hMem := hWin b_a' hGt hba'LtKa.le
        rw [hOutEmptyAt evBA'] at hMem
        exact (List.not_mem_nil hMem).elim
    subst hbaEq
    rcases hCasesBA' with ⟨_, q_a, tail_a, hNeQa, hHeadBA⟩ | ⟨tag_a, tail_a, hHeadBA, hCompBA, _⟩
    · exact ⟨j_s, k_s, b_a', k_a, u_a, q_a, tail_a, hjsLtKs, hksLtBA, hbaLtKa, hkaLtA,
        hAnn, hNeQa, evBA, hHeadBA, hTestBA, hDueBA⟩
    · obtain ⟨tag_s, tail_s', u_js, evJS, headJS, hMarkedJS, _, _⟩ := hAnn
      rw [W.source_reverse] at evJS headJS hMarkedJS
      have hEqJS := completed_connect_index_unique run evJS headJS (Or.inr hMarkedJS) evBA hHeadBA hCompBA
      omega


end DistributedAlgorithms.GHS.Protocol

