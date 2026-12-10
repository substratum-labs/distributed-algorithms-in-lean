import DistributedAlgorithms.IOA.AsyncGHSReadyAcceptOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem live_of_forward_test_local {s : Config Node Port} {e : Port}
    (counts : ProbeMessageInvariant W.toLinks s)
    (unrejected : (s (.inl (W.source e))).status e ≠ .rejected)
    (positive : 0 < countOn W.toLinks s e testPacket) :
    (s (.inl (W.source e))).testing = some e := by
  by_contra missing
  have count := counts e
  unfold probeMessages at count
  rw [ite_eq_right unrejected, ite_eq_right missing] at count
  omega

private theorem rejected_between_of_rejected_endpoints
    (run : r.IsExecution (network W.toLinks)) {i p k m n}
    (km : k ≤ m) (mn : m ≤ n)
    (atK : (r.stateAt k (.inl i)).status p = .rejected)
    (atN : (r.stateAt n (.inl i)).status p = .rejected) :
    (r.stateAt m (.inl i)).status p = .rejected := by
  have nonbasic : (r.stateAt m (.inl i)).status p ≠ .basic :=
    nonbasic_persists run.2 km (by rw [atK]; decide)
  cases h : (r.stateAt m (.inl i)).status p with
  | basic => exact (nonbasic h).elim
  | rejected => rfl
  | branch =>
    have stillBranch : HasBranch (r.stateAt n) i p := branch_persists run.2 mn h
    unfold HasBranch at stillBranch
    rw [atN] at stillBranch
    cases stillBranch

private theorem test_pending_on_interval
    (run : r.IsExecution (network W.toLinks)) {j}
    (occ : ReadyTestOccurrence W.toLinks r j) {h}
    (after : occ.sentAt ≤ h) (before : h ≤ j) :
    0 < countOn W.toLinks (r.stateAt h) occ.wire testPacket := by
  refine List.countP_pos_iff.mpr ⟨.test occ.level occ.core, ?_, rfl⟩
  rcases eq_or_lt_of_le after with rfl | lt
  · have inOut := sent_packet_in_outbox run occ.sent
    unfold pendingOn
    exact List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨(occ.wire, .test occ.level occ.core), inOut, by simp⟩)
  · rcases occ.pending_until_service run lt before with inWire | inInbox
    · unfold pendingOn
      exact List.mem_append_left _ (List.mem_append_right _ inWire)
    · unfold pendingOn
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨(W.reverse occ.wire, .test occ.level occ.core), inInbox, by simp⟩))

/-- In the foreign ready-`Test` probe-count failure case, one endpoint changed
core via a `SettledProbeCoreEntry` while keeping its probe slot live, yielding a
connected `SettledAbsorption` strictly before `n`. -/
theorem foreign_ready_probe_failure_has_completed_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (foreign : f ≠ (r.stateAt n (.inl i)).core)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ k < n, ∃ node core, ∃ entry : SettledProbeCoreEntry W.toLinks r node k core, ∃ root stage,
      (node = i ∨ node = W.target p) ∧ stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) node := by
  obtain ⟨owner, localSlot, _, _, _, _, _, _, _, _, _, _, foreignCase | matching⟩ :=
    ready_test_failure_has_rejection_or_old_accept run distinct event head awake ready counts linked failure
  · obtain ⟨_, peerRejN, _, _, j, _, jn, w, l', f', rest, service, peerRejAfterJ, testHead, _,
      ⟨readyBack, matchCore⟩, _, _, _, _, _, _, _, _, _, _⟩ := foreignCase
    let q := W.reverse p
    have peer : W.source q = W.target p := W.source_reverse p
    have back : W.reverse q = p := W.reverse_reverse p
    have testReceiver : W.target q = i := (W.target_reverse p).trans owner
    obtain ⟨d, dn, labels, v, labeled, received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨a, ad, u, sent, ordinal⟩ := receive_has_wire_occurrence run received
    obtain ⟨c, cj, backLabels, y, backLabeled, receivedBack⟩ :=
      inbox_head_occurrence_has_delivery W.toLinks run testHead
    rw [back] at receivedBack
    obtain ⟨b, bc, x, sentBack, backOrdinal⟩ := receive_has_wire_occurrence run receivedBack
    have firstTail := (inbox_occurrences_erase W.toLinks run i n).trans head
    rw [labeled, List.map_cons] at firstTail
    have firstTail := (List.cons.inj firstTail).2
    have initialReady : l ≤ (wake (W.incident i) W.weight
        {r.stateAt n (.inl i) with inbox := tail}).level := by
      simpa only [wake, ite_eq_right awake] using ready
    let first : ReadyTestOccurrence W.toLinks r n :=
      ⟨q, l, f, a, d, u, v, t, labels, sent, received, by rwa [testReceiver],
        by rwa [back, testReceiver], by rwa [testReceiver, firstTail], ordinal⟩
    have secondTail := (inbox_occurrences_erase W.toLinks run (W.target p) j).trans testHead
    rw [backLabeled, List.map_cons] at secondTail
    have secondTail := (List.cons.inj secondTail).2
    let second : ReadyTestOccurrence W.toLinks r j :=
      ⟨p, l', f', b, c, x, y, w, backLabels, sentBack, receivedBack,
        service, backLabeled, by rwa [secondTail], backOrdinal⟩
    have aj : a < j := by
      by_contra notLt
      have ja : j ≤ a := Nat.le_of_not_gt notLt
      rcases eq_or_lt_of_le ja with rfl | lt
      · exact (by cases (service.symm.trans sent) : False)
      · have rejA : (r.stateAt a (.inl (W.target p))).status q = .rejected :=
          rejected_between_of_rejected_endpoints run lt (ad.trans dn).le peerRejAfterJ peerRejN
        have basicA := sent_test_uses_basic run sent
        rw [peer] at basicA
        exact Status.noConfusion (rejA.symm.trans basicA)
    have localUnrej (h : Nat) (hn : h ≤ n) : (r.stateAt h (.inl i)).status p ≠ .rejected := by
      intro rej
      have cleared : (r.stateAt h (.inl i)).testing ≠ some p := by
        intro eq
        exact (active_port_unrejected_invariant.stateAt run h i p eq) rej
      have stays := nonbasic_cleared_test_slot_stays_cleared run hn (by rw [rej]; decide) cleared
      exact stays localSlot
    have localLive (h : Nat) (bh : b ≤ h) (hn : h < n) :
        (r.stateAt h (.inl i)).testing = some p := by
      by_cases early : h ≤ j
      · have pos : 0 < countOn W.toLinks (r.stateAt h) p testPacket :=
          test_pending_on_interval run second bh early
        have live := live_of_forward_test_local (counts h hn.le)
          (by rw [owner]; exact localUnrej h hn.le) pos
        rwa [owner] at live
      · have jh : j + 1 ≤ h := Nat.lt_of_not_ge early
        have rejH : (r.stateAt h (.inl (W.target p))).status q = .rejected :=
          rejected_between_of_rejected_endpoints run jh hn.le peerRejAfterJ peerRejN
        have posQ : 0 < countOn W.toLinks (r.stateAt h) (W.reverse p) testPacket :=
          test_pending_on_interval run first (aj.trans jh).le hn.le
        by_contra missing
        have count := counts h hn.le p
        unfold probeMessages at count
        rw [owner, ite_eq_right missing, ite_eq_left rejH] at count
        omega
    have peerUnrejAt (h : Nat) (ah : a ≤ h) (bh : b ≤ h) (hj : h < j) :
        (r.stateAt h (.inl (W.target p))).status q ≠ .rejected := by
      intro rejH
      have posP : 0 < countOn W.toLinks (r.stateAt h) p testPacket :=
        test_pending_on_interval run second bh hj.le
      have posQ : 0 < countOn W.toLinks (r.stateAt h) (W.reverse p) testPacket :=
        test_pending_on_interval run first ah (hj.trans jn).le
      have count := counts h (hj.trans jn).le p
      unfold probeMessages at count
      rw [owner, ite_eq_right (localUnrej h (hj.trans jn).le), ite_eq_left rejH] at count
      split at count <;> omega
    have peerUnrej (h : Nat) (ah : a ≤ h) (hj : h < j) :
        (r.stateAt h (.inl (W.target p))).status q ≠ .rejected := by
      by_cases bh : b ≤ h
      · exact peerUnrejAt h ah bh hj
      · intro rejH
        have hb : h ≤ b := Nat.le_of_not_ge bh
        have rejB : (r.stateAt b (.inl (W.target p))).status q = .rejected :=
          rejected_between_of_rejected_endpoints run hb (bc.trans (cj.trans jn)).le rejH peerRejN
        exact peerUnrejAt b (ah.trans hb) le_rfl (bc.trans cj) rejB
    have peerLive (h : Nat) (ah : a ≤ h) (hj : h < j) :
        (r.stateAt h (.inl (W.target p))).testing = some q := by
      have posQ : 0 < countOn W.toLinks (r.stateAt h) q testPacket :=
        test_pending_on_interval run first ah (hj.trans jn).le
      have live := live_of_forward_test_local (counts h (hj.trans jn).le)
        (by rw [peer]; exact peerUnrej h ah hj) posQ
      rwa [peer] at live
    have matchCoreRaw : f' = (r.stateAt j (.inl (W.target p))).core := by
      have wakesWithCore : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j (.inl (W.target p)) with inbox := rest}).core =
            (r.stateAt j (.inl (W.target p))).core := by
        unfold wake
        split
        · split <;> rfl
        · rfl
      rwa [wakesWithCore] at matchCore
    by_cases sameF : f' = f
    · have atBackSend := (sent_test_has_current_metadata run sentBack).2
      rw [owner] at atBackSend
      have presentB : (r.stateAt b (.inl i)).core ≠ none :=
        atBackSend ▸ sent_test_has_name run b _ _ _ _ sentBack
      have presentN := core_present_persists run (bc.trans (cj.trans jn)).le presentB
      cases obs : (r.stateAt n (.inl i)).core with
      | none => exact (presentN obs).elim
      | some core =>
        have beforeCore : (r.stateAt b (.inl i)).core ≠ some core := by
          rw [atBackSend, sameF, ← obs]
          exact foreign
        obtain ⟨k, bk, kn, ⟨entry⟩⟩ := live_probe_core_entry_has_settled_wave run
          (bc.trans (cj.trans jn)).le owner counts localLive beforeCore obs
        obtain ⟨root, stage, early, origin, path⟩ :=
          entry.has_connected_absorption run (fun m mk => linked m (mk.trans kn))
        exact ⟨k, kn, i, core, entry, root, stage, Or.inl rfl, early, origin, path⟩
    · have atSend := (sent_test_has_current_metadata run sent).2
      rw [peer] at atSend
      have presentJ : (r.stateAt j (.inl (W.target p))).core ≠ none := by
        rw [← matchCoreRaw]
        exact sent_test_has_name run b _ _ _ _ sentBack
      cases obs : (r.stateAt j (.inl (W.target p))).core with
      | none => exact (presentJ obs).elim
      | some core =>
        have beforeCore : (r.stateAt a (.inl (W.target p))).core ≠ some core := by
          rw [atSend, ← obs, ← matchCoreRaw]
          exact Ne.symm sameF
        obtain ⟨k, ak, kj, ⟨entry⟩⟩ := live_probe_core_entry_has_settled_wave run aj.le peer
          (fun m mj => counts m (mj.trans jn.le)) peerLive beforeCore obs
        have kn : k < n := kj.trans jn
        obtain ⟨root, stage, early, origin, path⟩ :=
          entry.has_connected_absorption run (fun m mk => linked m (mk.trans kn))
        exact ⟨k, kn, W.target p, core, entry, root, stage, Or.inr rfl, early, origin, path⟩
  · exact (foreign matching.1).elim

/-- Any ready-`Test` probe-count failure (whether foreign or matching-core)
reduces unconditionally to a connected `SettledAbsorption` strictly before `n`. -/
theorem ready_probe_failure_has_completed_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ k < n, ∃ node core, ∃ entry : SettledProbeCoreEntry W.toLinks r node k core, ∃ root stage,
      (node = i ∨ node = W.target p) ∧ stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) node := by
  by_cases same : f = (r.stateAt n (.inl i)).core
  · exact matching_ready_probe_failure_has_completed_absorption run distinct event head awake ready
      same counts linked failure
  · exact foreign_ready_probe_failure_has_completed_absorption run distinct event head awake ready
      same counts linked failure


end DistributedAlgorithms.GHS.Protocol

