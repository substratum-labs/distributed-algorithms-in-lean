import DistributedAlgorithms.IOA.AsyncGHSConnectProbeSafety
import DistributedAlgorithms.IOA.AsyncGHSAcceptConnectivity
import DistributedAlgorithms.IOA.AsyncGHSBestBasic
import DistributedAlgorithms.IOA.AsyncGHSDeferredConnectMarks

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem live_of_forward_test {s : Config Node Port} {e : Port}
    (counts : ProbeMessageInvariant W.toLinks s)
    (unrejected : (s (.inl (W.source e))).status e ≠ .rejected)
    (positive : 0 < countOn W.toLinks s e testPacket) :
    (s (.inl (W.source e))).testing = some e := by
  by_contra missing
  have count := counts e
  unfold probeMessages at count
  rw [ite_eq_right unrejected, ite_eq_right missing] at count
  omega

/-- Every failing ready Test retains its actual wire occurrence and a live
slot at the receiver. A foreign Test was on a Rejected sender port and took
the entire old slot count as an implicit reply. The sender's rejection
was caused by a crossed ready Test while the failing Test was pending.
One endpoint changed core through a real installation after sending its
Test. A matching-core Test crossed
an explicit Accept on the same incoming direction, with both slots live and
both ports Basic. The Accept has an earlier foreign Test service as origin.
In either case the edge endpoints are already connected by completed joins. -/
theorem ready_test_failure_has_rejection_or_old_accept
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f t tail}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    let s := r.stateAt n
    let q := W.reverse p
    W.source p = i ∧ (s (.inl i)).testing = some p ∧
      (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p) ∧
      (∃ a d u v, a < d ∧ d < n ∧
        r.events.get? a = some (.send q (.test l f), u) ∧
        r.events.get? d = some (.receive q (.test l f), v) ∧ WireOccurrenceMatch r q a d ∧
        ((f ≠ (s (.inl i)).core ∧ (s (.inl (W.target p))).status q = .rejected ∧
            countOn W.toLinks s q testPacket = 1 ∧ countOn W.toLinks s q testReply = 0 ∧
            ∃ j, a < j ∧ j < n ∧ ∃ v l' f' rest,
              r.events.get? j = some (.internal (W.target p) (), v) ∧
              (r.stateAt (j+1) (.inl (W.target p))).status q = .rejected ∧
              (r.stateAt j (.inl (W.target p))).inbox = (q, .test l' f') :: rest ∧
              Packet.test l f ∈ pendingOn W.toLinks (r.stateAt j) q ∧
              (let z := wake (W.incident (W.target p)) W.weight
                {r.stateAt j (.inl (W.target p)) with inbox := rest}
               l' ≤ z.level ∧ f' = z.core) ∧
              ∃ b c x y, b < c ∧ c < j ∧
                r.events.get? b = some (.send p (.test l' f'), x) ∧
                r.events.get? c = some (.receive p (.test l' f'), y) ∧
                WireOccurrenceMatch r p b c ∧
                ∃ k node post input level core mode other,
                  ((node = W.target p ∧ a ≤ k ∧ k < j) ∨ (node = i ∧ b ≤ k ∧ k < n)) ∧
                  r.events.get? k = some (.internal node (), post) ∧
                  (r.stateAt k (.inl node)).inbox = (input, .initiate level core mode) :: other) ∨
          (f = (s (.inl i)).core ∧ (s (.inl i)).status p = .basic ∧
            (s (.inl (W.target p))).status q = .basic ∧ (s (.inl (W.target p))).testing = some q ∧
            countOn W.toLinks s q testReply = 1 ∧ Packet.accept ∈ pendingOn W.toLinks s q ∧
            ∃ j < n, ∃ t l' f' rest,
              r.events.get? j = some (.internal (W.target p) (), t) ∧
              (r.stateAt j (.inl (W.target p))).inbox = (q, .test l' f') :: rest ∧
              let z := wake (W.incident (W.target p)) W.weight
                {r.stateAt j (.inl (W.target p)) with inbox := rest}
              l' ≤ z.level ∧ f' ≠ z.core))) := by
  classical
  let G := W.toLinks
  let s := r.stateAt n
  let q := W.reverse p
  have mem : (p, Packet.test l f) ∈ (s (.inl i)).inbox := head ▸ List.mem_cons_self ..
  obtain ⟨owner, positive⟩ := buffered_count_positive G run n mem testPacket rfl
  change 0 < countOn G s q testPacket at positive
  have own : W.source p = i := owner
  have peer : G.source q = W.target p := W.source_reverse p
  have dest : G.target q = i := (W.target_reverse p).trans own
  have back : G.reverse q = p := W.reverse_reverse p
  have pending : Packet.test l f ∈ pendingOn G s q := by
    unfold pendingOn
    rw [back, dest]
    exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr mem))
  obtain ⟨d, dn, labels, v, labeled, received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a, ad, u, sent, ordinal⟩ := receive_has_wire_occurrence run received
  have before := counts n le_rfl
  have slots {e : Port} (positive : 0 < probeMessages G s e) :
      (s (.inl (G.source e))).testing = some e := by
    by_contra missing
    have count : probeMessages G s e = if (s (.inl (G.source e))).testing = some e then 1 else 0 := before e
    rw [ite_eq_right missing] at count
    exact (Nat.ne_of_gt positive) count
  have localCount := before p
  change probeMessages G s p = (if (s (.inl (G.source p))).testing = some p then 1 else 0) at localCount
  rw [owner] at localCount
  by_cases same : f = (s (.inl i)).core
  · have localSlot := not_not.mp (fun missing =>
      failure (awake_same_core_test_preserves G run event head awake ready same missing before))
    have mark := (active_port_unrejected_invariant (G := G)).stateAt run n i p localSlot
    have live : slotAt G s p := by
      unfold slotAt
      rw [owner]
      exact localSlot
    have countsBefore : ∀ k < n, ProbeMessageInvariant G (r.stateAt k) := fun k earlier => counts k earlier.le
    have peerActive : (s (.inl (W.target p))).status q ≠ .rejected := by
      intro rejected
      exact failure (awake_crossed_test_preserves G run event head awake ready same localSlot
        (weighted_port_reverse_ne_self W p) before (fun active => (active rejected).elim))
    have remoteUnrejected : (s (.inl (W.source q))).status q ≠ .rejected := by
      change (s (.inl (G.source q))).status q ≠ .rejected
      rw [peer]
      exact peerActive
    have remoteSlot := live_of_forward_test before remoteUnrejected positive
    have remoteLive : slotAt G s q := remoteSlot
    have localBasic : (s (.inl i)).status p = .basic := by
      cases status : (s (.inl i)).status p with
      | basic => rfl
      | rejected => exact (mark status).elim
      | branch =>
        have branch : portStatus G s p = .branch := by
          unfold portStatus
          rwa [owner]
        exact (branch_excludes_mutual_from_prefix_count run countsBefore live branch remoteLive).elim
    have remoteBasic : (s (.inl (W.target p))).status q = .basic := by
      cases status : (s (.inl (W.target p))).status q with
      | basic => rfl
      | rejected => exact (peerActive status).elim
      | branch =>
        have branch : portStatus G s q = .branch := by
          unfold portStatus
          rwa [peer]
        have opposite : slotAt G s (G.reverse q) := by rw [back]; exact live
        exact (branch_excludes_mutual_from_prefix_count run countsBefore remoteLive branch opposite).elim
    have replyPositive : 0 < countOn G s q testReply := by
      by_contra zero
      have empty : countOn G s q testReply = 0 := by omega
      exact failure (awake_crossed_test_preserves G run event head awake ready same localSlot
        (weighted_port_reverse_ne_self W p) before (fun _ => ⟨localBasic, empty⟩))
    rw [ite_eq_left localSlot] at localCount
    unfold probeMessages at localCount
    change _ + countOn G s q testReply + _ = 1 at localCount
    have one : countOn G s q testReply = 1 := by omega
    obtain ⟨reply, found, pick⟩ := List.countP_pos_iff.mp replyPositive
    have accept : Packet.accept ∈ pendingOn G s q := by
      cases reply <;> simp_all [testReply]
      have notBasic := pending_reject_uses_nonbasic_port run n found
      unfold portStatus at notBasic
      rw [peer] at notBasic
      exact (notBasic remoteBasic).elim
    obtain ⟨j, jn, w, l', f', rest, serviced, previous, wasReady, foreign⟩ :=
      pending_accept_has_test_service run accept
    have matchCore : f = (s (.inl (W.target q))).core := by
      change f = (s (.inl (G.target q))).core
      rwa [dest]
    have related := matching_test_compares_within_completed_component W run distinct linked pending matchCore
    have sameComponent : (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p) := by
      simpa only [q, W.source_reverse, W.target_reverse] using related.symm
    have remoteAtPeer : (s (.inl (W.target p))).testing = some q := by rwa [peer] at remoteSlot
    refine ⟨own, localSlot, sameComponent, a, d, u, v, ad, dn, sent, received, ordinal, Or.inr
      ⟨same, localBasic, remoteBasic, remoteAtPeer, one, accept, j, jn, w, l', f', rest, ?_, ?_, ?_⟩⟩
    · rwa [peer] at serviced
    · rwa [peer] at previous
    · rw [peer] at wasReady foreign
      exact ⟨wasReady, foreign⟩
  · have rejected : (s (.inl (W.target p))).status q = .rejected := by
      by_contra active
      exact failure (awake_foreign_test_preserves G run event head awake ready same active before)
    have counted : 0 < probeMessages G s p := by
      unfold probeMessages
      change 0 < _ + countOn G s q testReply +
        (if (s (.inl (W.target p))).status q = .rejected then countOn G s q testPacket else 0)
      rw [ite_eq_left rejected]
      omega
    have localSlot := slots counted
    rw [owner] at localSlot
    rw [ite_eq_left localSlot] at localCount
    unfold probeMessages at localCount
    change _ + countOn G s q testReply +
      (if (s (.inl (W.target p))).status q = .rejected then countOn G s q testPacket else 0) = 1 at localCount
    rw [ite_eq_left rejected] at localCount
    obtain ⟨j, jn, w, msg, rest, rejectEvent, rejectHead, cause, now⟩ :=
      first_rejection_before_observation run rejected
    have fresh := sent_test_uses_basic run sent
    rw [peer] at fresh
    have later : a < j := by
      by_contra! earlier
      have eq : a ≠ j := by
        intro same
        subst j
        have clash := congrArg Prod.fst (Option.some.inj (sent.symm.trans rejectEvent))
        cases clash
      have nonbasic : (r.stateAt (j+1) (.inl (W.target p))).status q ≠ .basic :=
        fun basic => Status.noConfusion (now.symm.trans basic)
      exact (nonbasic_persists run.2 (by omega : j+1 ≤ a) nonbasic fresh).elim
    have related := rejection_service_already_connects_endpoints W run distinct ⟨w, rejectEvent⟩ rejectHead cause
    have related := (linked.reachable jn.le related).mono (completed_join_graph_mono W jn.le)
    have sameComponent : (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p) := by
      simpa only [q, W.source_reverse, W.target_reverse] using related.symm
    have exactlyTest : countOn G s q testPacket = 1 := by omega
    have noReply : countOn G s q testReply = 0 := by omega
    have erased := inbox_occurrences_erase G run i n
    rw [labeled, List.map_cons, head] at erased
    have tailShape : labels.map Prod.snd = tail := (List.cons.inj erased).2
    let occurrence : ReadyTestOccurrence G r n :=
      ⟨q, l, f, a, d, u, v, t, labels, sent, received, by rwa [dest], by rwa [back, dest],
        by
          rw [dest, tailShape]
          simpa only [wake, ite_eq_right awake] using ready, ordinal⟩
    have pendingAtRejection : Packet.test l f ∈ pendingOn G (r.stateAt j) q := by
      rcases occurrence.pending_until_service run (show occurrence.sentAt < j from later) jn.le with
        wire | buffered
      · exact List.mem_append_left _ (List.mem_append_right _ wire)
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr buffered))
    refine ⟨own, localSlot, sameComponent, a, d, u, v, ad, dn, sent, received, ordinal,
      Or.inl ⟨same, rejected, exactlyTest, noReply, j, later, jn, w, ?_⟩⟩
    cases cause with
    | @sameCore l' f' ready' matchCore =>
      obtain ⟨c, cj, _, y, _, receivedBack⟩ :=
        inbox_head_occurrence_has_delivery G run rejectHead
      rw [back] at receivedBack
      obtain ⟨b, bc, x, sentBack, crossedOrdinal⟩ := receive_has_wire_occurrence run receivedBack
      refine ⟨l', f', rest, rejectEvent, now, rejectHead, pendingAtRejection,
        ⟨ready', matchCore⟩, b, c, x, y, bc, cj, sentBack, receivedBack, crossedOrdinal, ?_⟩
      have incomingCore := (sent_test_has_current_metadata run sent).2
      rw [peer] at incomingCore
      have backCore := (sent_test_has_current_metadata run sentBack).2
      rw [owner] at backCore
      have rejectionCore : (r.stateAt j (.inl (W.target p))).core = f' := by
        have wakeKeepsCore : (wake (G.incident (W.target p)) G.weight
            {r.stateAt j (.inl (W.target p)) with inbox := rest}).core =
              (r.stateAt j (.inl (W.target p))).core := by
          unfold wake
          split
          · split <;> rfl
          · rfl
        exact (matchCore.trans wakeKeepsCore).symm
      by_cases sameProbes : f' = f
      · have changed : (r.stateAt n (.inl i)).core ≠ (r.stateAt b (.inl i)).core := by
          rw [backCore, sameProbes]
          exact Ne.symm same
        obtain ⟨k, bk, kn, post, input, level, core, mode, other, install, installHead⟩ :=
          core_change_requires_installation run (bc.trans (cj.trans jn)).le changed
        exact ⟨k, i, post, input, level, core, mode, other, Or.inr ⟨rfl, bk, kn⟩, install, installHead⟩
      · have changed : (r.stateAt j (.inl (W.target p))).core ≠
            (r.stateAt a (.inl (W.target p))).core := by
          rwa [incomingCore, rejectionCore]
        obtain ⟨k, ak, kj, post, input, level, core, mode, other, install, installHead⟩ :=
          core_change_requires_installation run later.le changed
        exact ⟨k, W.target p, post, input, level, core, mode, other, Or.inl ⟨rfl, ak, kj⟩, install, installHead⟩
    | explicit =>
      have buffered : (q, Packet.reject) ∈ (r.stateAt j (.inl (W.target p))).inbox :=
        rejectHead ▸ List.mem_cons_self ..
      have good := counts j jn.le
      obtain ⟨_, oldSlot⟩ := buffered_test_reply_matches G run j buffered rfl good
      have active := (active_port_unrejected_invariant (G := G)).stateAt run j _ q oldSlot
      have fwd : 0 < countOn G (r.stateAt j) q testPacket :=
        List.countP_pos_iff.mpr ⟨_, pendingAtRejection, rfl⟩
      have reply := (buffered_count_positive G run j buffered testReply rfl).2
      change 0 < countOn W.toLinks (r.stateAt j) q testPacket at fwd
      change 0 < countOn W.toLinks (r.stateAt j) (W.reverse q) testReply at reply
      have oldCount := good q
      unfold probeMessages at oldCount
      rw [peer, oldSlot, ite_eq_left rfl, ite_eq_right active] at oldCount
      omega



end DistributedAlgorithms.GHS.Protocol

