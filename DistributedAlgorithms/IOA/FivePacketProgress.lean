import DistributedAlgorithms.IOA.FivePacketFairness
import DistributedAlgorithms.IOA.FivePacketSafety

/-! Progress for the five-packet data link after recovery. The proof separates
fresh UID causality, service of the endpoint tasks, and FIFO submission order. -/

namespace DistributedAlgorithms.IOA.DataLink.FivePacketHandshake

variable {M : Type}

/-! ## UID provenance and protection before delivery -/

private theorem phase_bound (s : Receiver M) : s.phase ≤ 3 := by cases s <;> simp [Receiver.phase]

theorem Run.receiverUID_mono (r : Run M) : Monotone (fun t => (r.state t).receiverUID) := by
  intro i j ij
  have rank := r.receiverRank_mono ij
  have b := phase_bound (r.state j).receiver
  change (r.state i).receiverUID ≤ (r.state j).receiverUID
  simp only [State.receiverRank] at rank
  omega

private theorem data_send_mode {t : Nat} {s s' : State M} {u m}
    (step : Step t s (.sendForward (.data u m)) s') : s.sender = .data u := by
  cases step with
  | sendData _ _ mode _ => exact mode

theorem Run.sender_data_uid_lt (r : Run M) {t u}
    (data : (r.state t).sender = .data u) : u < (r.state t).receiverUID := by
  obtain ⟨i, v, before, mode⟩ := r.sender_data_has_accept data
  have uid := r.session_uid i u (by simp [mode, Receiver.session])
  have h := r.receiverUID_mono before.le
  change (r.state i).receiverUID ≤ (r.state t).receiverUID at h
  omega

theorem Run.data_uid_lt (r : Run M) {t u m}
    (send : r.action t = .sendForward (.data u m)) :
    u < (r.state t).receiverUID := by
  have step := r.step t
  rw [send] at step
  exact r.sender_data_uid_lt (data_send_mode step)

private theorem old_ack_source {t : Nat} {s s' : State M} {a : Action M} {u}
    (step : Step t s a s') (queued : u ∈ s'.oldAcks) :
    u ∈ s.oldAcks ∨ ∃ k m, a = .receiveForward ⟨k, .data u m⟩ := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | data v m =>
      cases hr : s.receiver <;>
        simp [State.onForward, State.onData, Receiver.last, hr] at queued <;>
        (try split at queued) <;> (try exact Or.inl queued) <;>
        (try simp only [List.mem_append, List.mem_singleton] at queued) <;>
        rcases queued with before | equal <;>
        first | exact Or.inl before | exact Or.inr ⟨k, m, equal ▸ rfl⟩
    | need v =>
      cases hr : s.receiver <;> exact Or.inl (by simpa [State.onForward, State.onNeed, hr] using queued)
    | cleanup v => exact Or.inl queued
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] at queued <;>
      repeat' first | split at queued | exact Or.inl queued
  | sendAck =>
    split at queued
    · exact Or.inl (List.mem_of_mem_drop queued)
    · exact Or.inl queued
  | submit => split at queued <;> exact Or.inl queued
  | recoverReceiver => simp at queued
  | _ => exact Or.inl queued

theorem Run.old_ack_origin (r : Run M) {t u} (queued : u ∈ (r.state t).oldAcks) :
    ∃ i < t, ∃ k m, r.action i = .receiveForward ⟨k, .data u m⟩ := by
  induction t with
  | zero => simp [r.start, State.initial] at queued
  | succ t ih =>
    rcases old_ack_source (r.step t) queued with prior | ⟨k, m, new⟩
    · obtain ⟨i, hi, hk⟩ := ih prior
      exact ⟨i, by omega, hk⟩
    · exact ⟨t, by omega, k, m, new⟩

private theorem ack_send_mode {t : Nat} {s s' : State M} {u}
    (step : Step t s (.sendBackward (.ack u)) s') :
    s.receiver = .ack u ∨ u ∈ s.oldAcks := by
  cases step with
  | sendAck _ _ enabled =>
    refine enabled.imp_right fun head => ?_
    cases hs : s.oldAcks <;> simp_all

theorem Run.ack_uid_lt (r : Run M) {t u} (send : r.action t = .sendBackward (.ack u)) :
    u < (r.state t).receiverUID := by
  have step := r.step t
  rw [send] at step
  rcases ack_send_mode step with mode | queued
  · have uid := r.session_uid t u (by simp [mode, Receiver.session])
    omega
  · obtain ⟨i, hi, k, m, rx⟩ := r.old_ack_origin queued
    have ⟨prior, tx⟩ := r.forwardCause i _ rx
    exact (r.data_uid_lt tx).trans_le (r.receiverUID_mono (prior.le.trans hi.le))

private theorem accept_send_mode {t : Nat} {s s' : State M} {u v}
    (step : Step t s (.sendBackward (.accept u v)) s') : s.receiver = .accept u v := by
  cases step with
  | sendAccept _ _ mode => exact mode

theorem Run.accept_uid_lt (r : Run M) {t u v} (send : r.action t = .sendBackward (.accept u v)) :
    u < (r.state t).receiverUID := by
  have step := r.step t
  rw [send] at step
  have uid := r.session_uid t u (by simp [accept_send_mode step, Receiver.session])
  omega

private theorem cleanup_source {t : Nat} {s s' : State M} {a : Action M} {u}
    (step : Step t s a s') (queued : u ∈ s'.cleanups) :
    u ∈ s.cleanups ∨ ∃ k, (a = .receiveBackward ⟨k, .ack u⟩) ∨
      ∃ v, a = .receiveBackward ⟨k, .accept u v⟩ := by
  cases step with
  | receiveBackward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | accept v w =>
      simp only [State.onBackward, State.onAccept] at queued
      split at queued
      · exact Or.inl queued
      split at queued
      · exact Or.inl queued
      split at queued
      · exact Or.inl queued
      · simp only [List.mem_append, List.mem_singleton] at queued
        rcases queued with prior | same
        · exact Or.inl prior
        · exact Or.inr ⟨k, Or.inr ⟨w, same ▸ rfl⟩⟩
    | ack v =>
      simp only [State.onBackward, State.onAck] at queued
      split at queued
      · exact Or.inl queued
      · simp only [List.mem_append, List.mem_singleton] at queued
        rcases queued with prior | same
        · exact Or.inl prior
        · exact Or.inr ⟨k, Or.inl (same ▸ rfl)⟩
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases hr : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, hr] at queued <;>
      (try split at queued) <;> exact Or.inl queued
  | sendCleanup => exact Or.inl (List.mem_of_mem_drop queued)
  | submit | sendAck => split at queued <;> exact Or.inl queued
  | recoverSender => simp at queued
  | _ => exact Or.inl queued

theorem Run.cleanup_queue_uid_lt (r : Run M) {t u} (queued : u ∈ (r.state t).cleanups) :
    u < (r.state t).receiverUID := by
  induction t with
  | zero => simp [r.start, State.initial] at queued
  | succ t ih =>
    rcases cleanup_source (r.step t) queued with before | ⟨k, ack | ⟨v, accept⟩⟩
    · exact (ih before).trans_le (r.receiverUID_mono (Nat.le_succ t))
    · obtain ⟨hk, tx⟩ := r.backwardCause t _ ack
      exact (r.ack_uid_lt tx).trans_le (r.receiverUID_mono (show k ≤ t + 1 from hk.le.trans (Nat.le_succ t)))
    · obtain ⟨hk, tx⟩ := r.backwardCause t _ accept
      exact (r.accept_uid_lt tx).trans_le (r.receiverUID_mono (show k ≤ t + 1 from hk.le.trans (Nat.le_succ t)))

theorem Run.old_ack_queue_uid_lt (r : Run M) {t u} (queued : u ∈ (r.state t).oldAcks) :
    u < (r.state t).receiverUID := by
  obtain ⟨i, hi, k, m, rx⟩ := r.old_ack_origin queued
  obtain ⟨hk, tx⟩ := r.forwardCause i _ rx
  exact (r.data_uid_lt tx).trans_le (r.receiverUID_mono (hk.le.trans hi.le))

theorem Run.cleanup_uid_lt (r : Run M) {t u} (send : r.action t = .sendForward (.cleanup u)) :
    u < (r.state t).receiverUID := by
  have step := r.step t
  rw [send] at step
  have queued : ∀ {s s' : State M}, Step t s (.sendForward (.cleanup u)) s' → u ∈ s.cleanups := by
    intro s s' step
    cases step with
    | sendCleanup _ _ head => cases hs : s.cleanups <;> simp_all
  exact r.cleanup_queue_uid_lt (queued step)


private def protectedMode (s : State M) (u v : Nat) : Prop :=
  s.receiver = .accept u v ∨ ∃ m, s.receiver = .ready u m

private structure Protected (r : Run M) (u v t : Nat) : Prop where
  receiver : protectedMode (r.state t) u v
  noOldAck : u ∉ (r.state t).oldAcks
  noCleanup : u ∉ (r.state t).cleanups
  ackHistory : ∀ j < t, r.action j ≠ .sendBackward (.ack u)
  cleanupHistory : ∀ j < t, r.action j ≠ .sendForward (.cleanup u)
  acceptHistory : ∀ j < t, ∀ w, r.action j = .sendBackward (.accept u w) → w = v

private theorem protected_step {t : Nat} {s s' : State M} {a : Action M} {u v}
    (step : Step t s a s') (receiver : protectedMode s u v)
    (sender : s.sender = .need v ∨ s.sender = .data u)
    (noOldAck : u ∉ s.oldAcks) (noCleanup : u ∉ s.cleanups)
    (up : s'.receiver ≠ .crashed) (quiet : ∀ m, a ≠ .deliver m)
    (rxAck : ∀ k, a ≠ .receiveBackward ⟨k, .ack u⟩)
    (rxCleanup : ∀ k, a ≠ .receiveForward ⟨k, .cleanup u⟩)
    (rxAccept : ∀ k w, a = .receiveBackward ⟨k, .accept u w⟩ → w = v) :
    protectedMode s' u v ∧ u ∉ s'.oldAcks ∧ u ∉ s'.cleanups := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    rcases receiver with mode | ⟨m, mode⟩ <;>
      cases p with
      | need w =>
        simp [State.onForward, State.onNeed, protectedMode, mode, noOldAck, noCleanup]
      | data w x =>
        by_cases same : w = u <;>
          simp_all [State.onForward, State.onData, protectedMode, Receiver.last, eq_comm]
      | cleanup w =>
        have diff : u ≠ w := fun eq => rxCleanup k (eq ▸ rfl)
        simp [State.onForward, Receiver.clean, protectedMode, mode, noOldAck, noCleanup, diff]
  | receiveBackward p =>
    unfold protectedMode at receiver
    rcases p with ⟨k, p⟩
    cases p with
    | ack w =>
      have diff : u ≠ w := fun eq => rxAck k (eq ▸ rfl)
      rcases sender with mode | mode <;>
        simp [State.onBackward, State.onAck, mode, protectedMode, receiver, noOldAck, noCleanup, diff]
    | accept x w =>
      by_cases same : x = u
      · subst x
        have eq := rxAccept k w rfl
        subst w
        rcases sender with mode | mode <;>
          simp [State.onBackward, State.onAccept, mode, protectedMode, receiver, noOldAck, noCleanup]
      · rcases sender with mode | mode
        · by_cases equal : v = w <;>
            simp [State.onBackward, State.onAccept, mode, protectedMode, receiver, noOldAck, noCleanup,
              equal, Ne.symm same]; simpa [equal] using receiver
        · simp [State.onBackward, State.onAccept, mode, protectedMode, receiver, noOldAck, noCleanup,
            Ne.symm same]
  | sendCleanup => exact ⟨receiver, noOldAck, fun h => noCleanup (List.mem_of_mem_drop h)⟩
  | sendAck =>
    split
    · exact ⟨receiver, fun h => noOldAck (List.mem_of_mem_drop h), noCleanup⟩
    · exact ⟨receiver, noOldAck, noCleanup⟩
  | submit => split <;> exact ⟨receiver, noOldAck, noCleanup⟩
  | crashReceiver => exact (up rfl).elim
  | recoverReceiver mode => rcases receiver with h | ⟨m, h⟩ <;> rw [mode] at h <;> contradiction
  | deliver u m => exact (quiet m rfl).elim
  | recoverSender => exact ⟨receiver, noOldAck, by simp⟩
  | _ => exact ⟨receiver, noOldAck, noCleanup⟩

private theorem protected_accept {t : Nat} {r : Run M} {u v w}
    (h : Protected r u v t) (send : r.action t = .sendBackward (.accept u w)) : w = v := by
  have step := r.step t
  rw [send] at step
  have mode := accept_send_mode step
  rcases h.receiver with accept | ⟨m, ready⟩
  · exact (Receiver.accept.inj (mode.symm.trans accept)).2
  · rw [mode] at ready
    contradiction

private theorem protected_noAck {t : Nat} {r : Run M} {u v}
    (h : Protected r u v t) : r.action t ≠ .sendBackward (.ack u) := by
  intro send
  have step := r.step t
  rw [send] at step
  rcases ack_send_mode step with direct | queued
  · rcases h.receiver with accept | ⟨m, ready⟩ <;> rw [direct] at * <;> contradiction
  · exact h.noOldAck queued

private theorem protected_noCleanup {t : Nat} {r : Run M} {u v}
    (h : Protected r u v t) : r.action t ≠ .sendForward (.cleanup u) := by
  intro send
  have step := r.step t
  rw [send] at step
  have mem : ∀ {s s' : State M}, Step t s (.sendForward (.cleanup u)) s' → u ∈ s.cleanups := by
    intro s s' ts
    cases ts with | sendCleanup _ _ hd => cases hs : s.cleanups <;> simp_all
  exact h.noCleanup (mem step)

private theorem Run.protected_prefix (r : Run M) {birth endAt v packetAt}
    (idle : (r.state birth).receiver = .idle)
    (allocates : r.action birth = .receiveForward ⟨packetAt, .need v⟩)
    (endGe : birth + 1 ≤ endAt)
    (sender : ∀ i, birth + 1 ≤ i → i < endAt →
      (r.state i).sender = .need v ∨ (r.state i).sender = .data (r.state birth).receiverUID)
    (up : ∀ i, birth + 1 ≤ i → i ≤ endAt → (r.state i).receiver ≠ .crashed)
    (quiet : ∀ i, birth + 1 ≤ i → i < endAt →
      protectedMode (r.state i) (r.state birth).receiverUID v → ∀ m, r.action i ≠ .deliver m) :
    Protected r (r.state birth).receiverUID v endAt := by
  let u := (r.state birth).receiverUID
  have baseMode : (r.state (birth + 1)).receiver = .accept u v ∧
      (r.state (birth + 1)).oldAcks = (r.state birth).oldAcks ∧
      (r.state (birth + 1)).cleanups = (r.state birth).cleanups := by
    have effect : ∀ {s s' : State M}, Step birth s (.receiveForward ⟨packetAt, .need v⟩) s' →
        s.receiver = .idle →
        s'.receiver = .accept s.receiverUID v ∧ s'.oldAcks = s.oldAcks ∧ s'.cleanups = s.cleanups := by
      intro s s' step mode
      cases step
      simp [State.onForward, State.onNeed, mode]
    have step := r.step birth
    rw [allocates] at step
    exact effect step idle
  have early : ∀ j ≤ birth, (r.state j).receiverUID ≤ u := fun j hj => r.receiverUID_mono hj
  induction endAt, endGe using Nat.le_induction with
  | base =>
    refine ⟨Or.inl baseMode.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseMode.2.1]
      exact fun h => (Nat.lt_irrefl u) (r.old_ack_queue_uid_lt h)
    · rw [baseMode.2.2]
      exact fun h => (Nat.lt_irrefl u) (r.cleanup_queue_uid_lt h)
    · exact fun j hj h => (Nat.not_lt_of_ge (early j (by omega))) (r.ack_uid_lt h)
    · exact fun j hj h => (Nat.not_lt_of_ge (early j (by omega))) (r.cleanup_uid_lt h)
    · exact fun j hj w h => ((Nat.not_lt_of_ge (early j (by omega))) (r.accept_uid_lt h)).elim
  | succ j hj ih =>
    have before := ih (fun i hi hi' => sender i hi (by omega)) (fun i hi hi' => up i hi (by omega))
      (fun i hi hi' => quiet i hi (by omega))
    have ⟨mode, noOldAck, noCleanup⟩ := protected_step (r.step j) before.receiver
      (sender j hj (by omega)) before.noOldAck before.noCleanup (up (j + 1) (by omega) le_rfl)
      (quiet j hj (by omega) before.receiver)
      (fun k rx =>
        have cause := r.backwardCause j _ rx
        before.ackHistory k cause.1 cause.2)
      (fun k rx =>
        have cause := r.forwardCause j _ rx
        before.cleanupHistory k cause.1 cause.2)
      (fun k w rx =>
        have cause := r.backwardCause j _ rx
        before.acceptHistory k cause.1 w cause.2)
    refine ⟨mode, noOldAck, noCleanup, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact before.ackHistory i lt
      · exact protected_noAck before
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact before.cleanupHistory i lt
      · exact protected_noCleanup before
    · intro i hi w tx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact before.acceptHistory i lt w tx
      · exact protected_accept before tx


/-! ## Receiver progress under weak task fairness -/

private theorem ack_queue_bound {n : Nat} {s s' : State M} {a : Action M}
    (step : Step n s a s')
    (quiet : ∀ k u m, a ≠ .receiveForward ⟨k, .data u m⟩) :
    s'.oldAcks.length ≤ s.oldAcks.length := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | data u m => exact (quiet k u m rfl).elim
    | need v => cases mode : s.receiver <;> simp [State.onForward, State.onNeed, mode]
    | cleanup u => rfl
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | simp
  | sendAck => split <;> simp
  | submit => split <;> simp
  | recoverReceiver => simp
  | _ => rfl

private theorem foreign_ack_drops {n : Nat} {s s' : State M} {u v}
    (step : Step n s (.sendBackward (.ack v)) s') (mode : s.receiver = .ack u)
    (foreign : v ≠ u) : s'.oldAcks.length < s.oldAcks.length := by
  cases step with
  | sendAck _ _ enabled =>
    have head : s.oldAcks.head? = some v := enabled.resolve_left (by simp [mode, Ne.symm foreign])
    simp only [head, ↓reduceIte, List.length_drop]
    cases hs : s.oldAcks <;> simp_all

/-- If the receiver stays in ACK mode and no new data arrives, each ACK for a
different identifier consumes a previously queued entry. -/
theorem Run.ack_parked_on_quiet (r : Run M) (fair : EndpointFair r) (channel : ChannelFair r)
    {start u} (park : ∀ t ≥ start, (r.state t).receiver = .ack u)
    (quiet : ∀ t ≥ start, ∀ k u m, r.action t ≠ .receiveForward ⟨k, .data u m⟩) :
    Cofinal (fun t => ∃ k, r.action t = .receiveBackward ⟨k, .ack u⟩) := by
  apply channel.backwardLoss
  unfold Cofinal
  by_contra! notCofinal
  obtain ⟨bound, notSent⟩ := notCofinal
  have schedule : Cofinal (fun t => ∃ v, r.action t = .sendBackward (.ack v)) :=
    fair.ack ⟨start, fun t ht => ⟨by simp [park t ht], Or.inl ⟨u, park t ht⟩⟩⟩
  have mono : ∀ i j, start ≤ i → i ≤ j →
      (r.state j).oldAcks.length ≤ (r.state i).oldAcks.length := by
    intro i j hi ij
    induction j, ij using Nat.le_induction with
    | base => rfl
    | succ j ij ih =>
      exact (ack_queue_bound (r.step j) (quiet j (hi.trans ij))).trans ih
  have exhaust : ∀ n i, max start bound ≤ i → (r.state i).oldAcks.length = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi size
      obtain ⟨j, hj, v, send⟩ := schedule i
      have start' : start ≤ j := ((le_max_left _ _).trans hi).trans hj
      have bound' : bound ≤ j := ((le_max_right _ _).trans hi).trans hj
      have foreign : v ≠ u := fun eq => notSent j bound' (eq ▸ send)
      have step := r.step j
      rw [send] at step
      have lt := foreign_ack_drops step (park j start') foreign
      have le := mono i j ((le_max_left _ _).trans hi) hj
      exact ih _ (by omega) (j + 1) (by omega) rfl
  exact exhaust _ (max start bound) le_rfl rfl

private theorem dislodge_ack_with_replies (r : Run M) (endpoint : EndpointFair r)
    (channel : ChannelFair r) {start u} (senderUp : ∀ t ≥ start, (r.state t).sender ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).receiver = .ack u)
    (replies : Cofinal fun t => ∃ k, r.action t = .receiveBackward ⟨k, .ack u⟩) :
    False := by
  have ackEnqueues : ∀ {t k} {s s' : State M}, Step t s (.receiveBackward ⟨k, .ack u⟩) s' →
      s.sender ≠ .crashed → u ∈ s'.cleanups := by
    intro t k s s' step up
    cases step
    simp only [State.onBackward, State.onAck, up, ↓reduceIte]
    simp
  have sent : Cofinal (fun t => r.action t = .sendForward (.cleanup u)) := by
    intro cut
    obtain ⟨t, ht, k, event⟩ := replies (max cut start)
    have fromStart := (le_max_right cut start).trans ht
    have step := r.step t
    rw [event] at step
    obtain ⟨j, hj, send⟩ := r.cleanup_served endpoint (start := t + 1)
      (fun j hj => senderUp j (by omega)) (ackEnqueues step (senderUp t fromStart))
    exact ⟨j, by have := (le_max_left cut start).trans ht; omega, send⟩
  obtain ⟨t, ht, k, event⟩ := channel.forwardLoss (.cleanup u) sent start
  have effect : ∀ {s s' : State M}, Step t s (.receiveForward ⟨k, .cleanup u⟩) s' →
      s.receiver = .ack u → s'.receiver = .idle := by
    intro s s' step mode
    cases step
    simp [State.onForward, Receiver.clean, mode]
  have step := r.step t
  rw [event] at step
  have impossible := (park (t + 1) (by omega)).symm.trans (effect step (park t ht))
  contradiction

theorem Run.dislodge_ack_on_quiet (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u} (senderUp : ∀ t ≥ start, (r.state t).sender ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).receiver = .ack u)
    (quiet : ∀ t ≥ start, ∀ k u m, r.action t ≠ .receiveForward ⟨k, .data u m⟩) :
    False :=
  dislodge_ack_with_replies r endpoint channel senderUp park
    (r.ack_parked_on_quiet endpoint channel park quiet)

theorem Run.data_drained_on_need (r : Run M) (channel : ChannelFair r) {start v}
    (park : ∀ t ≥ start, (r.state t).sender = .need v) :
    ∃ bound, ∀ t ≥ bound, ∀ k u m, r.action t ≠ .receiveForward ⟨k, .data u m⟩ := by
  obtain ⟨bound, drain⟩ := channel.forwardDrain start
  refine ⟨bound, fun t ht k u m received => ?_⟩
  have mode : ∀ {s s' : State M}, Step k s (.sendForward (.data u m)) s' →
      s.sender = .data u := by
    intro s s' step
    cases step with
    | sendData _ _ condition _ => exact condition
  have step := r.step k
  rw [(r.forwardCause t _ received).2] at step
  have impossible := (mode step).symm.trans (park k (drain t _ ht received))
  contradiction


private theorem uid_constant_without_need {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (noNeed : ∀ k v, a ≠ .receiveForward ⟨k, .need v⟩) :
    s'.receiverUID = s.receiverUID := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | need v => exact (noNeed k v rfl).elim
    | data u m =>
      cases hr : s.receiver <;> simp [State.onForward, State.onData, Receiver.last, hr] <;>
        split <;> rfl
    | cleanup u => rfl
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | rfl
  | sendAck | submit => split <;> rfl
  | _ => rfl

private theorem receiver_same_of_rank {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (eq : s'.receiverRank = s.receiverRank)
    (up : s.receiver ≠ .crashed) (up' : s'.receiver ≠ .crashed) :
    s'.receiver = s.receiver := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p <;> cases hr : s.receiver <;>
      simp only [State.onForward, State.onNeed, State.onData, Receiver.clean, Receiver.last, hr]
        at eq ⊢ <;>
      (try split) <;> simp_all [State.receiverRank, Receiver.phase]; omega
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | rfl
  | sendAck | submit => split <;> rfl
  | deliver u m mode => simp [State.receiverRank, Receiver.phase, mode] at eq
  | crashReceiver => exact (up' rfl).elim
  | recoverReceiver mode => exact (up mode).elim
  | _ => rfl

private theorem receiver_settles_of_uid_bound (r : Run M) {start uidLimit}
    (up : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (bounded : ∀ t ≥ start, (r.state t).receiverUID ≤ uidLimit) :
    ∃ cut ≥ start, ∀ t ≥ cut, (r.state t).receiver = (r.state cut).receiver := by
  classical
  let cap := 4 * uidLimit + 3
  have rankLe (t) (ht : start ≤ t) : (r.state t).receiverRank ≤ cap := by
    have h := bounded t ht
    have phaseLe : (r.state t).receiver.phase ≤ 3 := by
      cases (r.state t).receiver <;> simp [Receiver.phase]
    simp only [State.receiverRank, cap]
    omega
  let hasGap (gap : Nat) := ∃ t ≥ start, cap - (r.state t).receiverRank = gap
  have existsGap : ∃ gap, hasGap gap := ⟨_, start, le_rfl, rfl⟩
  obtain ⟨cut, hc, gap⟩ := Nat.find_spec existsGap
  have ranks : ∀ t ≥ cut, (r.state t).receiverRank = (r.state cut).receiverRank := by
    intro t ht
    have step := r.receiverRank_mono ht
    change (r.state cut).receiverRank ≤ (r.state t).receiverRank at step
    have earlier := rankLe cut hc
    have later := rankLe t (hc.trans ht)
    have minGap := Nat.find_min' existsGap (show hasGap (cap - (r.state t).receiverRank) from
      ⟨t, hc.trans ht, rfl⟩)
    change cap - (r.state cut).receiverRank = Nat.find existsGap at gap
    omega
  refine ⟨cut, hc, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have same := receiver_same_of_rank (r.step t) ((ranks (t + 1) (by omega)).trans (ranks t ht).symm)
      (up t (hc.trans ht)) (up (t + 1) (by omega))
    exact same.trans ih

theorem Run.receiver_settles_without_needs (r : Run M) {start}
    (up : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (quiet : ∀ t ≥ start, ∀ k v, r.action t ≠ .receiveForward ⟨k, .need v⟩) :
    ∃ cut ≥ start, ∀ t ≥ cut, (r.state t).receiver = (r.state cut).receiver := by
  apply receiver_settles_of_uid_bound r up (uidLimit := (r.state start).receiverUID)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simpa [uid_constant_without_need (r.step t) (quiet t ht)] using ih


private def foreignCount (u : Nat) (s : State M) : Nat :=
  (s.oldAcks.filter (· != u)).length

private theorem foreign_ack_nonincrease {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u}
    (only : ∀ k v m, a = .receiveForward ⟨k, .data v m⟩ → v = u) :
    foreignCount u s' ≤ foreignCount u s := by
  cases step with
  | sendAck v up h =>
    by_cases head : s.oldAcks.head? = some v
    · cases hs : s.oldAcks with
      | nil => simp [hs] at head
      | cons x tail =>
        simp only [hs, List.head?_cons, Option.some.injEq] at head
        subst x
        by_cases same : v = u <;> simp [foreignCount, hs, same]
    · simp [head]
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | data v m =>
      have equal := only k v m rfl
      subst v
      cases hr : s.receiver <;>
        simp [State.onForward, State.onData, Receiver.last, hr, foreignCount] <;>
        split <;> simp
    | need v => cases hr : s.receiver <;> simp [State.onForward, State.onNeed, hr, foreignCount]
    | cleanup v => rfl
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | rfl
  | submit => split <;> rfl
  | recoverReceiver => simp [foreignCount]
  | _ => rfl

private theorem queued_foreign_ack_strict {t : Nat} {s s' : State M} {v u}
    (step : Step t s (.sendBackward (.ack v)) s') (foreign : v ≠ u)
    (queued : s.receiver ≠ .ack v) : foreignCount u s' < foreignCount u s := by
  cases step with
  | sendAck _ _ enabled =>
    have head := enabled.resolve_left queued
    cases hs : s.oldAcks with
    | nil => simp [hs] at head
    | cons x tail =>
      simp only [hs, List.head?_cons, Option.some.injEq] at head
      subst x
      simp [foreignCount, hs, foreign]

private theorem old_ack_holds {t : Nat} {s s' : State M} {a : Action M} {u}
    (step : Step t s a s') (h : u ∈ s.oldAcks)
    (noSend : a ≠ .sendBackward (.ack u)) (up : s.receiver ≠ .crashed) :
    u ∈ s'.oldAcks := by
  cases step with
  | sendAck v _ enabled =>
    by_cases head : s.oldAcks.head? = some v
    · have diff : u ≠ v := by intro same; exact noSend (same ▸ rfl)
      cases hs : s.oldAcks with
      | nil => simp [hs] at h
      | cons x tail =>
        simp only [hs, List.head?_cons, Option.some.injEq] at head
        subst x
        simpa [hs, diff] using h
    · simpa [head] using h
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases hr : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, hr] <;>
      (try split) <;> simp [h]
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | exact h
  | submit => split <;> exact h
  | recoverReceiver => contradiction
  | _ => exact h

/-- Once all received data names the parked UID, arbitrarily late ACK actions
must send that UID or send the receiver's own persistent ACK. -/
private theorem cofinal_current_or_direct_ack (r : Run M) {start u}
    (only : ∀ t ≥ start, ∀ k v m, r.action t = .receiveForward ⟨k, .data v m⟩ → v = u)
    (schedule : Cofinal (fun t => ∃ v, r.action t = .sendBackward (.ack v))) :
    Cofinal (fun t => ∃ v, r.action t = .sendBackward (.ack v) ∧
      (v = u ∨ (r.state t).receiver = .ack v)) := by
  unfold Cofinal
  by_contra! impossible
  obtain ⟨bound, notSent⟩ := impossible
  have mono : ∀ i j, start ≤ i → i ≤ j → foreignCount u (r.state j) ≤ foreignCount u (r.state i) := by
    intro i j hi ij
    induction j, ij using Nat.le_induction with
    | base => rfl
    | succ j ij ih =>
      exact (foreign_ack_nonincrease (r.step j) (only j (hi.trans ij))).trans ih
  have exhaust : ∀ n i, max start bound ≤ i → foreignCount u (r.state i) = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi size
      obtain ⟨j, hj, v, send⟩ := schedule i
      have bound' : bound ≤ j := ((le_max_right _ _).trans hi).trans hj
      have notAllowed := notSent j bound' v send
      have step := r.step j
      rw [send] at step
      have lt := queued_foreign_ack_strict step notAllowed.1 notAllowed.2
      have le := mono i j ((le_max_left _ _).trans hi) hj
      exact ih _ (by omega) (j + 1) (by omega) rfl
  exact exhaust _ (max start bound) le_rfl rfl

private theorem accept_takes_data {t : Nat} {s s' : State M} {k u v m}
    (step : Step t s (.receiveForward ⟨k, .data u m⟩) s') (mode : s.receiver = .accept u v) :
    s'.receiver = .ready u m := by
  cases step
  simp [State.onForward, State.onData, mode]

private theorem queues_unmatched_data {t : Nat} {s s' : State M} {k u m}
    (step : Step t s (.receiveForward ⟨k, .data u m⟩) s') (up : s.receiver ≠ .crashed)
    (noReady : ∀ v m, s.receiver ≠ .ready v m)
    (noAccept : ∀ v, s.receiver ≠ .accept u v) (noAck : s.receiver ≠ .ack u) :
    u ∈ s'.oldAcks := by
  cases step
  cases hr : s.receiver with
  | idle => simp [State.onForward, State.onData, Receiver.last, hr]
  | crashed => exact (up hr).elim
  | ready v m => exact (noReady v m hr).elim
  | accept v w =>
    have diff : v ≠ u := by intro eq; subst v; exact noAccept w hr
    simp [State.onForward, State.onData, hr, diff]
  | ack v =>
    have diff : v ≠ u := by intro eq; subst v; exact noAck hr
    simp [State.onForward, State.onData, Receiver.last, hr, diff]

/-- A sender cannot keep the same head in data mode forever, even if the
receiver has already forgotten that session. -/
theorem Run.dislodge_data (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u} {item : Submission M} (receiverUp : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).sender = .data u ∧ (r.state t).pending.head? = some item) :
    False := by
  classical
  obtain ⟨bound, drain⟩ := channel.forwardDrain start
  let stableStart := max start bound
  have noNeed : ∀ t ≥ stableStart, ∀ k v, r.action t ≠ .receiveForward ⟨k, .need v⟩ := by
    intro t ht k v rx
    have step := r.step k
    rw [(r.forwardCause t _ rx).2] at step
    have mode : ∀ {s s' : State M}, Step k s (.sendForward (.need v)) s' →
        s.sender = .need v := by
      intro s s' tx
      cases tx with | sendNeed _ h => exact h
    have h := (mode step).symm.trans (park k (drain t _ (by omega) rx)).1
    contradiction
  have only : ∀ t ≥ stableStart, ∀ k v m,
      r.action t = .receiveForward ⟨k, .data v m⟩ → v = u := by
    intro t ht k v m rx
    have step := r.step k
    rw [(r.forwardCause t _ rx).2] at step
    have mode : ∀ {s s' : State M}, Step k s (.sendForward (.data v m)) s' →
        s.sender = .data v := by
      intro s s' tx
      cases tx with | sendData _ _ h _ => exact h
    exact Sender.data.inj ((mode step).symm.trans (park k (drain t _ (by omega) rx)).1)
  obtain ⟨cut, cutGe, stable⟩ := r.receiver_settles_without_needs
    (fun t ht => receiverUp t (by omega)) noNeed
  have noMatchingAck : ∀ t ≥ start, ∀ k, r.action t ≠ .receiveBackward ⟨k, .ack u⟩ := by
    intro t ht k rx
    have idle : ∀ {s s' : State M}, Step t s (.receiveBackward ⟨k, .ack u⟩) s' →
        s.sender = .data u → s'.sender = .idle := by
      intro s s' step mode
      cases step
      simp [State.onBackward, State.onAck, mode]
    have step := r.step t
    rw [rx] at step
    have impossible := ((park (t + 1) (by omega)).1).symm.trans (idle step (park t ht).1)
    contradiction
  have notCofinal : ¬ Cofinal (fun t => r.action t = .sendBackward (.ack u)) := by
    intro sent
    obtain ⟨t, ht, k, rx⟩ := channel.backwardLoss _ sent start
    exact noMatchingAck t ht k rx
  unfold Cofinal at notCofinal
  push Not at notCofinal
  obtain ⟨stop, stopped⟩ := notCofinal
  let finalCut := max cut stop
  have nextData := r.data_parked endpoint channel park
  obtain ⟨t, ht, k, rx⟩ := nextData finalCut
  have noReady : ∀ v m, (r.state cut).receiver ≠ .ready v m := by
    intro v m ready
    obtain ⟨j, hj, delivers⟩ := r.deliver_parked endpoint (start := cut) (fun j hj => (stable j hj).trans ready)
    have after : ∀ {s s' : State M}, Step j s (.deliver m) s' → ∃ v, s'.receiver = .ack v := by
      intro s s' step
      cases step
      exact ⟨_, rfl⟩
    have step := r.step j
    rw [delivers] at step
    obtain ⟨v', ack⟩ := after step
    have impossible := (ready.symm.trans (stable (j + 1) (by omega)).symm).trans ack
    contradiction
  have noAccept : ∀ v, (r.state cut).receiver ≠ .accept u v := by
    intro v accepted
    have step := r.step t
    rw [rx] at step
    have ready := accept_takes_data step ((stable t (by omega)).trans accepted)
    exact noReady u item.message ((stable (t + 1) (by omega)).symm.trans ready)
  have schedule : Cofinal (fun t => ∃ v, r.action t = .sendBackward (.ack v)) := by
    apply endpoint.ack
    refine ⟨t + 1, fun j hj => ⟨receiverUp j (by omega), ?_⟩⟩
    by_cases ack : (r.state cut).receiver = .ack u
    · exact Or.inl ⟨u, (stable j (by omega)).trans ack⟩
    · right
      have step := r.step t
      rw [rx] at step
      have same := stable t (by omega)
      have queued := queues_unmatched_data step (receiverUp t (by omega))
        (fun v m eq => noReady v m (same.symm.trans eq))
        (fun v eq => noAccept v (same.symm.trans eq))
        (fun eq => ack (same.symm.trans eq))
      have mem : u ∈ (r.state j).oldAcks := by
        induction j, hj using Nat.le_induction with
        | base => exact queued
        | succ j hj ih =>
          exact old_ack_holds (r.step j) ih (stopped j (by omega)) (receiverUp j (by omega))
      intro nil
      simp [nil] at mem
  have direct := cofinal_current_or_direct_ack r only schedule
  obtain ⟨j, hj, v, send, kind⟩ := direct finalCut
  have vNe : v ≠ u := fun eq => stopped j (by omega) (eq ▸ send)
  have sameAck := (stable j (by omega)).symm.trans (kind.resolve_left vNe)
  have replies : Cofinal fun t => ∃ k, r.action t = .receiveBackward ⟨k, .ack v⟩ := by
    apply channel.backwardLoss
    intro lower
    obtain ⟨i, hi, w, event, wKind⟩ := direct (max finalCut lower)
    have wNe : w ≠ u := fun eq => stopped i (by omega) (eq ▸ event)
    have eq := Receiver.ack.inj (((stable i (by omega)).trans sameAck).symm.trans
      (wKind.resolve_left wNe))
    exact ⟨i, by omega, eq.symm ▸ event⟩
  exact dislodge_ack_with_replies r endpoint channel
    (start := cut) (fun i hi => by rw [(park i (by omega)).1]; simp)
    (fun i hi => (stable i hi).trans sameAck) replies


private theorem uid_constant_when_busy {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (busy : s.receiver ≠ .idle) :
    s'.receiverUID = s.receiverUID := by
  by_cases need : ∃ k v, a = .receiveForward ⟨k, .need v⟩
  · obtain ⟨k, v, rfl⟩ := need
    cases step
    cases hr : s.receiver <;> simp_all [State.onForward, State.onNeed]
  · exact uid_constant_without_need step (fun k v rx => need ⟨k, v, rx⟩)

private theorem no_ready_park (r : Run M) (endpoint : EndpointFair r) {start u m}
    (park : ∀ t ≥ start, (r.state t).receiver = .ready u m) :
    False := by
  obtain ⟨j, hj, delivers⟩ := r.deliver_parked endpoint park
  have after : ∀ {s s' : State M}, Step j s (.deliver m) s' → ∃ v, s'.receiver = .ack v := by
    intro s s' step
    cases step
    exact ⟨_, rfl⟩
  have step := r.step j
  rw [delivers] at step
  obtain ⟨v, ack⟩ := after step
  have impossible := (park (j + 1) (by omega)).symm.trans ack
  contradiction

/-- A parked request eventually finds an idle receiver. Draining old data
prevents an earlier receiver allocation from constantly changing phase. -/
theorem Run.idle_on_parked_need (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start v} (up : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).sender = .need v) :
    Cofinal (fun t => (r.state t).receiver = .idle) := by
  obtain ⟨drained, quiet⟩ := r.data_drained_on_need channel park
  unfold Cofinal
  by_contra! impossible
  obtain ⟨bound, busy⟩ := impossible
  let cut := max start (max drained bound)
  have uidHolds : ∀ t ≥ cut, (r.state t).receiverUID ≤ (r.state cut).receiverUID := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      simpa [uid_constant_when_busy (r.step t) (busy t (by omega))] using ih
  obtain ⟨j, hj, settled⟩ := receiver_settles_of_uid_bound r
    (fun i hi => up i (by omega)) uidHolds
  cases h : (r.state j).receiver with
  | idle => exact busy j (by omega) h
  | crashed => exact up j (by omega) h
  | accept u w =>
    exact r.dislodge_accept endpoint channel
      (start := j) (fun i hi => park i (by omega)) (fun i hi => (settled i hi).trans h)
  | ready u m => exact no_ready_park r endpoint (fun i hi => (settled i hi).trans h)
  | ack u =>
    exact r.dislodge_ack_on_quiet endpoint channel (start := j)
      (fun i hi => by simp [park i (by omega)])
      (fun i hi => (settled i hi).trans h) (fun i hi => quiet i (by omega))

private theorem idle_next {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (idle : s.receiver = .idle) (up : s'.receiver ≠ .crashed) :
    s'.receiver = .idle ∨
      ∃ k v, a = .receiveForward ⟨k, .need v⟩ ∧ s'.receiver = .accept s.receiverUID v := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | need v => exact Or.inr ⟨k, v, rfl, by simp [State.onForward, State.onNeed, idle]⟩
    | data u m => exact Or.inl (by simp [State.onForward, State.onData, Receiver.last, idle])
    | cleanup u => exact Or.inl (by simp [State.onForward, Receiver.clean, idle])
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp only [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | exact Or.inl idle
  | sendAck | submit => split <;> exact Or.inl idle
  | deliver _ _ ready => rw [idle] at ready; contradiction
  | crashReceiver => exact (up rfl).elim
  | recoverReceiver => exact Or.inl rfl
  | _ => exact Or.inl idle

/-- Beyond drainage, some actual idle-to-accept step allocates a fresh
receiver UID for the parked request. -/
theorem Run.allocates_on_parked_need (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start v} (up : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).sender = .need v) :
    ∃ t ≥ start, (r.state t).receiver = .idle ∧
      (r.state (t + 1)).receiver = .accept (r.state t).receiverUID v := by
  obtain ⟨bound, drained⟩ := r.foreign_need_drained channel park
  obtain ⟨t, ht, idle⟩ := r.idle_on_parked_need endpoint channel up park (max start bound)
  by_contra! never
  have stays : ∀ j ≥ t, (r.state j).receiver = .idle := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact idle
    | succ j hj ih =>
      rcases idle_next (r.step j) ih (up (j + 1) (by omega)) with unchanged | ⟨k, w, rx, accepted⟩
      · exact unchanged
      · have eq := drained j (by omega) k w rx
        exact (never j (by omega) ih (eq ▸ accepted)).elim
  obtain ⟨j, hj, k, rx⟩ := r.need_parked endpoint channel park t
  have step := r.step j
  rw [rx] at step
  have effect : ∀ {s s' : State M}, Step j s (.receiveForward ⟨k, .need v⟩) s' →
      s.receiver = .idle → s'.receiver = .accept s.receiverUID v := by
    intro s s' step idle
    cases step
    simp [State.onForward, State.onNeed, idle]
  exact never j (by omega) (stays j hj) (effect step (stays j hj))

/-! ## Sender phase transitions -/

private theorem onForward_sender (s : State M) (p : Forward M) :
    (s.onForward p).sender = s.sender ∧
    (s.onForward p).senderUID = s.senderUID ∧
    (s.onForward p).pending = s.pending ∧
    (s.onForward p).cleanups = s.cleanups := by
  cases p with
  | need v =>
    cases h : s.receiver <;> simp [State.onForward, State.onNeed, h]
  | cleanup u =>
    simp [State.onForward]
  | data u m =>
    cases h : s.receiver with
    | idle | crashed => simp [State.onForward, State.onData, Receiver.last, h]
    | accept v w =>
      by_cases hv : v = u <;> simp [State.onForward, State.onData, h, hv]
    | ready v m₀ =>
      by_cases hv : v = u <;> simp [State.onForward, State.onData, Receiver.last, h, hv]
    | ack v =>
      by_cases hv : v = u <;> simp [State.onForward, State.onData, Receiver.last, h, hv]

private theorem onBackward_receiver (s : State M) (p : Backward) :
    (s.onBackward p).receiver = s.receiver ∧
    (s.onBackward p).receiverUID = s.receiverUID ∧
    (s.onBackward p).senderUID = s.senderUID ∧
    (s.onBackward p).oldAcks = s.oldAcks := by
  cases p with
  | accept u v =>
    simp only [State.onBackward, State.onAccept]
    by_cases hc : s.sender = .crashed
    · simp [hc]
    · by_cases hn : s.sender = .need v
      · simp [hn]
      · by_cases hd : s.sender = .data u <;> simp [hc, hn, hd]
  | ack u =>
    simp only [State.onBackward, State.onAck]
    by_cases hc : s.sender = .crashed
    · simp [hc]
    · by_cases hd : s.sender = .data u <;> simp [hc, hd]

private theorem head?_of_prefix {α : Type} {xs ys : List α} {x : α}
    (h : xs.head? = some x) (hp : xs <+: ys) : ys.head? = some x := by
  obtain ⟨t, rfl⟩ := hp
  cases xs <;> simp_all

private theorem ne_nil_of_head? {α : Type} {xs : List α} {x : α}
    (h : xs.head? = some x) : xs ≠ [] := by
  cases xs <;> simp_all

private theorem step_sendNeed_mode {t : Nat} {s s' : State M} {v : Nat}
    (step : Step t s (.sendForward (.need v)) s') : s.sender = .need v := by
  cases step with
  | sendNeed _ mode => exact mode

private theorem step_sendData_mode {t : Nat} {s s' : State M} {u : Nat} {m : M}
    (step : Step t s (.sendForward (.data u m)) s') :
    ∃ item, s.sender = .data u ∧ s.pending.head? = some item ∧ item.message = m := by
  cases step with
  | sendData _ item mode head => exact ⟨item, mode, head, rfl⟩

private theorem step_sendAccept_mode {t : Nat} {s s' : State M} {u v : Nat}
    (step : Step t s (.sendBackward (.accept u v)) s') : s.receiver = .accept u v := by
  cases step with
  | sendAccept _ _ mode => exact mode

private theorem step_choose_effect {t : Nat} {s s' : State M}
    (step : Step t s .choose s') :
    s.sender = .idle ∧ s'.sender = .need s.senderUID ∧
    s'.senderUID = s.senderUID + 1 ∧ s'.pending = s.pending := by
  cases step with
  | choose idle _ => exact ⟨idle, rfl, rfl, rfl⟩

private theorem step_submit_effect {t : Nat} {s s' : State M} {m : M}
    (step : Step t s (.submit m) s') (up : s.sender ≠ .crashed) :
    s'.sender = s.sender ∧ s'.pending = s.pending ++ [⟨t, m⟩] := by
  cases step with
  | submit _ => simp [up]

private theorem step_recvAck_data {t : Nat} {s s' : State M} {k u : Nat}
    (step : Step t s (.receiveBackward ⟨k, .ack u⟩) s') (mode : s.sender = .data u) :
    s'.sender = .idle ∧ s'.pending = s.pending.drop 1 := by
  cases step with
  | receiveBackward _ =>
    simp [State.onBackward, State.onAck, mode]

/-! ### Section 2: UID Monotonicity, Causality, and Freshness Bounds -/

private theorem senderUID_mono_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') : s.senderUID ≤ s'.senderUID := by
  cases step with
  | choose => exact Nat.le_succ _
  | submit | sendAck => split <;> exact le_rfl
  | receiveForward p => exact (onForward_sender s p.body).2.1 ▸ le_rfl
  | receiveBackward p => exact (onBackward_receiver s p.body).2.2.1 ▸ le_rfl
  | _ => exact le_rfl

theorem Run.senderUID_mono (r : Run M) : Monotone (fun t => (r.state t).senderUID) :=
  monotone_nat_of_le_succ fun t => senderUID_mono_step (r.step t)

private theorem sender_need_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {v : Nat} (after : s'.sender = .need v) :
    s.sender = .need v ∨ (a = .choose ∧ v = s.senderUID ∧ s'.senderUID = s.senderUID + 1) := by
  cases step with
  | choose =>
    cases after
    exact Or.inr ⟨rfl, rfl, rfl⟩
  | submit | sendAck => split at after <;> exact Or.inl after
  | receiveForward p =>
    rw [(onForward_sender s p.body).1] at after
    exact Or.inl after
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p with
    | accept u w =>
      simp only [State.onBackward, State.onAccept] at after
      split at after
      · exact Or.inl after
      · split at after
        · contradiction
        · split at after <;> exact Or.inl after
    | ack u =>
      simp only [State.onBackward, State.onAck] at after
      split at after
      · exact Or.inl after
      · split at after
        · contradiction
        · exact Or.inl after
  | crashSender | recoverSender => contradiction
  | _ => exact Or.inl after

theorem Run.sender_need_lt (r : Run M) (t v : Nat)
    (h : (r.state t).sender = .need v) : v < (r.state t).senderUID := by
  induction t with
  | zero => simp [r.start, State.initial] at h
  | succ t ih =>
    rcases sender_need_step (r.step t) h with old | ⟨_, rfl, hinc⟩
    · exact lt_of_lt_of_le (ih old) (r.senderUID_mono (Nat.le_succ t))
    · omega

theorem Run.sendNeed_lt (r : Run M) {t v : Nat}
    (h : r.action t = .sendForward (.need v)) : v < (r.state t).senderUID := by
  have step := r.step t
  rw [h] at step
  exact r.sender_need_lt t v (step_sendNeed_mode step)

private theorem sender_active_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s')
    (old : s.pending = [] → s.sender = .idle ∨ s.sender = .crashed) :
    s'.pending = [] → s'.sender = .idle ∨ s'.sender = .crashed := by
  intro hnil
  cases step with
  | submit m =>
    by_cases hc : s.sender = .crashed
    · simp [hc] at hnil ⊢
    · simp [hc] at hnil
  | choose _ head => exact (head hnil).elim
  | crashSender => exact Or.inr rfl
  | recoverSender => exact Or.inl rfl
  | sendAck v _ _ =>
    by_cases h : s.oldAcks.head? = some v <;> simp [h] at hnil ⊢ <;> exact old hnil
  | receiveForward p =>
    obtain ⟨hs, _, hp, _⟩ := onForward_sender s p.body
    rw [hs]
    rw [hp] at hnil
    exact old hnil
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p with
    | accept u v =>
      simp only [State.onBackward, State.onAccept] at hnil ⊢
      by_cases hc : s.sender = .crashed
      · simp [hc]
      · by_cases hn : s.sender = .need v
        · simp [hn] at hnil
          rcases old hnil with h | h <;> simp [hn] at h
        · by_cases hd : s.sender = .data u
          · simp [hd] at hnil
            rcases old hnil with h | h <;> simp [hd] at h
          · simp [hc, hn, hd] at hnil ⊢
            exact (old hnil).resolve_right hc
    | ack u =>
      simp only [State.onBackward, State.onAck] at hnil ⊢
      by_cases hc : s.sender = .crashed
      · simp [hc]
      · by_cases hd : s.sender = .data u
        · simp [hd]
        · simp [hc, hd] at hnil ⊢
          exact (old hnil).resolve_right hc
  | _ => exact old hnil

theorem Run.sender_active_pending_nonempty (r : Run M) (t : Nat) :
    (r.state t).pending = [] →
      (r.state t).sender = .idle ∨ (r.state t).sender = .crashed := by
  induction t with
  | zero =>
    intro _
    left
    simp [r.start, State.initial]
  | succ t ih => exact sender_active_step (r.step t) ih

private theorem accept_origin_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u v : Nat} (after : s'.receiver = .accept u v) :
    s.receiver = .accept u v ∨
      (s.receiver = .idle ∧ s.receiverUID = u ∧
        ∃ k, a = .receiveForward ⟨k, .need v⟩) := by
  cases step with
  | submit | sendAck => split at after <;> exact Or.inl after
  | deliver | crashReceiver | recoverReceiver => contradiction
  | receiveBackward p =>
    rw [(onBackward_receiver s p.body).1] at after
    exact Or.inl after
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | need v' =>
      cases h : s.receiver with
      | idle =>
        simp [State.onForward, State.onNeed, h] at after
        rcases after with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, rfl, k, rfl⟩
      | accept u' w' =>
        simp [State.onForward, State.onNeed, h] at after
        rcases after with ⟨rfl, rfl⟩
        exact Or.inl rfl
      | ready _ _ | ack _ | crashed =>
        simp [State.onForward, State.onNeed, h] at after
    | data u' m =>
      cases h : s.receiver with
      | idle | crashed =>
        simp [State.onForward, State.onData, Receiver.last, h] at after
      | accept v' w' =>
        by_cases hv : v' = u'
        · simp [State.onForward, State.onData, h, hv] at after
        · simp [State.onForward, State.onData, h, hv] at after
          rcases after with ⟨rfl, rfl⟩
          exact Or.inl rfl
      | ready v' m₀ =>
        by_cases hv : v' = u' <;>
          simp [State.onForward, State.onData, Receiver.last, h, hv] at after
      | ack v' =>
        by_cases hv : v' = u' <;>
          simp [State.onForward, State.onData, Receiver.last, h, hv] at after
    | cleanup u' =>
      cases h : s.receiver with
      | idle | ready _ _ | crashed =>
        simp [State.onForward, Receiver.clean, h] at after
      | accept v' w' =>
        by_cases hv : v' = u'
        · simp [State.onForward, Receiver.clean, h, hv] at after
        · simp [State.onForward, Receiver.clean, h, hv] at after
          rcases after with ⟨rfl, rfl⟩
          exact Or.inl rfl
      | ack v' =>
        by_cases hv : v' = u' <;>
          simp [State.onForward, Receiver.clean, h, hv] at after
  | _ => exact Or.inl after

theorem Run.accept_origin (r : Run M) {t u v : Nat}
    (h : (r.state t).receiver = .accept u v) :
    ∃ t_acc k_need, k_need < t_acc ∧ t_acc < t ∧
      (r.state t_acc).receiver = .idle ∧
      (r.state t_acc).receiverUID = u ∧
      r.action t_acc = .receiveForward ⟨k_need, .need v⟩ ∧
      (r.state (t_acc + 1)).receiver = .accept u v := by
  induction t with
  | zero => simp [r.start, State.initial] at h
  | succ t ih =>
    rcases accept_origin_step (r.step t) h with old | ⟨hidle, huid, k, hrecv⟩
    · obtain ⟨t_acc, k_need, hk, ht, hi, hu, hr, ha⟩ := ih old
      exact ⟨t_acc, k_need, hk, by omega, hi, hu, hr, ha⟩
    · obtain ⟨hk, _⟩ := r.forwardCause _ _ hrecv
      exact ⟨t, k, hk, Nat.lt_succ_self _, hidle, huid, hrecv, h⟩

private theorem sender_idle_step_from {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (mode : s.sender = .idle) (noCrash : a ≠ .crashSender) :
    (s'.sender = .idle ∧ s.pending <+: s'.pending) ∨
      (a = .choose ∧ s'.sender = .need s.senderUID ∧ s'.pending = s.pending) := by
  cases step with
  | submit m =>
    left
    simp [mode]
  | choose => exact Or.inr ⟨rfl, rfl, rfl⟩
  | crashSender => exact (noCrash rfl).elim
  | recoverSender crashed => simp [mode] at crashed
  | sendAck => split <;> exact Or.inl ⟨mode, ⟨[], by simp⟩⟩
  | receiveForward p =>
    obtain ⟨hs, _, hp, _⟩ := onForward_sender s p.body
    exact Or.inl ⟨hs.trans mode, hp ▸ ⟨[], by simp⟩⟩
  | receiveBackward p =>
    left
    rcases p with ⟨_, p⟩
    cases p with
    | accept u v => simp [State.onBackward, State.onAccept, mode]
    | ack u => simp [State.onBackward, State.onAck, mode]
  | _ => exact Or.inl ⟨mode, ⟨[], by simp⟩⟩

private theorem sender_need_step_from {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {w : Nat} (mode : s.sender = .need w) (noCrash : a ≠ .crashSender) :
    (s'.sender = .need w ∧ s.pending <+: s'.pending) ∨
      (∃ k u, a = .receiveBackward ⟨k, .accept u w⟩ ∧
        s'.sender = .data u ∧ s'.pending = s.pending) := by
  cases step with
  | submit m =>
    left
    simp [mode]
  | choose idle => simp [mode] at idle
  | crashSender => exact (noCrash rfl).elim
  | recoverSender crashed => simp [mode] at crashed
  | sendAck => split <;> exact Or.inl ⟨mode, ⟨[], by simp⟩⟩
  | receiveForward p =>
    obtain ⟨hs, _, hp, _⟩ := onForward_sender s p.body
    exact Or.inl ⟨hs.trans mode, hp ▸ ⟨[], by simp⟩⟩
  | receiveBackward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | accept u v =>
      by_cases hv : w = v
      · subst hv
        exact Or.inr ⟨k, u, rfl, by simp [State.onBackward, State.onAccept, mode]⟩
      · exact Or.inl ⟨by simp [State.onBackward, State.onAccept, mode, hv],
          by simp [State.onBackward, State.onAccept, mode, hv]⟩
    | ack u =>
      exact Or.inl ⟨by simp [State.onBackward, State.onAck, mode],
        by simp [State.onBackward, State.onAck, mode]⟩
  | _ => exact Or.inl ⟨mode, ⟨[], by simp⟩⟩

private theorem sender_data_step_from {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u : Nat} (mode : s.sender = .data u) (noCrash : a ≠ .crashSender) :
    (s'.sender = .data u ∧ s.pending <+: s'.pending) ∨
      (∃ k, a = .receiveBackward ⟨k, .ack u⟩ ∧
        s'.sender = .idle ∧ s'.pending = s.pending.drop 1) := by
  cases step with
  | submit m =>
    left
    simp [mode]
  | choose idle => simp [mode] at idle
  | crashSender => exact (noCrash rfl).elim
  | recoverSender crashed => simp [mode] at crashed
  | sendAck => split <;> exact Or.inl ⟨mode, ⟨[], by simp⟩⟩
  | receiveForward p =>
    obtain ⟨hs, _, hp, _⟩ := onForward_sender s p.body
    exact Or.inl ⟨hs.trans mode, hp ▸ ⟨[], by simp⟩⟩
  | receiveBackward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | accept u' v =>
      by_cases hu : u = u'
      · exact Or.inl ⟨by simp [State.onBackward, State.onAccept, mode, hu],
          by simp [State.onBackward, State.onAccept, mode, hu]⟩
      · exact Or.inl ⟨by simp [State.onBackward, State.onAccept, mode, hu],
          by simp [State.onBackward, State.onAccept, mode, hu]⟩
    | ack u' =>
      by_cases hu : u = u'
      · subst hu
        exact Or.inr ⟨k, rfl, by simp [State.onBackward, State.onAck, mode]⟩
      · exact Or.inl ⟨by simp [State.onBackward, State.onAck, mode, hu],
          by simp [State.onBackward, State.onAck, mode, hu]⟩
  | _ => exact Or.inl ⟨mode, ⟨[], by simp⟩⟩

private theorem delivered_from_ready {t : Nat} {s s' : State M} {m : M}
    (step : Step t s (.deliver m) s') : ∃ u, s.receiver = .ready u m := by
  cases step with | deliver u _ mode => exact ⟨u, mode⟩

theorem Run.need_not_parked (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start w : Nat}
    (noSender : ∀ t ≥ start, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ start, r.action t ≠ .recoverReceiver)
    (park : ∀ t ≥ start, (r.state t).sender = .need w) : False := by
  have up := r.up_after_last_recovery endpoint noSender noReceiver
  obtain ⟨birth, hb, idle, assigned⟩ :=
    r.allocates_on_parked_need endpoint channel (fun t ht => (up t ht).2) park
  let u := (r.state birth).receiverUID
  obtain ⟨k, allocates⟩ : ∃ k, r.action birth = .receiveForward ⟨k, .need w⟩ := by
    rcases idle_next (r.step birth) idle (up (birth + 1) (by omega)).2 with h | ⟨k, v, rx, accepted⟩
    · rw [assigned] at h
      contradiction
    · exact ⟨k, (Receiver.accept.inj (accepted.symm.trans assigned)).2 ▸ rx⟩
  have neverReady : ∀ j m, (r.state j).receiver ≠ .ready u m := by
    intro j m ready
    obtain ⟨i, _, _, _, tx⟩ := r.ready_has_data ready
    by_cases leBirth : i ≤ birth
    · have uidLt := r.data_uid_lt tx
      have le : (r.state i).receiverUID ≤ u := r.receiverUID_mono leBirth
      exact (Nat.not_lt_of_ge le) uidLt
    · rw [show u = u from rfl] at tx
      have step := r.step i
      rw [tx] at step
      have impossible := (data_send_mode step).symm.trans (park i (by omega))
      contradiction
  have parkedAccept : ∀ j ≥ birth + 1, (r.state j).receiver = .accept u w := by
    intro j hj
    have safe := r.protected_prefix idle allocates hj
      (fun i hi _ => Or.inl (park i (by omega)))
      (fun i hi _ => (up i (by omega)).2)
      (fun i hi hlt mode m deliver => by
        have step := r.step i
        rw [deliver] at step
        obtain ⟨v, out⟩ := delivered_from_ready step
        rcases mode with accept | ⟨x, ready⟩
        · rw [accept] at out
          contradiction
        · exact neverReady i x ready)
    exact safe.receiver.resolve_right (fun ⟨m, ready⟩ => neverReady j m ready)
  exact r.dislodge_accept endpoint channel
    (fun j hj => park j (by omega : start ≤ j)) parkedAccept

/-- No data phase with a pending head can remain parked after recovery. -/
theorem Run.data_not_parked (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u : Nat}
    (noSender : ∀ t ≥ start, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ start, r.action t ≠ .recoverReceiver)
    (park : ∀ t ≥ start, (r.state t).sender = .data u) : False := by
  have up := r.up_after_last_recovery endpoint noSender noReceiver
  have nc := r.no_crashes_after_last_recovery endpoint noSender noReceiver
  have nonempty : (r.state start).pending ≠ [] := by
    intro empty
    rcases r.sender_active_pending_nonempty start empty with idle | crashed
    · rw [park start le_rfl] at idle
      contradiction
    · exact (up start le_rfl).1 crashed
  obtain ⟨item, head⟩ : ∃ item, (r.state start).pending.head? = some item := by
    cases eq : (r.state start).pending with
    | nil => exact (nonempty eq).elim
    | cons item tail => exact ⟨item, rfl⟩
  have prefixes : ∀ t ≥ start, (r.state start).pending <+: (r.state t).pending := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ t ht ih =>
      rcases sender_data_step_from (r.step t) (park t ht) (nc t ht).1 with still | ⟨_, _, idle, _⟩
      · exact ih.trans still.2
      · rw [park (t + 1) (by omega)] at idle
        contradiction
  exact r.dislodge_data endpoint channel (fun t ht => (up t ht).2)
    (fun t ht => ⟨park t ht, head?_of_prefix head (prefixes t ht)⟩)

/-- A sender in `.need w` on a post-recovery suffix eventually receives a
matching `accept u w` and enters `.data u` without disturbing the head of
`pending`. -/
theorem Run.need_reaches_data (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r)
    {cut start w : Nat} {item : Submission M}
    (hstart : cut ≤ start)
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver)
    (mode : (r.state start).sender = .need w)
    (head : (r.state start).pending.head? = some item) :
    ∃ t_enter k_accept u, start ≤ t_enter ∧ k_accept < t_enter ∧
      (∀ t, start ≤ t → t ≤ t_enter →
        (r.state t).sender = .need w ∧ (r.state t).pending.head? = some item) ∧
      r.action t_enter = .receiveBackward ⟨k_accept, .accept u w⟩ ∧
      r.action k_accept = .sendBackward (.accept u w) ∧
      (r.state k_accept).receiver = .accept u w ∧
      (r.state (t_enter + 1)).sender = .data u ∧
      (r.state (t_enter + 1)).pending.head? = some item := by
  classical
  have hnc := r.no_crashes_after_last_recovery endpoint noSender noReceiver
  have hex : ∃ d, (r.state (start + d)).sender ≠ .need w := by
    by_contra h
    apply r.need_not_parked endpoint channel (start := start) (w := w)
      (fun t ht => noSender t (hstart.trans ht))
      (fun t ht => noReceiver t (hstart.trans ht))
    intro t ht
    by_contra hne
    exact h ⟨t - start, by simpa [Nat.add_sub_of_le ht] using hne⟩
  let d := Nat.find hex
  have hd_spec : (r.state (start + d)).sender ≠ .need w := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_spec
    exact hd_spec mode
  let e := d - 1
  have hde : e + 1 = d := by omega
  have hstay : ∀ i ≤ e, (r.state (start + i)).sender = .need w ∧
      (r.state start).pending <+: (r.state (start + i)).pending := by
    intro i
    induction i with
    | zero => intro _; exact ⟨mode, ⟨[], by simp⟩⟩
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have hmin : (r.state (start + (i + 1))).sender = .need w := by
        by_contra hne
        exact not_lt_of_ge (Nat.find_min' hex hne) (by omega)
      rcases sender_need_step_from (r.step (start + i)) prev.1 (hnc _ (by omega)).1 with
        ⟨_, hp⟩ | ⟨_, _, _, hdata, _⟩
      · exact ⟨hmin, prev.2.trans hp⟩
      · rw [Nat.add_succ] at hmin
        rw [hdata] at hmin
        contradiction
  let t_enter := start + e
  have hent := hstay e le_rfl
  rcases sender_need_step_from (r.step t_enter) hent.1 (hnc t_enter (by omega)).1 with
    ⟨hstill, _⟩ | ⟨k_accept, u, hrecv, hdata, hpend⟩
  · have : start + d = t_enter + 1 := by omega
    rw [this] at hd_spec
    exact (hd_spec hstill).elim
  · obtain ⟨hk, hsend⟩ := r.backwardCause _ _ hrecv
    have stepk := r.step k_accept
    rw [hsend] at stepk
    have hacc := step_sendAccept_mode stepk
    refine ⟨t_enter, k_accept, u, by omega, hk, ?_, hrecv, hsend, hacc, hdata, ?_⟩
    · intro t ht1 ht2
      have hi := hstay (t - start) (by omega)
      rw [Nat.add_sub_of_le ht1] at hi
      exact ⟨hi.1, head?_of_prefix head hi.2⟩
    · rw [hpend]
      exact head?_of_prefix head hent.2

/-- A sender in `.data u` on a post-recovery suffix eventually receives a
matching `ack u`, retiring the head of `pending` and returning to `.idle`. -/
theorem Run.data_reaches_ack (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r)
    {cut start u : Nat} {item : Submission M}
    (hstart : cut ≤ start)
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver)
    (mode : (r.state start).sender = .data u)
    (head : (r.state start).pending.head? = some item) :
    ∃ t_ack k_ack, start ≤ t_ack ∧ k_ack < t_ack ∧
      (∀ t, start ≤ t → t ≤ t_ack →
        (r.state t).sender = .data u ∧ (r.state t).pending.head? = some item) ∧
      r.action t_ack = .receiveBackward ⟨k_ack, .ack u⟩ ∧
      r.action k_ack = .sendBackward (.ack u) ∧
      (r.state (t_ack + 1)).sender = .idle ∧
      (r.state (t_ack + 1)).pending = (r.state t_ack).pending.drop 1 := by
  classical
  have hnc := r.no_crashes_after_last_recovery endpoint noSender noReceiver
  have hex : ∃ d, (r.state (start + d)).sender ≠ .data u := by
    by_contra h
    apply r.data_not_parked endpoint channel (start := start) (u := u)
      (fun t ht => noSender t (hstart.trans ht))
      (fun t ht => noReceiver t (hstart.trans ht))
    intro t ht
    by_contra hne
    exact h ⟨t - start, by simpa [Nat.add_sub_of_le ht] using hne⟩
  let d := Nat.find hex
  have hd_spec : (r.state (start + d)).sender ≠ .data u := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_spec
    exact hd_spec mode
  let e := d - 1
  have hde : e + 1 = d := by omega
  have hstay : ∀ i ≤ e, (r.state (start + i)).sender = .data u ∧
      (r.state start).pending <+: (r.state (start + i)).pending := by
    intro i
    induction i with
    | zero => intro _; exact ⟨mode, ⟨[], by simp⟩⟩
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have hmin : (r.state (start + (i + 1))).sender = .data u := by
        by_contra hne
        exact not_lt_of_ge (Nat.find_min' hex hne) (by omega)
      rcases sender_data_step_from (r.step (start + i)) prev.1 (hnc _ (by omega)).1 with
        ⟨_, hp⟩ | ⟨_, _, hidle, _⟩
      · exact ⟨hmin, prev.2.trans hp⟩
      · rw [Nat.add_succ] at hmin
        rw [hidle] at hmin
        contradiction
  let t_ack := start + e
  have hack := hstay e le_rfl
  rcases sender_data_step_from (r.step t_ack) hack.1 (hnc t_ack (by omega)).1 with
    ⟨hstill, _⟩ | ⟨k_ack, hrecv, hidle, hdrop⟩
  · have : start + d = t_ack + 1 := by omega
    rw [this] at hd_spec
    exact (hd_spec hstill).elim
  · obtain ⟨hk, hsend⟩ := r.backwardCause _ _ hrecv
    refine ⟨t_ack, k_ack, by omega, hk, ?_, hrecv, hsend, hidle, hdrop⟩
    intro t ht1 ht2
    have hi := hstay (t - start) (by omega)
    rw [Nat.add_sub_of_le ht1] at hi
    exact ⟨hi.1, head?_of_prefix head hi.2⟩

/-- An `.idle` sender with a head item on a post-recovery suffix eventually
executes `.choose` with that same item still at the head. -/
theorem Run.idle_reaches_choose (r : Run M)
    (endpoint : EndpointFair r)
    {cut start : Nat} {item : Submission M}
    (hstart : cut ≤ start)
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver)
    (mode : (r.state start).sender = .idle)
    (head : (r.state start).pending.head? = some item) :
    ∃ t_choose ≥ start,
      (r.state t_choose).sender = .idle ∧
      (r.state t_choose).pending.head? = some item ∧
      r.action t_choose = .choose := by
  classical
  have hnc := r.no_crashes_after_last_recovery endpoint noSender noReceiver
  have hex : ∃ d, r.action (start + d) = .choose := by
    by_contra h
    have hstay : ∀ d, (r.state (start + d)).sender = .idle ∧
        (r.state start).pending <+: (r.state (start + d)).pending := by
      intro d
      induction d with
      | zero => exact ⟨mode, ⟨[], by simp⟩⟩
      | succ d ih =>
        rcases sender_idle_step_from (r.step (start + d)) ih.1 (hnc _ (by omega)).1 with
          ⟨hi, hp⟩ | ⟨hch, _, _⟩
        · exact ⟨hi, ih.2.trans hp⟩
        · exact (h ⟨d, hch⟩).elim
    have enabled : ∀ t ≥ start, (r.state t).sender = .idle ∧ (r.state t).pending ≠ [] := by
      intro t ht
      have ht' := hstay (t - start)
      rw [Nat.add_sub_of_le ht] at ht'
      exact ⟨ht'.1, ne_nil_of_head? (head?_of_prefix head ht'.2)⟩
    obtain ⟨t, ht, hch⟩ := endpoint.choose ⟨start, enabled⟩ start
    exact h ⟨t - start, by simpa [Nat.add_sub_of_le ht] using hch⟩
  let d := Nat.find hex
  have hch : r.action (start + d) = .choose := Nat.find_spec hex
  have hstay : ∀ i ≤ d, (r.state (start + i)).sender = .idle ∧
      (r.state start).pending <+: (r.state (start + i)).pending := by
    intro i
    induction i with
    | zero => intro _; exact ⟨mode, ⟨[], by simp⟩⟩
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      rcases sender_idle_step_from (r.step (start + i)) prev.1 (hnc _ (by omega)).1 with
        ⟨h1, hp⟩ | ⟨hch', _, _⟩
      · exact ⟨h1, prev.2.trans hp⟩
      · exact (not_lt_of_ge (Nat.find_min' hex hch') (by omega)).elim
  have hlast := hstay d le_rfl
  exact ⟨start + d, Nat.le_add_right _ _, hlast.1, head?_of_prefix head hlast.2, hch⟩


/-! ## FIFO delivery after recovery -/

/-- A session whose request is chosen after recovery delivers its exact head
before its first matching ACK can retire it. -/
private theorem Run.protected_session_delivers (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r)
    {cut chosen : Nat} {item : Submission M} (inSuffix : cut ≤ chosen)
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver)
    (head : (r.state chosen).pending.head? = some item)
    (choose : r.action chosen = .choose) :
    ∃ delivery u,
      r.action delivery = .deliver item.message ∧
      (r.state delivery).receiver = .ready u item.message ∧
      (∀ k item', k < delivery → (r.state k).sender = .data u →
        (r.state k).pending.head? = some item' → item' = item) := by
  classical
  let v := (r.state chosen).senderUID
  have chosenStep := r.step chosen
  rw [choose] at chosenStep
  obtain ⟨_, needMode, _, queue⟩ := step_choose_effect chosenStep
  have initialHead : (r.state (chosen + 1)).pending.head? = some item := by rwa [queue]
  obtain ⟨enter, acceptAt, u, enterGe, _, waiting, _, _, accepted, inData, dataHead⟩ :=
    r.need_reaches_data endpoint channel (by omega) noSender noReceiver needMode initialHead
  obtain ⟨birth, needAt, needLtBirth, birthLtAccept, idle, uid, allocation, _⟩ :=
    r.accept_origin accepted
  have chosenLtNeed : chosen < needAt := by
    have used := r.sendNeed_lt (r.forwardCause birth _ allocation).2
    change v < (r.state needAt).senderUID at used
    by_contra! earlier
    have le : (r.state needAt).senderUID ≤ v := r.senderUID_mono earlier
    exact (Nat.not_lt_of_ge le) used
  obtain ⟨ackAt, ackSend, ackGe, ackBefore, inFlight, _, sentAck, _, _⟩ :=
    r.data_reaches_ack endpoint channel (by omega) noSender noReceiver inData dataHead
  have birthLtAck : birth < ackSend := by
    have used := r.ack_uid_lt sentAck
    by_contra! earlier
    have le : (r.state ackSend).receiverUID ≤ u := uid ▸ r.receiverUID_mono earlier
    exact (Nat.not_lt_of_ge le) used
  have up := r.up_after_last_recovery endpoint noSender noReceiver
  have guard : ∀ i, birth + 1 ≤ i → i ≤ ackSend →
      (r.state i).sender = .need v ∨ (r.state i).sender = .data (r.state birth).receiverUID := by
    intro i hi ile
    by_cases wait : i ≤ enter
    · exact Or.inl (waiting i (by omega) wait).1
    · exact Or.inr (uid.symm ▸ (inFlight i (by omega) (by omega)).1)
  have existsDelivery : ∃ i, birth + 1 ≤ i ∧ i < ackSend ∧ ∃ m, r.action i = .deliver m := by
    by_contra! none
    have invariant := r.protected_prefix idle allocation (endAt := ackSend) (by omega)
      (fun i hi hlt => guard i hi hlt.le)
      (fun i hi hle => (up i (by omega)).2)
      (fun i hi hlt _ m event => none i hi hlt m event)
    exact protected_noAck invariant (uid.symm ▸ sentAck)
  let delivery := Nat.find existsDelivery
  obtain ⟨delGe, delLt, m, output⟩ := Nat.find_spec existsDelivery
  change birth + 1 ≤ delivery at delGe
  change delivery < ackSend at delLt
  have invariant := r.protected_prefix idle allocation (endAt := delivery) delGe
    (fun i hi hlt => guard i hi (by omega))
    (fun i hi hle => (up i (by omega)).2)
    (fun i hi hlt _ m event =>
      (Nat.not_lt_of_ge (Nat.find_min' existsDelivery
        ⟨hi, by omega, m, event⟩)) hlt)
  have step := r.step delivery
  change r.action delivery = .deliver m at output
  rw [output] at step
  obtain ⟨delUID, ready⟩ := delivered_from_ready step
  obtain ⟨m', protectedReady⟩ := invariant.receiver.resolve_left (fun h => by rw [ready] at h; contradiction)
  have exactReady : (r.state delivery).receiver = .ready u m := by
    have tag := (Receiver.ready.inj (ready.symm.trans protectedReady)).1
    rw [tag, uid] at ready
    exact ready
  have unique : ∀ k item', k < delivery → (r.state k).sender = .data u →
      (r.state k).pending.head? = some item' → item' = item := by
    intro k item' before mode headK
    have birthLtK : birth < k := by
      have used := r.sender_data_uid_lt mode
      by_contra! earlier
      have le : (r.state k).receiverUID ≤ u := uid ▸ r.receiverUID_mono earlier
      exact (Nat.not_lt_of_ge le) used
    have atData : enter + 1 ≤ k := by
      by_contra! tooEarly
      have h := (waiting k (by omega) (by omega)).1
      rw [mode] at h
      contradiction
    exact Option.some.inj (headK.symm.trans (inFlight k atData (by omega)).2)
  obtain ⟨sendAt, receivedAt, beforeRx, rxBefore, sent⟩ := r.ready_has_data exactReady
  have tx := r.step sendAt
  rw [sent] at tx
  obtain ⟨sentItem, mode, headAtSend, message⟩ := step_sendData_mode tx
  have eq := unique sendAt sentItem (beforeRx.trans rxBefore) mode headAtSend
  have payload : m = item.message := message.symm.trans (congrArg Submission.message eq)
  exact ⟨delivery, u, payload ▸ output, payload ▸ exactReady, unique⟩

private theorem pending_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') :
    (s'.pending = s.pending ∧ ∀ u, (s.sender = .data u ∨ s.sender = .crashed) →
      (s'.sender = .data u ∨ s'.sender = .crashed)) ∨
    (∃ m, a = .submit m ∧ s'.pending = s.pending ++ [⟨t, m⟩] ∧ s'.sender = s.sender) ∨
    (∃ k u, a = .receiveBackward ⟨k, .ack u⟩ ∧ s.sender = .data u ∧
      s'.sender = .idle ∧ s'.pending = s.pending.drop 1) ∨
    (a = .recoverSender ∧ s'.pending = []) := by
  cases step with
  | submit m =>
    by_cases hc : s.sender = .crashed
    · exact Or.inl ⟨by simp [hc], fun _ _ => Or.inr (by simp [hc])⟩
    · exact Or.inr (Or.inl ⟨m, rfl, by simp [hc], by simp [hc]⟩)
  | choose idle => exact Or.inl ⟨rfl, by simp [idle]⟩
  | crashSender => exact Or.inl ⟨rfl, fun _ _ => Or.inr rfl⟩
  | recoverSender => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | sendAck => split <;> exact Or.inl ⟨rfl, fun _ h => h⟩
  | receiveForward p =>
    obtain ⟨hs, _, hp, _⟩ := onForward_sender s p.body
    exact Or.inl ⟨hp, fun _ h => by simpa [hs] using h⟩
  | receiveBackward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | accept u v =>
      simp only [State.onBackward, State.onAccept]
      by_cases hc : s.sender = .crashed
      · exact Or.inl ⟨by simp [hc], fun _ h => by simp [hc]⟩
      · by_cases hn : s.sender = .need v
        · exact Or.inl ⟨by simp [hn], fun _ h => by simp [hn] at h⟩
        · by_cases hd : s.sender = .data u
          · exact Or.inl ⟨by simp [hd], fun _ h => by simpa [hc, hn, hd] using h⟩
          · exact Or.inl ⟨by simp [hc, hn, hd], fun _ h => by simpa [hc, hn, hd] using h⟩
    | ack u =>
      simp only [State.onBackward, State.onAck]
      by_cases hc : s.sender = .crashed
      · exact Or.inl ⟨by simp [hc], fun _ h => by simp [hc]⟩
      · by_cases hd : s.sender = .data u
        · exact Or.inr (Or.inr (Or.inl ⟨k, u, rfl, hd, by simp [hd], by simp [hd]⟩))
        · exact Or.inl ⟨by simp [hc, hd], fun _ h => by simpa [hc, hd] using h⟩
  | _ => exact Or.inl ⟨rfl, fun _ h => h⟩

/-- Every element queued in `pending` on a post-recovery suffix eventually
reaches the head of `pending` with the sender in `.idle` (assuming it already
starts in `.idle` if it is initially at the head). -/
theorem Run.pending_prefix_reaches_idle_head (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r)
    {cut : Nat}
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver) :
    ∀ n t₀, cut ≤ t₀ → ∀ (front : List (Submission M)) (item : Submission M),
      front.length = n →
      front ++ [item] <+: (r.state t₀).pending →
      (front = [] → (r.state t₀).sender = .idle) →
      ∃ t_head ≥ t₀, (r.state t_head).sender = .idle ∧
        (r.state t_head).pending.head? = some item := by
  classical
  have hup := r.up_after_last_recovery endpoint noSender noReceiver
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₀ ht₀ front item hsize pref hidleNil
    cases front with
    | nil =>
      refine ⟨t₀, le_rfl, hidleNil rfl, ?_⟩
      obtain ⟨tail, htail⟩ := pref
      simp at htail
      rw [← htail]
      rfl
    | cons h rest =>
      have hhead₀ : (r.state t₀).pending.head? = some h := by
        obtain ⟨tail, htail⟩ := pref
        rw [← htail]
        rfl
      have hexPop : ∃ d, ∃ k u,
          r.action (t₀ + d) = .receiveBackward ⟨k, .ack u⟩ ∧
          (r.state (t₀ + d)).sender = .data u := by
        cases hm : (r.state t₀).sender with
        | crashed => exact ((hup t₀ ht₀).1 hm).elim
        | data u =>
          obtain ⟨t_ack, k_ack, hta, _, hstay, hrecv, _, _, _⟩ :=
            r.data_reaches_ack endpoint channel ht₀ noSender noReceiver hm hhead₀
          exact ⟨t_ack - t₀, k_ack, u, by simpa [Nat.add_sub_of_le hta] using hrecv,
            by simpa [Nat.add_sub_of_le hta] using (hstay t_ack hta le_rfl).1⟩
        | need w =>
          obtain ⟨t_enter, _, u, hte, _, _, _, _, _, hdata, hhead₁⟩ :=
            r.need_reaches_data endpoint channel ht₀ noSender noReceiver hm hhead₀
          obtain ⟨t_ack, k_ack, hta, _, hstay, hrecv, _, _, _⟩ :=
            r.data_reaches_ack endpoint channel (by omega) noSender noReceiver hdata hhead₁
          have earlier : t₀ ≤ t_ack := by omega
          exact ⟨t_ack - t₀, k_ack, u, by simpa [Nat.add_sub_of_le earlier] using hrecv,
            by simpa [Nat.add_sub_of_le earlier] using (hstay t_ack hta le_rfl).1⟩
        | idle =>
          obtain ⟨t_choose, htc, _, hheadc, hch⟩ :=
            r.idle_reaches_choose endpoint ht₀ noSender noReceiver hm hhead₀
          have stepc := r.step t_choose
          rw [hch] at stepc
          obtain ⟨_, hneed, _, hpendc⟩ := step_choose_effect stepc
          obtain ⟨t_enter, _, u, hte, _, _, _, _, _, hdata, hhead₁⟩ :=
            r.need_reaches_data endpoint channel (by omega) noSender noReceiver hneed
              (by rwa [hpendc])
          obtain ⟨t_ack, k_ack, hta, _, hstay, hrecv, _, _, _⟩ :=
            r.data_reaches_ack endpoint channel (by omega) noSender noReceiver hdata hhead₁
          have earlier : t₀ ≤ t_ack := by omega
          exact ⟨t_ack - t₀, k_ack, u, by simpa [Nat.add_sub_of_le earlier] using hrecv,
            by simpa [Nat.add_sub_of_le earlier] using (hstay t_ack hta le_rfl).1⟩
      let d := Nat.find hexPop
      obtain ⟨k_pop, u_pop, hrecvPop, hdataPop⟩ := Nat.find_spec hexPop
      have hstayPend : ∀ i ≤ d, (r.state t₀).pending <+: (r.state (t₀ + i)).pending := by
        intro i
        induction i with
        | zero => intro _; exact ⟨[], by simp⟩
        | succ i ihp =>
          intro hi
          have prev := ihp (by omega)
          rcases pending_step (r.step (t₀ + i)) with
            ⟨heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨k, u, hrecv, hmode, _, _⟩ | ⟨hrec, _⟩
          · exact heq ▸ prev
          · rw [Nat.add_succ, heq]
            exact prev.trans (List.prefix_append _ _)
          · exact (not_lt_of_ge (Nat.find_min' hexPop ⟨k, u, hrecv, hmode⟩) (by omega)).elim
          · exact (noSender (t₀ + i) (by omega) hrec).elim
      let t_pop := t₀ + d
      have hprefPop : (h :: rest) ++ [item] <+: (r.state t_pop).pending :=
        pref.trans (hstayPend d le_rfl)
      have stepPop := r.step t_pop
      rw [hrecvPop] at stepPop
      obtain ⟨hidleNext, hdropNext⟩ := step_recvAck_data stepPop hdataPop
      have hprefNext : rest ++ [item] <+: (r.state (t_pop + 1)).pending := by
        rw [hdropNext]
        obtain ⟨tail, htail⟩ := hprefPop
        exact ⟨tail, by rw [← htail]; rfl⟩
      obtain ⟨t_head, hth, hidleHead, hheadItem⟩ :=
        ih rest.length (by simp at hsize; omega) (t_pop + 1) (by omega) rest item rfl
          hprefNext (fun _ => hidleNext)
      exact ⟨t_head, by omega, hidleHead, hheadItem⟩

/-- Every submission at `s ≥ cut` on a post-recovery suffix is delivered in a
protected session whose every `.data u` send carries `⟨s, m⟩`. -/
theorem Run.post_recovery_submit_delivers (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r)
    {cut s : Nat} {m : M}
    (hs : cut ≤ s)
    (noSender : ∀ t ≥ cut, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ cut, r.action t ≠ .recoverReceiver)
    (sub : r.action s = .submit m) :
    ∃ t_deliv u,
      r.action t_deliv = .deliver m ∧
      (r.state t_deliv).receiver = .ready u m ∧
      (∀ k item', k < t_deliv → (r.state k).sender = .data u →
        (r.state k).pending.head? = some item' → item' = ⟨s, m⟩) := by
  have hup := r.up_after_last_recovery endpoint noSender noReceiver
  have stepS := r.step s
  rw [sub] at stepS
  obtain ⟨hsenderS, hpendS⟩ := step_submit_effect stepS (hup s hs).1
  let front := (r.state s).pending
  let item : Submission M := ⟨s, m⟩
  have hpref : front ++ [item] <+: (r.state (s + 1)).pending := ⟨[], by simp [hpendS, front, item]⟩
  have hidleNil : front = [] → (r.state (s + 1)).sender = .idle := by
    intro hnil
    rw [hsenderS]
    rcases r.sender_active_pending_nonempty s hnil with h | h
    · exact h
    · exact ((hup s hs).1 h).elim
  obtain ⟨t_head, hth, hidleHead, hheadItem⟩ :=
    r.pending_prefix_reaches_idle_head endpoint channel noSender noReceiver
      front.length (s + 1) (by omega) front item rfl hpref hidleNil
  obtain ⟨t_choose, htc, _, hheadChoose, hchoose⟩ :=
    r.idle_reaches_choose endpoint (by omega) noSender noReceiver hidleHead hheadItem
  exact r.protected_session_delivers endpoint channel (by omega) noSender noReceiver
    hheadChoose hchoose

/-- Theorem 22.16. The same ordered, payload-preserving origin function
accounts for every visible delivery and covers all post-recovery submissions. -/
theorem Run.five_packet_service (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r) :
    (∀ t m, r.action t = .deliver m →
      r.deliveryOrigin t < t ∧ r.action (r.deliveryOrigin t) = .submit m) ∧
    (∀ i j m n, i < j → r.action i = .deliver m → r.action j = .deliver n →
      r.deliveryOrigin i < r.deliveryOrigin j) ∧
    (∀ start,
      (∀ t ≥ start, r.action t ≠ .recoverSender) →
      (∀ t ≥ start, r.action t ≠ .recoverReceiver) →
      ∀ s m, start ≤ s → r.action s = .submit m →
        ∃ t, r.action t = .deliver m ∧ r.deliveryOrigin t = s) := by
  refine ⟨r.deliveryOrigin_ordered.1, r.deliveryOrigin_ordered.2, ?_⟩
  intro start noSender noReceiver s m hs submit
  obtain ⟨t, u, delivered, ready, unique⟩ :=
    r.post_recovery_submit_delivers endpoint channel hs noSender noReceiver submit
  exact ⟨t, delivered, r.deliveryOrigin_of_head delivered ready unique⟩

end DistributedAlgorithms.IOA.DataLink.FivePacketHandshake
