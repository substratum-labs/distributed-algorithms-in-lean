import DistributedAlgorithms.IOA.FivePacketHandshake
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Infix

namespace DistributedAlgorithms.IOA.DataLink.FivePacketHandshake

variable {M : Type}

/-- A fixed local task executes arbitrarily late if it is continuously enabled
on a suffix. For tasks with packet parameters, enablement and execution ranges
over all packet values belonging to that task. -/
def WeakTask (enabled ran : Nat → Prop) : Prop :=
  (∃ start, ∀ t ≥ start, enabled t) → Cofinal ran

structure EndpointFair (r : Run M) : Prop where
  choose : WeakTask
    (fun t => (r.state t).sender = .idle ∧ (r.state t).pending ≠ [])
    (fun t => r.action t = .choose)
  need : WeakTask
    (fun t => ∃ v, (r.state t).sender = .need v)
    (fun t => ∃ v, r.action t = .sendForward (.need v))
  data : WeakTask
    (fun t => ∃ u m, (r.state t).sender = .data u ∧ (r.state t).pending.head? = some m)
    (fun t => ∃ u m, r.action t = .sendForward (.data u m))
  cleanup : WeakTask
    (fun t => (r.state t).sender ≠ .crashed ∧ (r.state t).cleanups ≠ [])
    (fun t => ∃ u, r.action t = .sendForward (.cleanup u))
  accept : WeakTask
    (fun t => ∃ u v, (r.state t).receiver = .accept u v)
    (fun t => ∃ u v, r.action t = .sendBackward (.accept u v))
  ack : WeakTask
    (fun t => (r.state t).receiver ≠ .crashed ∧
      ((∃ u, (r.state t).receiver = .ack u) ∨ (r.state t).oldAcks ≠ []))
    (fun t => ∃ u, r.action t = .sendBackward (.ack u))
  deliver : WeakTask
    (fun t => ∃ u m, (r.state t).receiver = .ready u m)
    (fun t => ∃ m, r.action t = .deliver m)
  recoverSender : WeakTask (fun t => (r.state t).sender = .crashed)
    (fun t => r.action t = .recoverSender)
  recoverReceiver : WeakTask (fun t => (r.state t).receiver = .crashed)
    (fun t => r.action t = .recoverReceiver)

/-- A parked receiver with a pending application delivery must execute that
delivery. After leaving the ready phase by delivering, it acknowledges. -/
theorem Run.deliver_parked (r : Run M) (fair : EndpointFair r) {start u m}
    (ready : ∀ t ≥ start, (r.state t).receiver = .ready u m) :
    ∃ t ≥ start, r.action t = .deliver m := by
  obtain ⟨t, ht, x, hx⟩ := fair.deliver ⟨start, fun t ht => ⟨u, m, ready t ht⟩⟩ start
  have this : ∀ {s s' : State M}, Step t s (.deliver x) s' →
      s.receiver = .ready u m → x = m := by
    intro s s' step mode
    cases step with
    | deliver _ _ before => exact (Receiver.ready.inj (before.symm.trans mode)).2
  have step := r.step t
  rw [hx] at step
  exact ⟨t, ht, by rw [hx, this step (ready t ht)]⟩

/-- A receiver stuck accepting one pair cannot lose every copy of its reply. -/
theorem Run.accept_parked (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u v} (accept : ∀ t ≥ start, (r.state t).receiver = .accept u v) :
    Cofinal (fun t => ∃ k, r.action t = .receiveBackward ⟨k, .accept u v⟩) := by
  apply channel.backwardLoss
  intro cut
  obtain ⟨t, ht, u', v', h⟩ := endpoint.accept
    ⟨start, fun t ht => ⟨u, v, accept t ht⟩⟩ (max cut start)
  have this : ∀ {s s' : State M}, Step t s (.sendBackward (.accept u' v')) s' →
      s.receiver = .accept u v → u' = u ∧ v' = v := by
    intro s s' step mode
    cases step with
    | sendAccept _ _ before => exact Receiver.accept.inj (before.symm.trans mode)
  have step := r.step t
  rw [h] at step
  obtain ⟨hu, hv⟩ := this step (accept t ((le_max_right cut start).trans ht))
  exact ⟨t, (le_max_left cut start).trans ht, by simpa [hu, hv] using h⟩

/-- With a stable request UID, weak endpoint fairness and strong loss
limitation deliver arbitrarily late copies of the request. -/
theorem Run.need_parked (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start v} (need : ∀ t ≥ start, (r.state t).sender = .need v) :
    Cofinal (fun t => ∃ k, r.action t = .receiveForward ⟨k, .need v⟩) := by
  apply channel.forwardLoss
  intro cut
  obtain ⟨t, ht, v', h⟩ := endpoint.need ⟨start, fun t ht => ⟨v, need t ht⟩⟩ (max cut start)
  have this : ∀ {s s' : State M}, Step t s (.sendForward (.need v')) s' →
      s.sender = .need v → v' = v := by
    intro s s' step mode
    cases step with
    | sendNeed _ before => exact Sender.need.inj (before.symm.trans mode)
  have step := r.step t
  rw [h] at step
  have hv := this step (need t ((le_max_right cut start).trans ht))
  exact ⟨t, (le_max_left cut start).trans ht, by simpa [hv] using h⟩


private theorem ready_persists {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u m} (ready : s.receiver = .ready u m)
    (noCrash : a ≠ .crashReceiver) (noOutput : a ≠ .deliver m) :
    s'.receiver = .ready u m := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p with
    | need | cleanup => simp [State.onForward, State.onNeed, Receiver.clean, ready]
    | data =>
      simp only [State.onForward, State.onData, ready, Receiver.last]
      split <;> first | rfl | exact ready
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | exact ready
  | sendAck | submit => split <;> exact ready
  | deliver _ _ mode =>
    obtain ⟨_, rfl⟩ := Receiver.ready.inj (mode.symm.trans ready)
    exact (noOutput rfl).elim
  | crashReceiver => exact (noCrash rfl).elim
  | recoverReceiver crashed => simp [ready] at crashed
  | _ => exact ready

/-- Receiving data into the delivery buffer guarantees a visible output
once receiver crashes cease. -/
theorem Run.deliver_ready (r : Run M) (fair : EndpointFair r) {start u m}
    (ready : (r.state start).receiver = .ready u m)
    (noCrash : ∀ t ≥ start, r.action t ≠ .crashReceiver) :
    ∃ t ≥ start, r.action t = .deliver m := by
  by_contra! never
  have park : ∀ d, (r.state (start + d)).receiver = .ready u m := by
    intro d
    induction d with
    | zero => exact ready
    | succ d ih =>
      exact ready_persists (r.step (start + d)) ih
        (noCrash _ (Nat.le_add_right _ _)) (never _ (Nat.le_add_right _ _))
  obtain ⟨t, ht, hd⟩ := r.deliver_parked fair (start := start) fun j hj => by
    simpa [Nat.add_sub_of_le hj] using park (j - start)
  exact never t ht hd

private theorem crash_receiver_persists {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (crashed : s.receiver = .crashed) (noRecover : a ≠ .recoverReceiver) :
    s'.receiver = .crashed := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onForward, State.onNeed, State.onData, Receiver.clean, crashed]
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | exact crashed
  | sendAck up => contradiction
  | submit => split <;> exact crashed
  | deliver _ _ mode => simp [crashed] at mode
  | recoverReceiver => exact (noRecover rfl).elim
  | crashReceiver => rfl
  | _ => exact crashed

private theorem crash_sender_persists {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (crashed : s.sender = .crashed) (noRecover : a ≠ .recoverSender) :
    s'.sender = .crashed := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases h : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, h, crashed] <;>
      split <;> first | rfl | exact crashed
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck, crashed]
  | choose idle => simp [crashed] at idle
  | sendNeed _ mode | sendData _ _ mode => simp [crashed] at mode
  | sendCleanup _ up => contradiction
  | submit | sendAck => split <;> exact crashed
  | recoverSender => exact (noRecover rfl).elim
  | crashSender => rfl
  | _ => exact crashed

/-- On a fair run, a suffix with no recovery has both endpoints up and no
further crashes, as required when applying a post-recovery progress result. -/
theorem Run.up_after_last_recovery (r : Run M) (fair : EndpointFair r) {start}
    (noSender : ∀ t ≥ start, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ start, r.action t ≠ .recoverReceiver) :
    ∀ t ≥ start, (r.state t).sender ≠ .crashed ∧ (r.state t).receiver ≠ .crashed := by
  intro t ht
  constructor
  · intro crashed
    have park : ∀ d, (r.state (t + d)).sender = .crashed := by
      intro d
      induction d with
      | zero => exact crashed
      | succ d ih =>
        exact crash_sender_persists (r.step (t + d)) ih (noSender _ (by omega))
    have enabled : ∀ j ≥ t, (r.state j).sender = .crashed := fun j hj => by
      simpa [Nat.add_sub_of_le hj] using park (j - t)
    obtain ⟨j, hj, event⟩ := fair.recoverSender ⟨t, enabled⟩ t
    exact noSender j (ht.trans hj) event
  · intro crashed
    have park : ∀ d, (r.state (t + d)).receiver = .crashed := by
      intro d
      induction d with
      | zero => exact crashed
      | succ d ih =>
        exact crash_receiver_persists (r.step (t + d)) ih (noReceiver _ (by omega))
    have enabled : ∀ j ≥ t, (r.state j).receiver = .crashed := fun j hj => by
      simpa [Nat.add_sub_of_le hj] using park (j - t)
    obtain ⟨j, hj, event⟩ := fair.recoverReceiver ⟨t, enabled⟩ t
    exact noReceiver j (ht.trans hj) event


/-- A pending head and its stable receiver UID force arbitrarily late copies
of the same data packet to be received. -/
theorem Run.data_parked (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u} {item : Submission M}
    (park : ∀ t ≥ start, (r.state t).sender = .data u ∧ (r.state t).pending.head? = some item) :
    Cofinal (fun t => ∃ k, r.action t = .receiveForward ⟨k, .data u item.message⟩) := by
  apply channel.forwardLoss
  intro cut
  obtain ⟨t, ht, u', m', h⟩ := endpoint.data
    ⟨start, fun t ht => ⟨u, item, park t ht⟩⟩ (max cut start)
  have same : ∀ {s s' : State M}, Step t s (.sendForward (.data u' m')) s' →
      s.sender = .data u → s.pending.head? = some item → u' = u ∧ m' = item.message := by
    intro s s' step sender head
    cases step with
    | sendData _ _ before origin =>
      exact ⟨Sender.data.inj (before.symm.trans sender),
        congrArg Submission.message (Option.some.inj (origin.symm.trans head))⟩
  have step := r.step t
  rw [h] at step
  obtain ⟨mode, head⟩ := park t ((le_max_right cut start).trans ht)
  obtain ⟨hu, hm⟩ := same step mode head
  exact ⟨t, (le_max_left cut start).trans ht, by simpa [hu, hm] using h⟩

/-- When the sender keeps issuing one request, finite duplication rules out
arbitrarily late arrivals of old request tags. -/
theorem Run.foreign_need_drained (r : Run M) (channel : ChannelFair r) {start v}
    (park : ∀ t ≥ start, (r.state t).sender = .need v) :
    ∃ bound, ∀ t ≥ bound, ∀ k v', r.action t = .receiveForward ⟨k, .need v'⟩ → v' = v := by
  obtain ⟨bound, drain⟩ := channel.forwardDrain start
  refine ⟨bound, fun t ht k v' recv => ?_⟩
  have cause := (r.forwardCause _ _ recv).2
  have old := drain t _ ht recv
  have same : ∀ {s s' : State M}, Step k s (.sendForward (.need v')) s' →
      s.sender = .need v → v' = v := by
    intro s s' step sender
    cases step with
    | sendNeed _ before => exact Sender.need.inj (before.symm.trans sender)
  have step := r.step k
  rw [cause] at step
  exact same step (park _ old)

theorem Run.no_crashes_after_last_recovery (r : Run M) (fair : EndpointFair r) {start}
    (noSender : ∀ t ≥ start, r.action t ≠ .recoverSender)
    (noReceiver : ∀ t ≥ start, r.action t ≠ .recoverReceiver) :
    ∀ t ≥ start, r.action t ≠ .crashSender ∧ r.action t ≠ .crashReceiver := by
  intro t ht
  have up := r.up_after_last_recovery fair noSender noReceiver (t + 1) (by omega)
  constructor
  · intro crash
    have crashed : ∀ {s s' : State M}, Step t s .crashSender s' → s'.sender = .crashed := by
      intro s s' step
      cases step
      rfl
    have step := r.step t
    rw [crash] at step
    exact up.1 (crashed step)
  · intro crash
    have crashed : ∀ {s s' : State M}, Step t s .crashReceiver s' → s'.receiver = .crashed := by
      intro s s' step
      cases step
      rfl
    have step := r.step t
    rw [crash] at step
    exact up.2 (crashed step)


private theorem cleanup_delta {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (up : s.sender ≠ .crashed) :
    s.cleanups <+: s'.cleanups ∨
      ∃ u tail, s.cleanups = u :: tail ∧ a = .sendForward (.cleanup u) ∧ s'.cleanups = tail := by
  cases step with
  | sendCleanup u _ head =>
    have eq : s.cleanups = u :: s.cleanups.tail := by
      cases h : s.cleanups <;> simp_all
    exact Or.inr ⟨u, s.cleanups.tail, eq, rfl, by simp⟩
  | receiveBackward p =>
    left
    rcases p with ⟨_, p⟩
    cases p with
    | accept u v =>
      simp only [State.onBackward, State.onAccept, up, ↓reduceIte]
      split
      · exact ⟨[], by simp⟩
      · split
        · exact ⟨[], by simp⟩
        · exact List.prefix_append _ _
    | ack u =>
      simp only [State.onBackward, State.onAck, up, ↓reduceIte]
      exact List.prefix_append _ _
  | receiveForward p =>
    left
    rcases p with ⟨_, p⟩
    cases p <;> cases receiver : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, receiver] <;>
      split <;> simp
  | sendAck | submit => split <;> exact Or.inl ⟨[], by simp⟩
  | recoverSender => contradiction
  | _ => exact Or.inl ⟨[], by simp⟩

private theorem cleanup_receipt {t : Nat} {s s' : State M} {u}
    (step : Step t s (.sendForward (.cleanup u)) s') :
    ∃ tail, s.cleanups = u :: tail ∧ s'.cleanups = tail := by
  cases step with
  | sendCleanup _ _ head =>
    have eq : s.cleanups = u :: s.cleanups.tail := by
      cases h : s.cleanups <;> simp_all
    exact ⟨s.cleanups.tail, eq, by simp⟩

/-- A queued cleanup is sent on an up suffix. Later arrivals cannot move
ahead of it in the cleanup queue. -/
theorem Run.cleanup_served (r : Run M) (fair : EndpointFair r) {start u}
    (up : ∀ t ≥ start, (r.state t).sender ≠ .crashed)
    (queued : u ∈ (r.state start).cleanups) :
    ∃ t ≥ start, r.action t = .sendForward (.cleanup u) := by
  classical
  obtain ⟨front, tail, cut⟩ := List.append_of_mem queued
  suffices aux : ∀ n t, start ≤ t → ∀ (front : List Nat), front.length = n →
      front ++ [u] <+: (r.state t).cleanups →
      ∃ j ≥ t, r.action j = .sendForward (.cleanup u) by
    obtain ⟨j, hj, send⟩ := aux front.length start le_rfl front rfl
      ⟨tail, by simpa [List.append_assoc] using cut.symm⟩
    exact ⟨j, hj, send⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht front size pref
    have wait : ∀ d, (∀ i, t ≤ i → i < t + d →
          ∀ v, r.action i ≠ .sendForward (.cleanup v)) →
        front ++ [u] <+: (r.state (t + d)).cleanups := by
      intro d
      induction d with
      | zero => exact fun _ => pref
      | succ d hd =>
        intro quiet
        have prefix' := hd fun i hi hlt => quiet i hi (by omega)
        rcases cleanup_delta (r.step (t + d)) (up _ (by omega)) with h | ⟨v, _, _, hv, _⟩
        · exact prefix'.trans h
        · exact (quiet (t + d) (by omega) (by omega) v hv).elim
    have scheduled : ∃ j ≥ t, ∃ v, r.action j = .sendForward (.cleanup v) := by
      by_contra! never
      have enabled : ∀ j ≥ t, (r.state j).sender ≠ .crashed ∧ (r.state j).cleanups ≠ [] := by
        intro j hj
        refine ⟨up j (ht.trans hj), ?_⟩
        have p := wait (j - t) fun i hi _ => never i hi
        rw [Nat.add_sub_of_le hj] at p
        intro nil
        simp [nil] at p
      obtain ⟨j, hj, v, send⟩ := fair.cleanup ⟨t, enabled⟩ t
      exact never j hj v send
    have existsOffset : ∃ d, ∃ v, r.action (t + d) = .sendForward (.cleanup v) := by
      obtain ⟨j, hj, v, send⟩ := scheduled
      exact ⟨j - t, v, by simpa [Nat.add_sub_of_le hj] using send⟩
    let d := Nat.find existsOffset
    have first : ∃ v, r.action (t + d) = .sendForward (.cleanup v) :=
      Nat.find_spec existsOffset
    obtain ⟨v, send⟩ := first
    have p := wait d (fun i hi hlt w hw => by
      have witness : ∃ w, r.action (t + (i - t)) = .sendForward (.cleanup w) :=
        ⟨w, by simpa [Nat.add_sub_of_le hi] using hw⟩
      exact (not_lt_of_ge (Nat.find_min' existsOffset witness)) (by omega))
    have step := r.step (t + d)
    rw [send] at step
    obtain ⟨rest, current, after⟩ := cleanup_receipt step
    rw [current] at p
    cases front with
    | nil =>
      have same : u = v := by simpa using p
      exact ⟨t + d, by omega, same ▸ send⟩
    | cons h front =>
      have restPrefix : front ++ [u] <+: rest := (List.cons_prefix_cons.mp p).2
      have next : front ++ [u] <+: (r.state (t + d + 1)).cleanups := by rwa [after]
      obtain ⟨j, hj, event⟩ := ih front.length (by simp at size; omega)
        (t + d + 1) (by omega) front rfl next
      exact ⟨j, by omega, event⟩


/-- A stale accept session cannot permanently block a sender's request.
For a matching tag the reply moves the sender to data mode. For a stale
tag the reply enqueues cleanup, which the fair sender and link eventually
send back to the receiver. -/
theorem Run.dislodge_accept (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u v w}
    (need : ∀ t ≥ start, (r.state t).sender = .need w)
    (park : ∀ t ≥ start, (r.state t).receiver = .accept u v) : False := by
  have replies := r.accept_parked endpoint channel park
  by_cases matchTag : v = w
  · subst v
    obtain ⟨t, ht, k, event⟩ := replies start
    have effect : ∀ {s s' : State M},
        Step t s (.receiveBackward ⟨k, .accept u w⟩) s' →
        s.sender = .need w → s'.sender = .data u := by
      intro s s' step mode
      cases step
      simp [State.onBackward, State.onAccept, mode]
    have step := r.step t
    rw [event] at step
    have impossible := (need (t + 1) (by omega)).symm.trans (effect step (need t ht))
    contradiction
  · have sent : Cofinal (fun t => r.action t = .sendForward (.cleanup u)) := by
      intro cut
      obtain ⟨t, ht, k, event⟩ := replies (max cut start)
      have fromStart := (le_max_right cut start).trans ht
      have effect : ∀ {s s' : State M},
          Step t s (.receiveBackward ⟨k, .accept u v⟩) s' →
          s.sender = .need w → u ∈ s'.cleanups := by
        intro s s' step mode
        cases step
        simp [State.onBackward, State.onAccept, mode, Ne.symm matchTag]
      have step := r.step t
      rw [event] at step
      obtain ⟨j, hj, send⟩ := r.cleanup_served endpoint (start := t + 1)
        (fun j hj => by rw [need j (by omega)]; simp)
        (effect step (need t fromStart))
      exact ⟨j, by have := (le_max_left cut start).trans ht; omega, send⟩
    obtain ⟨t, ht, k, event⟩ := channel.forwardLoss (.cleanup u) sent start
    have effect : ∀ {s s' : State M}, Step t s (.receiveForward ⟨k, .cleanup u⟩) s' →
        s.receiver = .accept u v → s'.receiver = .idle := by
      intro s s' step mode
      cases step
      simp [State.onForward, Receiver.clean, mode]
    have step := r.step t
    rw [event] at step
    have impossible := (park (t + 1) (by omega)).symm.trans (effect step (park t ht))
    contradiction

end DistributedAlgorithms.IOA.DataLink.FivePacketHandshake
