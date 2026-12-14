import DistributedAlgorithms.IOA.FivePacketHandshake
import Mathlib.Order.Monotone.Basic

namespace DistributedAlgorithms.IOA.DataLink.FivePacketHandshake

variable {M : Type}

def Receiver.phase : Receiver M → Nat
  | .accept _ _ => 0
  | .ready _ _ => 1
  | .ack _ => 2
  | .idle | .crashed => 3

def State.receiverRank (s : State M) : Nat :=
  4 * s.receiverUID + s.receiver.phase

def Receiver.session : Receiver M → Option Nat
  | .accept u _ | .ready u _ | .ack u => some u
  | .idle | .crashed => none

private theorem rank_mono_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') : s.receiverRank ≤ s'.receiverRank := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases hr : s.receiver <;>
      simp [State.onForward, State.onData, State.onNeed, State.receiverRank,
        Receiver.clean, Receiver.last, Receiver.phase, hr] <;>
      (try split) <;> (try simp_all) <;> (first | omega | grind)
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | simp [State.receiverRank]
  | sendAck => split <;> rfl
  | submit => split <;> rfl
  | deliver _ _ mode => simp [State.receiverRank, Receiver.phase, mode]
  | crashReceiver => cases hr : s.receiver <;> simp [State.receiverRank, Receiver.phase, hr]
  | recoverReceiver mode => simp [State.receiverRank, Receiver.phase, mode]
  | _ => rfl

theorem Run.receiverRank_mono (r : Run M) : Monotone (fun t => (r.state t).receiverRank) :=
  monotone_nat_of_le_succ fun t => rank_mono_step (r.step t)

private theorem session_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') (old : ∀ u, s.receiver.session = some u → s.receiverUID = u + 1) :
    ∀ u, s'.receiver.session = some u → s'.receiverUID = u + 1 := by
  intro u
  cases step with
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases hr : s.receiver <;>
      simp [State.onForward, State.onData, State.onNeed, Receiver.clean, Receiver.last,
        Receiver.session, hr] at old ⊢ <;>
      grind
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck] <;>
      repeat' first | split | exact old u
  | sendAck => split <;> exact old u
  | submit => split <;> exact old u
  | deliver _ _ mode => simpa [mode, Receiver.session] using old u
  | crashReceiver | recoverReceiver => simp [Receiver.session]
  | _ => exact old u

theorem Run.session_uid (r : Run M) (t u : Nat)
    (h : (r.state t).receiver.session = some u) : (r.state t).receiverUID = u + 1 := by
  induction t generalizing u with
  | zero => simp [r.start, State.initial, Receiver.session] at h
  | succ t ih => exact session_step (r.step t) ih u h

theorem Run.accept_before_delivery (r : Run M) {i j u v m}
    (accept : (r.state i).receiver = .accept u v)
    (ready : (r.state j).receiver = .ready u m) : i < j := by
  have hi := r.session_uid i u (by simp [accept, Receiver.session])
  have hj := r.session_uid j u (by simp [ready, Receiver.session])
  have hlt : (r.state i).receiverRank < (r.state j).receiverRank := by
    simp [State.receiverRank, Receiver.phase, accept, ready, hi, hj]
  exact (not_le.mp fun h => (not_lt_of_ge (r.receiverRank_mono h)) hlt)

private theorem ready_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u m} (after : s'.receiver = .ready u m) :
    s.receiver = .ready u m ∨ ∃ k, a = .receiveForward ⟨k, .data u m⟩ := by
  cases step with
  | receiveForward p =>
    rcases p with ⟨k, p⟩
    cases p <;> cases h : s.receiver <;>
      simp [State.onForward, State.onData, State.onNeed, Receiver.clean, Receiver.last, h]
        at after ⊢ <;> grind
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p <;> simp [State.onBackward, State.onAccept, State.onAck] at after <;>
      repeat' first | split at after | exact Or.inl after
  | sendAck | submit => split at after <;> exact Or.inl after
  | deliver | crashReceiver | recoverReceiver => contradiction
  | _ => exact Or.inl after

theorem Run.ready_has_data (r : Run M) {t u m} (ready : (r.state t).receiver = .ready u m) :
    ∃ k j, k < j ∧ j < t ∧ r.action k = .sendForward (.data u m) := by
  induction t with
  | zero => simp [r.start, State.initial] at ready
  | succ t ih =>
    rcases ready_step (r.step t) ready with old | ⟨k, hr⟩
    · obtain ⟨k, j, hk, hj, hdata⟩ := ih old
      exact ⟨k, j, hk, by omega, hdata⟩
    · obtain ⟨hk, hdata⟩ := r.forwardCause _ _ hr
      exact ⟨k, t, hk, Nat.lt_succ_self _, hdata⟩


private theorem sender_data_step {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') {u} (after : s'.sender = .data u) :
    s.sender = .data u ∨ ∃ k v, a = .receiveBackward ⟨k, .accept u v⟩ := by
  cases step with
  | receiveBackward p =>
    rcases p with ⟨k, p⟩
    cases p with
    | accept u' v =>
      simp only [State.onBackward, State.onAccept] at after
      split at after
      · exact Or.inl after
      split at after
      · cases after
        exact Or.inr ⟨k, v, rfl⟩
      · split at after <;> exact Or.inl after
    | ack u' =>
      simp only [State.onBackward, State.onAck] at after
      split at after
      · exact Or.inl after
      split at after
      · contradiction
      · exact Or.inl after
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases h : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, h] at after <;>
      first | exact Or.inl after | split at after <;> exact Or.inl after
  | sendAck | submit => split at after <;> exact Or.inl after
  | choose | crashSender | recoverSender => contradiction
  | _ => exact Or.inl after

private theorem step_accept_mode {t : Nat} {s s' : State M} {u v}
    (step : Step t s (.sendBackward (.accept u v)) s') : s.receiver = .accept u v := by
  cases step with
  | sendAccept _ _ mode => exact mode

theorem Run.sender_data_has_accept (r : Run M) {t u} (mode : (r.state t).sender = .data u) :
    ∃ k v, k < t ∧ (r.state k).receiver = .accept u v := by
  induction t with
  | zero => simp [r.start, State.initial] at mode
  | succ t ih =>
    rcases sender_data_step (r.step t) mode with prior | ⟨k, v, hr⟩
    · obtain ⟨k, v, hk, hm⟩ := ih prior
      exact ⟨k, v, by omega, hm⟩
    · obtain ⟨hk, ha⟩ := r.backwardCause _ _ hr
      have step := r.step k
      rw [ha] at step
      exact ⟨k, v, Nat.lt_succ_of_lt hk, step_accept_mode step⟩

private theorem step_queue {t : Nat} {s s' : State M} {a : Action M}
    (step : Step t s a s') :
    (s'.pending = s.pending ∧ ∀ u, (s.sender = .data u ∨ s.sender = .crashed) →
      (s'.sender = .data u ∨ s'.sender = .crashed)) ∨
    (∃ m, a = .submit m ∧ s'.pending = s.pending ++ [⟨t, m⟩] ∧ s'.sender = s.sender) ∨
    s'.pending = s.pending.drop 1 ∨ s'.pending = [] := by
  cases step with
  | submit m =>
    split
    · exact Or.inl ⟨rfl, fun _ h => h⟩
    · exact Or.inr (Or.inl ⟨m, rfl, rfl, rfl⟩)
  | choose idle =>
    exact Or.inl ⟨rfl, by simp [idle]⟩
  | receiveBackward p =>
    rcases p with ⟨_, p⟩
    cases p with
    | accept u v =>
      simp only [State.onBackward, State.onAccept]
      split
      · exact Or.inl ⟨rfl, fun _ h => h⟩
      split
      · rename_i need
        exact Or.inl ⟨rfl, by simp [need]⟩
      · split <;> exact Or.inl ⟨rfl, fun _ h => h⟩
    | ack u =>
      simp only [State.onBackward, State.onAck]
      split
      · exact Or.inl ⟨rfl, fun _ h => h⟩
      · split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl ⟨rfl, fun _ h => h⟩
  | receiveForward p =>
    rcases p with ⟨_, p⟩
    cases p <;> cases h : s.receiver <;>
      simp [State.onForward, State.onNeed, State.onData, Receiver.last, h] <;>
      split <;> simp
  | recoverSender => exact Or.inr (Or.inr (Or.inr rfl))
  | crashSender => exact Or.inl ⟨rfl, fun _ _ => Or.inr rfl⟩
  | sendAck => split <;> exact Or.inl ⟨rfl, fun _ h => h⟩
  | _ => exact Or.inl ⟨rfl, fun _ h => h⟩


theorem Run.pending_origin (r : Run M) (t : Nat) {item : Submission M}
    (pending : item ∈ (r.state t).pending) :
    item.submittedAt < t ∧ r.action item.submittedAt = .submit item.message := by
  induction t with
  | zero => simp [r.start, State.initial] at pending
  | succ t ih =>
    rcases step_queue (r.step t) with ⟨heq, _⟩ | ⟨m, hm, heq, _⟩ | heq | heq
    · rw [heq] at pending
      exact ⟨Nat.lt_succ_of_lt (ih pending).1, (ih pending).2⟩
    · rw [heq, List.mem_append, List.mem_singleton] at pending
      rcases pending with old | rfl
      · exact ⟨Nat.lt_succ_of_lt (ih old).1, (ih old).2⟩
      · exact ⟨Nat.lt_succ_self _, hm⟩
    · rw [heq] at pending
      obtain ⟨lt, origin⟩ := ih (List.mem_of_mem_drop pending)
      exact ⟨Nat.lt_succ_of_lt lt, origin⟩
    · simp [heq] at pending

theorem Run.pending_order (r : Run M) (t : Nat) :
    (r.state t).pending.Pairwise (fun a b => a.submittedAt < b.submittedAt) := by
  induction t with
  | zero => simp [r.start, State.initial]
  | succ t ih =>
    rcases step_queue (r.step t) with ⟨heq, _⟩ | ⟨m, _, heq, _⟩ | heq | heq
    · rwa [heq]
    · rw [heq, List.pairwise_append]
      exact ⟨ih, by simp, by simpa using fun a ha => (r.pending_origin t ha).1⟩
    · rw [heq]
      exact ih.sublist (List.drop_sublist _ _)
    · simp [heq]

private theorem mem_of_head {xs : List (Submission M)} {item : Submission M}
    (head : xs.head? = some item) : item ∈ xs := by
  cases xs <;> simp_all

private theorem head_ticket {items : List (Submission M)} {item : Submission M}
    (head : items.head? = some item)
    (order : items.Pairwise (fun a b => a.submittedAt < b.submittedAt)) :
    ∀ other ∈ items, item.submittedAt ≤ other.submittedAt ∧
      (item.submittedAt = other.submittedAt → other = item) := by
  cases items with
  | nil => contradiction
  | cons h items =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst h
    intro other mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨le_rfl, fun _ => rfl⟩
    · have lt := List.pairwise_cons.mp order |>.1 other tail
      exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩

private theorem later_ticket (r : Run M) {t u : Nat} {item : Submission M}
    (mode : (r.state t).sender = .data u) (head : (r.state t).pending.head? = some item) :
    ∀ d other, other ∈ (r.state (t + d)).pending →
      item.submittedAt ≤ other.submittedAt ∧
        (item.submittedAt = other.submittedAt →
          (r.state (t + d)).pending.head? = some item ∧
          ((r.state (t + d)).sender = .data u ∨ (r.state (t + d)).sender = .crashed)) := by
  have old : item.submittedAt < t := (r.pending_origin t (mem_of_head head)).1
  intro d
  induction d with
  | zero =>
    intro other hm
    exact ⟨(head_ticket head (r.pending_order t) other hm).1, fun _ => ⟨head, Or.inl mode⟩⟩
  | succ d ih =>
    intro other hm
    rw [Nat.add_succ] at hm ⊢
    rcases step_queue (r.step (t + d)) with ⟨heq, hmodes⟩ | ⟨m, _, heq, hmodes⟩ | heq | heq
    · rw [heq] at hm
      exact ⟨(ih other hm).1, fun eq => by
        obtain ⟨hhead, hmode⟩ := (ih other hm).2 eq
        exact ⟨by simpa [heq] using hhead, hmodes u hmode⟩⟩
    · rw [heq, List.mem_append, List.mem_singleton] at hm
      rcases hm with prev | rfl
      · exact ⟨(ih other prev).1, fun eq => by
          obtain ⟨hhead, hmode⟩ := (ih other prev).2 eq
          refine ⟨?_, by simpa [hmodes] using hmode⟩
          rw [heq]
          cases hlist : (r.state (t + d)).pending <;> simp_all⟩
      · exact ⟨by change item.submittedAt ≤ t + d; omega, fun eq => by simp at eq; omega⟩
    · rw [heq] at hm
      have prev := List.mem_of_mem_drop hm
      exact ⟨(ih other prev).1, fun eq => by
        have hhead := ((ih other prev).2 eq).1
        have order := r.pending_order (t + d)
        cases hlist : (r.state (t + d)).pending with
        | nil => simp [hlist] at hm
        | cons h tail =>
          rw [hlist] at hhead order hm
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst h
          have lt := (List.pairwise_cons.mp order).1 other hm
          exact (lt.ne eq).elim⟩
    · simp [heq] at hm

private theorem step_data_mode {t : Nat} {s s' : State M} {u m}
    (step : Step t s (.sendForward (.data u m)) s') :
    ∃ item, s.sender = .data u ∧ s.pending.head? = some item ∧ item.message = m := by
  cases step with
  | sendData _ item mode head => exact ⟨item, mode, head, rfl⟩

private theorem Run.data_ticket_order (r : Run M) {i j u v : Nat} {a b : Submission M}
    (ordered : i ≤ j) (different : u ≠ v)
    (ma : (r.state i).sender = .data u) (hha : (r.state i).pending.head? = some a)
    (mb : (r.state j).sender = .data v) (hhb : (r.state j).pending.head? = some b) :
    a.submittedAt < b.submittedAt := by
  have hrs := later_ticket r ma hha (j - i) b
  have heq : i + (j - i) = j := Nat.add_sub_of_le ordered
  rw [heq] at hrs
  obtain ⟨le, strict⟩ := hrs (mem_of_head hhb)
  refine lt_of_le_of_ne le fun eq => ?_
  rcases (strict eq).2 with h | h <;> rw [mb] at h
  · exact different (Sender.data.inj h).symm
  · contradiction

private theorem step_delivery_mode {t : Nat} {s s' : State M} {m}
    (step : Step t s (.deliver m) s') :
    ∃ u, s.receiver = .ready u m ∧ s'.receiver = .ack u ∧ s'.receiverUID = s.receiverUID := by
  cases step with
  | deliver u _ mode => exact ⟨u, mode, rfl, rfl⟩

/-- Retain the physical causal witness and the original application position
for a visible delivery. -/
private structure DeliveryWitness (r : Run M) (t : Nat) (m : M) where
  uid : Nat
  sendAt : Nat
  item : Submission M
  before : sendAt < t
  mode : (r.state sendAt).sender = .data uid
  head : (r.state sendAt).pending.head? = some item
  message : item.message = m
  ready : (r.state t).receiver = .ready uid m
  ack : (r.state (t + 1)).receiver = .ack uid

private theorem Run.delivery_witness (r : Run M) {t m} (h : r.action t = .deliver m) :
    Nonempty (DeliveryWitness r t m) := by
  have step := r.step t
  rw [h] at step
  obtain ⟨u, ready, ack, _⟩ := step_delivery_mode step
  obtain ⟨k, j, hk, hj, data⟩ := r.ready_has_data ready
  have tx := r.step k
  rw [data] at tx
  obtain ⟨item, mode, head, message⟩ := step_data_mode tx
  exact ⟨⟨u, k, item, hk.trans hj, mode, head, message, ready, ack⟩⟩

private theorem Run.ordered_witness (r : Run M) {i j m n}
    (ij : i < j) (first : DeliveryWitness r i m) (second : DeliveryWitness r j n) :
    first.item.submittedAt < second.item.submittedAt := by
  have h₁ := r.session_uid (i + 1) first.uid (by simp [first.ack, Receiver.session])
  have h₂ := r.session_uid j second.uid (by simp [second.ready, Receiver.session])
  have hr := r.receiverRank_mono (Nat.succ_le_of_lt ij)
  simp only [State.receiverRank, first.ack, second.ready, h₁, h₂, Receiver.phase] at hr
  have uidOrder : first.uid < second.uid := by omega
  obtain ⟨a, v, ha, accept⟩ := r.sender_data_has_accept second.mode
  have h₃ := r.session_uid a second.uid (by simp [accept, Receiver.session])
  have after : i < a := by
    by_contra! early
    have rank := r.receiverRank_mono (show a ≤ i + 1 by omega)
    simp only [State.receiverRank, first.ack, accept, h₁, h₃, Receiver.phase] at rank
    omega
  exact r.data_ticket_order (first.before.le.trans (after.le.trans ha.le)) (ne_of_lt uidOrder)
    first.mode first.head second.mode second.head

private noncomputable def Run.chooseDeliveryWitness (r : Run M)
    (t : Nat) (h : ∃ m, r.action t = .deliver m) : DeliveryWitness r t (Classical.choose h) :=
  Classical.choice (r.delivery_witness (Classical.choose_spec h))

/-- The submission index associated with each visible delivery. -/
noncomputable def Run.deliveryOrigin (r : Run M) (t : Nat) : Nat := by
  classical
  exact if h : ∃ m, r.action t = .deliver m then
    (r.chooseDeliveryWitness t h).item.submittedAt else 0

/-- A protected session identifies the origin of its delivered payload even
when the same payload was submitted at different times. -/
theorem Run.deliveryOrigin_of_head (r : Run M) {t u : Nat} {item : Submission M}
    (delivers : r.action t = .deliver item.message)
    (ready : (r.state t).receiver = .ready u item.message)
    (unique : ∀ k other, k < t → (r.state k).sender = .data u →
      (r.state k).pending.head? = some other → other = item) :
    r.deliveryOrigin t = item.submittedAt := by
  classical
  let h : ∃ m, r.action t = .deliver m := ⟨item.message, delivers⟩
  let w := r.chooseDeliveryWitness t h
  have msg := Action.deliver.inj ((Classical.choose_spec h).symm.trans delivers)
  have uid := (Receiver.ready.inj (w.ready.symm.trans (msg.symm ▸ ready))).1
  have same := unique w.sendAt w.item w.before (uid ▸ w.mode) w.head
  exact (dite_eq_left h).trans (congrArg Submission.submittedAt same)

/-- The delivery origins are earlier submissions with the same payload and
are strictly ordered, even across crashes and repeated values. -/
theorem Run.deliveryOrigin_ordered (r : Run M) :
    (∀ t m, r.action t = .deliver m →
      r.deliveryOrigin t < t ∧ r.action (r.deliveryOrigin t) = .submit m) ∧
    (∀ i j m n, i < j → r.action i = .deliver m → r.action j = .deliver n →
      r.deliveryOrigin i < r.deliveryOrigin j) := by
  classical
  constructor
  · intro t m hd
    let h : ∃ m, r.action t = .deliver m := ⟨m, hd⟩
    have hm : Classical.choose h = m :=
      Action.deliver.inj ((Classical.choose_spec h).symm.trans hd)
    have src := r.pending_origin (r.chooseDeliveryWitness t h).sendAt (mem_of_head (r.chooseDeliveryWitness t h).head)
    have msg := (r.chooseDeliveryWitness t h).message.trans hm
    rw [show r.deliveryOrigin t = (r.chooseDeliveryWitness t h).item.submittedAt by simp [Run.deliveryOrigin, h]]
    exact ⟨src.1.trans (r.chooseDeliveryWitness t h).before, by simpa [msg] using src.2⟩
  · intro i j m n hij hi hj
    let oi : ∃ m, r.action i = .deliver m := ⟨m, hi⟩
    let oj : ∃ m, r.action j = .deliver m := ⟨n, hj⟩
    simpa only [Run.deliveryOrigin, dite_eq_left oi, dite_eq_left oj] using
      r.ordered_witness hij (r.chooseDeliveryWitness i oi) (r.chooseDeliveryWitness j oj)

/-- Every application delivery has a distinct earlier submission, and these
witnesses are in submission order even across crashes and repeated values. -/
theorem Run.ordered_delivery (r : Run M) :
    ∃ origin : Nat → Nat,
      (∀ t m, r.action t = .deliver m → origin t < t ∧ r.action (origin t) = .submit m) ∧
      (∀ i j m n, i < j → r.action i = .deliver m → r.action j = .deliver n →
        origin i < origin j) :=
  ⟨r.deliveryOrigin, r.deliveryOrigin_ordered⟩

end DistributedAlgorithms.IOA.DataLink.FivePacketHandshake
