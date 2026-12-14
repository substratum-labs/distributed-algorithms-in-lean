import DistributedAlgorithms.IOA.DataLink
import Mathlib.Data.List.Infix
import Mathlib.Order.Monotone.Basic

/-! Stenning's stop-and-wait link with unbounded sequence numbers. -/

namespace DistributedAlgorithms.IOA.DataLink.Stenning

variable {M : Type}

abbrev Packet (M : Type) := Nat × M

structure State (M : Type) where
  inputs : List M
  acknowledged : Nat
  accepted : List M
  outputs : List M
  dataWire : List (Occurrence (Packet M))
  ackWire : List (Occurrence Nat)

def State.empty : State M := ⟨[], 0, [], [], [], []⟩

inductive Action (M : Type)
  | submit (msg : M)
  | deliver (msg : M)
  | sendData (packet : Packet M)
  | receiveData (packet : Occurrence (Packet M))
  | sendAck (count : Nat)
  | receiveAck (packet : Occurrence Nat)
  | loseData
  | loseAck
  | idle

/-- A sender retransmits the first unacknowledged input. A receiver only
accepts its next sequence number, and acknowledges the length of its accepted
prefix. Application delivery is a separate receiver action. -/
inductive Step (time : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step time s (.submit m) {s with inputs := s.inputs ++ [m]}
  | deliver (m : M) (ready : s.accepted[s.outputs.length]? = some m) :
      Step time s (.deliver m) {s with outputs := s.outputs ++ [m]}
  | sendData (m : M) (ready : s.inputs[s.acknowledged]? = some m) :
      Step time s (.sendData (s.acknowledged + 1, m))
        {s with dataWire := ⟨time, (s.acknowledged + 1, m)⟩ :: s.dataWire}
  | receiveData (packet : Occurrence (Packet M)) {wire : List (Occurrence (Packet M))}
      (take : Take packet s.dataWire wire) :
      Step time s (.receiveData packet) {s with
        dataWire := wire
        accepted := if packet.body.1 = s.accepted.length + 1 then s.accepted ++ [packet.body.2]
                    else s.accepted}
  | sendAck : Step time s (.sendAck s.accepted.length)
      {s with ackWire := ⟨time, s.accepted.length⟩ :: s.ackWire}
  | receiveAck (packet : Occurrence Nat) {wire : List (Occurrence Nat)} (take : Take packet s.ackWire wire) :
      Step time s (.receiveAck packet) {s with
        ackWire := wire
        acknowledged := if packet.body = s.acknowledged + 1 then packet.body else s.acknowledged}
  | loseData {packet : Occurrence (Packet M)} (before after : List (Occurrence (Packet M)))
      (split : s.dataWire = before ++ packet :: after) :
      Step time s .loseData {s with dataWire := before ++ after}
  | loseAck {packet : Occurrence Nat} (before after : List (Occurrence Nat))
      (split : s.ackWire = before ++ packet :: after) :
      Step time s .loseAck {s with ackWire := before ++ after}
  | idle : Step time s .idle s

structure Run (M : Type) where
  state : Nat → State M
  action : Nat → Action M
  start : state 0 = State.empty
  step : ∀ t, Step t (state t) (action t) (state (t + 1))

private theorem prefix_append_one {xs ys : List M} {m : M}
    (h : xs <+: ys) (atHead : ys[xs.length]? = some m) : xs ++ [m] <+: ys := by
  have bound : xs.length < ys.length :=
    List.getElem?_eq_some_iff.mp atHead |>.choose
  have value : ys[xs.length] = m :=
    List.getElem?_eq_some_iff.mp atHead |>.choose_spec
  simpa [value] using List.concat_get_prefix h bound

private theorem mem_after_loss {xs front back : List M} {lost x : M}
    (split : xs = front ++ lost :: back) (h : x ∈ front ++ back) : x ∈ xs := by
  rw [split]
  simp only [List.mem_append, List.mem_cons] at *
  exact h.elim Or.inl (fun hx => Or.inr (Or.inr hx))

/-- Both local sequence counters follow the delivered prefixes. Every
in-flight packet remains consistent with the current positional history. -/
structure Invariant (s : State M) : Prop where
  outputsAccepted : s.outputs <+: s.accepted
  acceptedInputs : s.accepted <+: s.inputs
  ackLower : s.acknowledged ≤ s.accepted.length
  ackUpper : s.accepted.length ≤ s.acknowledged + 1
  dataBound : ∀ p ∈ s.dataWire, 0 < p.body.1 ∧ p.body.1 ≤ s.acknowledged + 1
  dataValue : ∀ p ∈ s.dataWire, s.inputs[p.body.1 - 1]? = some p.body.2
  ackBound : ∀ p ∈ s.ackWire, p.body ≤ s.accepted.length

theorem Invariant.empty : Invariant (State.empty : State M) := by
  constructor <;> simp [State.empty]

theorem Step.invariant {time : Nat} {s next : State M} {a : Action M}
    (step : Step time s a next) (inv : Invariant s) : Invariant next := by
  cases step with
  | submit m =>
      refine { inv with
        acceptedInputs := inv.acceptedInputs.trans (List.prefix_append _ _)
        dataValue := ?_ }
      intro p hp
      have value := inv.dataValue p hp
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp value).choose]
      exact value
  | deliver m ready =>
      exact { inv with outputsAccepted := prefix_append_one inv.outputsAccepted ready }
  | sendData m ready =>
      refine { inv with dataBound := ?_, dataValue := ?_ }
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Nat.zero_lt_succ _, le_rfl⟩
        · exact inv.dataBound p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simpa using ready
        · exact inv.dataValue p hp
  | receiveData p take =>
      have bound := (inv.dataBound p take.mem).2
      have value := inv.dataValue p take.mem
      have dataBound := fun q h => inv.dataBound q (take.subset h)
      have dataValue := fun q h => inv.dataValue q (take.subset h)
      by_cases new : p.body.1 = s.accepted.length + 1
      · simp only [new, ↓reduceIte]
        rw [new, Nat.add_sub_cancel] at value
        have len : (s.accepted ++ [p.body.2]).length = s.accepted.length + 1 := by simp
        refine ⟨inv.outputsAccepted.trans (List.prefix_append _ _),
          prefix_append_one inv.acceptedInputs value, ?_, ?_, dataBound, dataValue, ?_⟩
        · rw [len]
          exact Nat.le_succ_of_le inv.ackLower
        · change (s.accepted ++ [p.body.2]).length ≤ s.acknowledged + 1
          rw [len]
          omega
        · intro q hq
          rw [len]
          exact Nat.le_succ_of_le (inv.ackBound q hq)
      · simp only [new, ↓reduceIte]
        exact { inv with dataBound := dataBound, dataValue := dataValue }
  | sendAck =>
      refine { inv with ackBound := ?_ }
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact le_rfl
      · exact inv.ackBound p hp
  | receiveAck p take =>
      have bound := inv.ackBound p take.mem
      have ackBound := fun q h => inv.ackBound q (take.subset h)
      by_cases new : p.body = s.acknowledged + 1
      · simp only [new, ↓reduceIte]
        refine ⟨inv.outputsAccepted, inv.acceptedInputs, new ▸ bound, ?_, ?_, inv.dataValue, ackBound⟩
        · change s.accepted.length ≤ s.acknowledged + 1 + 1
          have upper := inv.ackUpper
          omega
        · intro q hq
          change 0 < q.body.1 ∧ q.body.1 ≤ s.acknowledged + 1 + 1
          obtain ⟨pos, hqBound⟩ := inv.dataBound q hq
          exact ⟨pos, by omega⟩
      · simp only [new, ↓reduceIte]
        exact { inv with ackBound := ackBound }
  | loseData before after split =>
      exact { inv with
        dataBound := fun p h => inv.dataBound p (mem_after_loss split h)
        dataValue := fun p h => inv.dataValue p (mem_after_loss split h) }
  | loseAck before after split =>
      exact { inv with ackBound := fun p h => inv.ackBound p (mem_after_loss split h) }
  | idle => exact inv

theorem Run.invariant (r : Run M) (t : Nat) : Invariant (r.state t) := by
  induction t with
  | zero => rw [r.start]; exact Invariant.empty
  | succ t ih => exact (r.step t).invariant ih

/-- Safety is independent of fairness in either direction. -/
theorem Run.fifo_safety (r : Run M) (t : Nat) :
    (r.state t).outputs <+: (r.state t).inputs :=
  (r.invariant t).outputsAccepted.trans (r.invariant t).acceptedInputs

private structure Origins (action : Nat → Action M) (t : Nat) (s : State M) : Prop where
  data : ∀ p ∈ s.dataWire, p.sentAt < t ∧ action p.sentAt = .sendData p.body
  ack : ∀ p ∈ s.ackWire, p.sentAt < t ∧ action p.sentAt = .sendAck p.body

private theorem Step.origins {action : Nat → Action M}
    {t : Nat} {s next : State M} {a : Action M} (step : Step t s a next)
    (label : action t = a) (h : Origins action t s) : Origins action (t + 1) next := by
  have data p hp := let ⟨lt, eq⟩ := h.data p hp; And.intro (Nat.lt_succ_of_lt lt) eq
  have ack p hp := let ⟨lt, eq⟩ := h.ack p hp; And.intro (Nat.lt_succ_of_lt lt) eq
  cases step with
  | sendData =>
      refine ⟨?_, ack⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.lt_succ_self _, label⟩
      · exact data p hp
  | sendAck =>
      refine ⟨data, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.lt_succ_self _, label⟩
      · exact ack p hp
  | receiveData p take => exact ⟨fun q hq => data q (take.subset hq), ack⟩
  | receiveAck p take => exact ⟨data, fun q hq => ack q (take.subset hq)⟩
  | loseData _ _ split => exact ⟨fun q hq => data q (mem_after_loss split hq), ack⟩
  | loseAck _ _ split => exact ⟨data, fun q hq => ack q (mem_after_loss split hq)⟩
  | submit | deliver | idle => exact ⟨data, ack⟩

private theorem Run.origins (r : Run M) (t : Nat) : Origins r.action t (r.state t) := by
  induction t with
  | zero => rw [r.start]; constructor <;> simp [State.empty]
  | succ t ih => exact (r.step t).origins rfl ih

theorem Run.receiveData_origin (r : Run M) {t : Nat} {p : Occurrence (Packet M)}
    (h : r.action t = .receiveData p) :
    p.sentAt < t ∧ r.action p.sentAt = .sendData p.body := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step with
  | receiveData _ take => exact (r.origins t).data p take.mem

theorem Run.receiveAck_origin (r : Run M) {t : Nat} {p : Occurrence Nat}
    (h : r.action t = .receiveAck p) :
    p.sentAt < t ∧ r.action p.sentAt = .sendAck p.body := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step with
  | receiveAck _ take => exact (r.origins t).ack p take.mem

private theorem Run.submitted (r : Run M) : Monotone fun t => (r.state t).inputs.length := by
  apply monotone_nat_of_le_succ
  intro t
  generalize ha : r.action t = a
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (ha ▸ r.step t)
  cases step <;> simp

private theorem Run.acknowledged (r : Run M) :
    Monotone fun t => (r.state t).acknowledged := by
  apply monotone_nat_of_le_succ
  intro t
  generalize ha : r.action t = a
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (ha ▸ r.step t)
  cases step with
  | receiveAck p take =>
      by_cases h : p.body = (r.state t).acknowledged + 1
      · simp [h]
      · simp [h]
  | _ => exact le_rfl

private theorem Run.accepted (r : Run M) : Monotone fun t => (r.state t).accepted.length := by
  apply monotone_nat_of_le_succ
  intro t
  generalize ha : r.action t = a
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (ha ▸ r.step t)
  cases step with
  | receiveData p take => split <;> simp
  | _ => exact le_rfl

private theorem Run.delivered (r : Run M) : Monotone fun t => (r.state t).outputs.length := by
  apply monotone_nat_of_le_succ
  intro t
  generalize ha : r.action t = a
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (ha ▸ r.step t)
  cases step <;> simp

/-- Endpoint fairness concerns three tasks. The acknowledgement task is
always enabled. The other two become enabled when local buffers are pending.
Physical fairness is separate for each direction. -/
structure Fair (r : Run M) : Prop where
  sender : ∀ start, (∀ t ≥ start, (r.state t).acknowledged < (r.state t).inputs.length) →
    ∃ t ≥ start, ∃ p, r.action t = .sendData p
  receiver : ∀ start, (∀ t ≥ start, (r.state t).outputs.length < (r.state t).accepted.length) →
    ∃ t ≥ start, ∃ m, r.action t = .deliver m
  acknowledgements : Cofinal (fun t => ∃ k, r.action t = .sendAck k)
  dataLoss : FairLoss (fun t => ∃ p, r.action t = .sendData p)
    (fun t p => r.action t = .receiveData p)
  ackLoss : FairLoss (fun t => ∃ k, r.action t = .sendAck k)
    (fun t p => r.action t = .receiveAck p)

private theorem Run.sendData_tag (r : Run M) {t : Nat} {p : Packet M}
    (h : r.action t = .sendData p) : p.1 = (r.state t).acknowledged + 1 := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step
  rfl

private theorem Run.sendAck_count (r : Run M) {t count : Nat}
    (h : r.action t = .sendAck count) : count = (r.state t).accepted.length := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step
  rfl

private theorem Run.accept_next (r : Run M) {t : Nat} {p : Occurrence (Packet M)}
    (h : r.action t = .receiveData p) (tag : p.body.1 = (r.state t).accepted.length + 1) :
    (r.state (t + 1)).accepted.length = p.body.1 := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step
  simp [tag]

private theorem Run.ack_next (r : Run M) {t : Nat} {p : Occurrence Nat}
    (h : r.action t = .receiveAck p) (tag : p.body = (r.state t).acknowledged + 1) :
    (r.state (t + 1)).acknowledged = p.body := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step
  simp [tag]

private theorem Run.deliver_next (r : Run M) {t : Nat} {m : M}
    (h : r.action t = .deliver m) :
    (r.state (t + 1)).outputs.length = (r.state t).outputs.length + 1 := by
  generalize hs : r.state (t + 1) = next
  have step := hs ▸ (h ▸ r.step t)
  cases step
  simp

/-- A receiver's accepted prefix is eventually known to the sender, even
if all earlier copies of the acknowledgement have been lost. -/
theorem Run.ack_catches_up (r : Run M) (fair : Fair r) {start k : Nat}
    (known : k ≤ (r.state start).accepted.length) :
    ∃ t ≥ start, k ≤ (r.state t).acknowledged := by
  by_contra failure
  have lag : ∀ t ≥ start, (r.state t).acknowledged < k := by
    intro t ht
    exact Nat.lt_of_not_ge (fun h => failure ⟨t, ht, h⟩)
  have stable : ∀ t ≥ start, (r.state t).accepted.length = k ∧
      (r.state t).acknowledged + 1 = k := by
    intro t ht
    have lower : k ≤ (r.state t).accepted.length := known.trans (r.accepted ht)
    have upper := (r.invariant t).ackUpper
    have behind := lag t ht
    omega
  obtain ⟨t, packet, ht, fresh, received⟩ := fair.ackLoss fair.acknowledgements start
  have count := r.sendAck_count (r.receiveAck_origin received).2
  have receivedCount : packet.body = k := count.trans (stable packet.sentAt fresh).1
  have next := r.ack_next received (receivedCount.trans (stable t ht).2.symm)
  exact failure ⟨t + 1, Nat.le_succ_of_le ht, by omega⟩

private theorem Run.accept_advances (r : Run M) (fair : Fair r) {start k : Nat}
    (known : k ≤ (r.state start).acknowledged) (pending : k < (r.state start).inputs.length) :
    ∃ t ≥ start, k + 1 ≤ (r.state t).accepted.length := by
  by_contra failure
  have stable : ∀ t ≥ start, (r.state t).acknowledged = k ∧
      (r.state t).accepted.length = k := by
    intro t ht
    have lower : k ≤ (r.state t).acknowledged := known.trans (r.acknowledged ht)
    have mid := (r.invariant t).ackLower
    have upper : (r.state t).accepted.length < k + 1 :=
      Nat.lt_of_not_ge (fun h => failure ⟨t, ht, h⟩)
    omega
  have sends : Cofinal fun t => ∃ p, r.action t = .sendData p := by
    intro cut
    obtain ⟨t, ht, h⟩ := fair.sender (max cut start) (by
      intro t ht
      have hstart := (le_max_right cut start).trans ht
      rw [(stable t hstart).1]
      exact pending.trans_le (r.submitted hstart))
    exact ⟨t, (le_max_left cut start).trans ht, h⟩
  obtain ⟨t, packet, ht, fresh, received⟩ := fair.dataLoss sends start
  have tag := r.sendData_tag (r.receiveData_origin received).2
  have expectedTag : packet.body.1 = (r.state t).accepted.length + 1 := by
    rw [tag, (stable packet.sentAt fresh).1, (stable t ht).2]
  have next := r.accept_next received expectedTag
  exact failure ⟨t + 1, Nat.le_succ_of_le ht, by rw [next, expectedTag, (stable t ht).2]⟩

/-- Every submitted occurrence is eventually placed in the receiver's buffer. -/
theorem Run.eventually_accept (r : Run M) (fair : Fair r) (start k : Nat)
    (pending : k < (r.state start).inputs.length) :
    ∃ t ≥ start, k < (r.state t).accepted.length := by
  induction k with
  | zero => exact r.accept_advances fair (Nat.zero_le _) pending
  | succ k ih =>
      obtain ⟨t, ht, prev⟩ := ih (by omega)
      obtain ⟨u, hu, known⟩ := r.ack_catches_up fair prev
      have hstart := ht.trans hu
      obtain ⟨v, hv, next⟩ := r.accept_advances fair known (pending.trans_le (r.submitted hstart))
      exact ⟨v, hstart.trans hv, next⟩

private theorem Run.output_advances (r : Run M) (fair : Fair r) {start k : Nat}
    (accepted : k < (r.state start).accepted.length) (earlier : k ≤ (r.state start).outputs.length) :
    ∃ t ≥ start, k < (r.state t).outputs.length := by
  by_contra failure
  have stable : ∀ t ≥ start, (r.state t).outputs.length = k := by
    intro t ht
    have lower : k ≤ (r.state t).outputs.length := earlier.trans (r.delivered ht)
    have upper : ¬ k < (r.state t).outputs.length := fun h => failure ⟨t, ht, h⟩
    omega
  obtain ⟨t, ht, m, output⟩ := fair.receiver start (by
    intro t ht
    rw [stable t ht]
    exact accepted.trans_le (r.accepted ht))
  have next := r.deliver_next output
  exact failure ⟨t + 1, Nat.le_succ_of_le ht, by rw [next, stable t ht]; omega⟩

/-- Input occurrence k is eventually delivered, including when multiple
submitted occurrences carry equal payloads. -/
theorem Run.eventually_deliver (r : Run M) (fair : Fair r) (start k : Nat)
    (pending : k < (r.state start).inputs.length) :
    ∃ t ≥ start, k < (r.state t).outputs.length := by
  obtain ⟨t, ht, accepted⟩ := r.eventually_accept fair start k pending
  suffices ∀ i ≤ k, ∃ u ≥ t, i < (r.state u).outputs.length by
    obtain ⟨u, hu, delivered⟩ := this k le_rfl
    exact ⟨u, ht.trans hu, delivered⟩
  intro i
  induction i with
  | zero =>
      intro _
      exact r.output_advances fair (Nat.zero_lt_of_lt accepted) (Nat.zero_le _)
  | succ i ih =>
      intro hik
      obtain ⟨u, hu, earlier⟩ := ih (by omega)
      have acceptedNow := accepted.trans_le (r.accepted hu)
      obtain ⟨v, hv, output⟩ := r.output_advances fair (hik.trans_lt acceptedNow) earlier
      exact ⟨v, hu.trans hv, output⟩

/-- Stenning implements the reliable FIFO service on every fair run. -/
theorem Run.reliable_fifo (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  ⟨r.fifo_safety, r.eventually_deliver fair⟩

/-- The abstract queue contains all submitted inputs after the delivered prefix. -/
def State.queue (s : State M) : List M := s.inputs.drop s.outputs.length

def Action.visible (a : Action M) : QueueAction M :=
  match a with
  | .submit m => .submit m
  | .deliver m => .deliver m
  | _ => .internal

/-- Project the exact externally visible action. Each physical event
leaves the abstract queue unchanged. -/
theorem Step.queue {time : Nat} {s next : State M} {a : Action M}
    (step : Step time s a next) (inv : Invariant s) :
    QueueStep s.queue a.visible next.queue := by
  have pendingPrefix := inv.outputsAccepted.trans inv.acceptedInputs
  cases step with
  | submit m =>
      change QueueStep s.queue (.submit m) ((s.inputs ++ [m]).drop s.outputs.length)
      rw [List.drop_append_of_le_length pendingPrefix.length_le]
      exact .submit _ _
  | deliver m ready =>
      obtain ⟨inAccepted, value⟩ := List.getElem?_eq_some_iff.mp ready
      have inInputs := inAccepted.trans_le inv.acceptedInputs.length_le
      have same : s.inputs[s.outputs.length] = m :=
        (inv.acceptedInputs.getElem inAccepted).symm.trans value
      change QueueStep (s.inputs.drop s.outputs.length) (.deliver m)
        (s.inputs.drop (s.outputs ++ [m]).length)
      rw [List.drop_eq_getElem_cons inInputs, same]
      simpa using QueueStep.deliver (s.inputs.drop (s.outputs.length + 1)) m
  | _ => exact .internal _

/-- Every legal run projects to a legal abstract FIFO queue run, from
the empty queue, at all cuts. -/
theorem Run.queue_refinement (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue :=
  ⟨by rw [r.start]; rfl, fun t => (r.step t).queue (r.invariant t)⟩

end DistributedAlgorithms.IOA.DataLink.Stenning
