import DistributedAlgorithms.IOA.Stenning

/-! Alternating Bit over two lossy, duplicating, order-preserving channels. -/

namespace DistributedAlgorithms.IOA.DataLink.AlternatingBit

variable {M : Type}

def tag (n : Nat) : Bool := n % 2 == 1

abbrev Packet (M : Type) := Bool × M

/-- The histories and the acknowledged position represent the two local
queues. Only the parity of that position or of the accepted history length
participates in a packet guard. -/
structure State (M : Type) where
  inputs : List M
  acknowledged : Nat
  accepted : List M
  outputs : List M
  dataWire : List (Occurrence (Packet M))
  ackWire : List (Occurrence Bool)

def State.empty : State M := ⟨[], 0, [], [], [], []⟩

inductive Action (M : Type)
  | submit (msg : M)
  | deliver (msg : M)
  | sendData (packet : Packet M)
  | receiveData (packet : Occurrence (Packet M))
  | sendAck (bit : Bool)
  | receiveAck (packet : Occurrence Bool)
  | loseData
  | loseAck
  | idle

/-- A reception may skip a prefix (loss) and leaves the delivered occurrence
at the head (allowing duplication). The endpoints examine packet bodies only. -/
inductive Step (t : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step t s (.submit m) {s with inputs := s.inputs ++ [m]}
  | deliver (m : M) (ready : s.accepted[s.outputs.length]? = some m) :
      Step t s (.deliver m) {s with outputs := s.outputs ++ [m]}
  | sendData (m : M) (ready : s.inputs[s.acknowledged]? = some m) :
      Step t s (.sendData (tag (s.acknowledged + 1), m))
        {s with dataWire := s.dataWire ++ [⟨t, (tag (s.acknowledged + 1), m)⟩]}
  | receiveData (p : Occurrence (Packet M)) (i : Nat)
      (atIndex : s.dataWire[i]? = some p) :
      Step t s (.receiveData p) {s with
        dataWire := s.dataWire.drop i
        accepted := if p.body.1 = tag (s.accepted.length + 1)
                    then s.accepted ++ [p.body.2] else s.accepted}
  | sendAck : Step t s (.sendAck (tag s.accepted.length))
      {s with ackWire := s.ackWire ++ [⟨t, tag s.accepted.length⟩]}
  | receiveAck (p : Occurrence Bool) (i : Nat) (atIndex : s.ackWire[i]? = some p) :
      Step t s (.receiveAck p) {s with
        ackWire := s.ackWire.drop i
        acknowledged := if p.body = tag (s.acknowledged + 1)
                        then s.acknowledged + 1 else s.acknowledged}
  | loseData {wire : List (Occurrence (Packet M))} (loss : wire.Sublist s.dataWire) :
      Step t s .loseData {s with dataWire := wire}
  | loseAck {wire : List (Occurrence Bool)} (loss : wire.Sublist s.ackWire) :
      Step t s .loseAck {s with ackWire := wire}
  | idle : Step t s .idle s

structure Run (M : Type) where
  state : Nat → State M
  action : Nat → Action M
  start : state 0 = State.empty
  step : ∀ t, Step t (state t) (action t) (state (t + 1))

structure Fair (r : Run M) : Prop where
  sender : ∀ start, (∀ t ≥ start, (r.state t).acknowledged < (r.state t).inputs.length) →
    ∃ t ≥ start, ∃ p, r.action t = .sendData p
  receiver : ∀ start, (∀ t ≥ start, (r.state t).outputs.length < (r.state t).accepted.length) →
    ∃ t ≥ start, ∃ m, r.action t = .deliver m
  acknowledgements : Cofinal (fun t => ∃ bit, r.action t = .sendAck bit)
  dataLoss : FairLoss (fun t => ∃ p, r.action t = .sendData p)
    (fun t p => r.action t = .receiveData p)
  ackLoss : FairLoss (fun t => ∃ bit, r.action t = .sendAck bit)
    (fun t p => r.action t = .receiveAck p)


private theorem tag_next_ne (k : Nat) : tag k ≠ tag (k + 1) := by
  by_cases h : k % 2 = 1
  · have h' : (k + 1) % 2 ≠ 1 := by omega
    simp [tag, h, h']
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [tag, h, h']

private theorem tag_next_iff {k e : Nat} (lo : k ≤ e) (hi : e ≤ k + 1) :
    tag e = tag (k + 1) ↔ e = k + 1 := by
  have cases' : e = k ∨ e = k + 1 := by omega
  rcases cases' with rfl | rfl
  · simp [tag_next_ne]
  · simp

private def stampedData (epoch : Nat → Nat) (p : Occurrence (Packet M)) :
    Occurrence (Stenning.Packet M) :=
  ⟨p.sentAt, (epoch p.sentAt, p.body.2)⟩

private def stampedAck (epoch : Nat → Nat) (p : Occurrence Bool) : Occurrence Nat :=
  ⟨p.sentAt, epoch p.sentAt⟩

/-- The shadow channel remembers every send and retains every received copy.
The witness order is on the concrete wire, where skipped copies are lost. -/
private structure WireEvidence {P Q : Type} (epoch : Nat → Nat)
    (bit : P → Bool) (stamp : Occurrence P → Q)
    (wire : List (Occurrence P)) (shadow : List Q) (lower : Nat) : Prop where
  ordered : wire.Pairwise (fun p q => epoch p.sentAt ≤ epoch q.sentAt)
  present : ∀ p ∈ wire, lower ≤ epoch p.sentAt ∧ bit p.body = tag (epoch p.sentAt) ∧
    stamp p ∈ shadow

private theorem WireEvidence.restrict {P Q : Type} {epoch : Nat → Nat} {bit : P → Bool}
    {stamp : Occurrence P → Q} {wire next : List (Occurrence P)} {shadow : List Q}
    {lower : Nat} (h : WireEvidence epoch bit stamp wire shadow lower) (sub : next.Sublist wire) :
    WireEvidence epoch bit stamp next shadow lower :=
  ⟨List.Pairwise.sublist sub h.ordered, fun p hp => h.present p (sub.subset hp)⟩

private theorem WireEvidence.push {P Q : Type} {epoch : Nat → Nat} {bit : P → Bool}
    {stamp : Occurrence P → Q} {wire : List (Occurrence P)} {shadow : List Q}
    {lower : Nat} (h : WireEvidence epoch bit stamp wire shadow lower)
    (p : Occurrence P) (lo : lower ≤ epoch p.sentAt) (tagged : bit p.body = tag (epoch p.sentAt))
    (newest : ∀ q ∈ wire, epoch q.sentAt ≤ epoch p.sentAt) :
    WireEvidence epoch bit stamp (wire ++ [p]) (stamp p :: shadow) lower := by
  constructor
  · exact List.pairwise_append.mpr ⟨h.ordered, by simp, by simpa using newest⟩
  · intro q hq
    rcases List.mem_append.mp hq with old | fresh
    · obtain ⟨hlo, htag, hmem⟩ := h.present q old
      exact ⟨hlo, htag, List.mem_cons_of_mem _ hmem⟩
    · have eq : q = p := by simpa using fresh
      subst q
      exact ⟨lo, tagged, List.mem_cons_self⟩

private theorem WireEvidence.advance {P Q : Type} {epoch : Nat → Nat} {bit : P → Bool}
    {stamp : Occurrence P → Q} {wire : List (Occurrence P)} {shadow : List Q} {lower i : Nat}
    {p : Occurrence P} (h : WireEvidence epoch bit stamp wire shadow lower)
    (atIndex : wire[i]? = some p) :
    WireEvidence epoch bit stamp (wire.drop i) shadow (epoch p.sentAt) := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  have shape : wire.drop i = p :: wire.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons bound, eq]
  have restricted := h.restrict (List.drop_sublist i wire)
  refine ⟨restricted.ordered, ?_⟩
  intro q hq
  obtain ⟨_, hbit, hm⟩ := restricted.present q hq
  refine ⟨?_, hbit, hm⟩
  rw [shape] at hq
  rcases List.mem_cons.mp hq with rfl | ht
  · exact le_rfl
  · have ord := restricted.ordered
    rw [shape] at ord
    exact (List.pairwise_cons.mp ord).1 q ht

private theorem keepCopy {P : Type} {p : P} {wire : List P} (hp : p ∈ wire) :
    Take p wire wire := by
  obtain ⟨before, after, eq⟩ := List.append_of_mem hp
  rw [eq]
  exact .retain before after

private def dataEpoch (r : Run M) (t : Nat) : Nat := (r.state t).acknowledged + 1

private def ackEpoch (r : Run M) (t : Nat) : Nat := (r.state t).accepted.length

private def relabel (data ack : Nat → Nat) (t : Nat) : Action M → Stenning.Action M
  | .submit m => .submit m
  | .deliver m => .deliver m
  | .sendData (_, m) => .sendData (data t, m)
  | .receiveData p => .receiveData (stampedData data p)
  | .sendAck _ => .sendAck (ack t)
  | .receiveAck p => .receiveAck (stampedAck ack p)
  | .loseData | .loseAck | .idle => .idle

private def shadowAction (r : Run M) (t : Nat) : Stenning.Action M :=
  relabel (dataEpoch r) (ackEpoch r) t (r.action t)

private def recordData (t : Nat) (a : Stenning.Action M)
    (history : List (Occurrence (Stenning.Packet M))) : List (Occurrence (Stenning.Packet M)) :=
  match a with
  | .sendData p => ⟨t, p⟩ :: history
  | _ => history

private def recordAck (t : Nat) (a : Stenning.Action M)
    (history : List (Occurrence Nat)) : List (Occurrence Nat) :=
  match a with
  | .sendAck count => ⟨t, count⟩ :: history
  | _ => history

private def dataHistory (r : Run M) : Nat → List (Occurrence (Stenning.Packet M))
  | 0 => []
  | t + 1 => recordData t (shadowAction r t) (dataHistory r t)

private def ackHistory (r : Run M) : Nat → List (Occurrence Nat)
  | 0 => []
  | t + 1 => recordAck t (shadowAction r t) (ackHistory r t)

private def embed (s : State M) (ds : List (Occurrence (Stenning.Packet M)))
    (as : List (Occurrence Nat)) : Stenning.State M :=
  ⟨s.inputs, s.acknowledged, s.accepted, s.outputs, ds, as⟩

private def shadowState (r : Run M) (t : Nat) : Stenning.State M :=
  embed (r.state t) (dataHistory r t) (ackHistory r t)

private structure Evidence (r : Run M) (t : Nat) : Prop where
  inv : Stenning.Invariant (shadowState r t)
  data : WireEvidence (dataEpoch r) Prod.fst (stampedData (dataEpoch r))
    (r.state t).dataWire (dataHistory r t) (ackEpoch r t)
  ack : WireEvidence (ackEpoch r) id (stampedAck (ackEpoch r))
    (r.state t).ackWire (ackHistory r t) (r.state t).acknowledged


private theorem Step.simulate {t : Nat} {s next : State M} {a : Action M}
    (step : Step t s a next) {data ack : Nat → Nat}
    (dataAt : data t = s.acknowledged + 1) (ackAt : ack t = s.accepted.length)
    {ds : List (Occurrence (Stenning.Packet M))} {as : List (Occurrence Nat)}
    (inv : Stenning.Invariant (embed s ds as))
    (dw : WireEvidence data Prod.fst (stampedData data) s.dataWire ds s.accepted.length)
    (aw : WireEvidence ack id (stampedAck ack) s.ackWire as s.acknowledged) :
    let label := relabel data ack t a
    let ds' := recordData t label ds
    let as' := recordAck t label as
    Stenning.Step t (embed s ds as) label (embed next ds' as') ∧
    WireEvidence data Prod.fst (stampedData data) next.dataWire ds' next.accepted.length ∧
    WireEvidence ack id (stampedAck ack) next.ackWire as' next.acknowledged := by
  dsimp only
  cases step with
  | submit m => exact ⟨.submit m, dw, aw⟩
  | deliver m ready => exact ⟨.deliver m ready, dw, aw⟩
  | idle => exact ⟨.idle, dw, aw⟩
  | loseData loss => exact ⟨.idle, dw.restrict loss, aw⟩
  | loseAck loss => exact ⟨.idle, dw, aw.restrict loss⟩
  | sendData m ready =>
      refine ⟨?_, ?_, aw⟩
      · simpa only [relabel, recordData, recordAck, dataAt, embed] using
          (Stenning.Step.sendData (s := embed s ds as) (time := t) m ready)
      · have lo : s.accepted.length ≤ data t := dataAt ▸ inv.ackUpper
        refine dw.push ⟨t, (tag (s.acknowledged + 1), m)⟩ lo (by simp [dataAt]) ?_
        intro q hq
        have up := (inv.dataBound _ (dw.present q hq).2.2).2
        simpa only [stampedData, embed, dataAt] using up
  | sendAck =>
      refine ⟨?_, dw, ?_⟩
      · simpa only [relabel, recordData, recordAck, ackAt, embed] using
          (Stenning.Step.sendAck (s := embed s ds as) (time := t))
      · have lo : s.acknowledged ≤ ack t := ackAt ▸ inv.ackLower
        refine aw.push ⟨t, tag s.accepted.length⟩ lo (by simp [ackAt]) ?_
        intro q hq
        have up := inv.ackBound _ (aw.present q hq).2.2
        simpa only [stampedAck, embed, ackAt] using up
  | receiveData p i atIndex =>
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp atIndex
      have mem : p ∈ s.dataWire := value ▸ List.getElem_mem bound
      obtain ⟨lo, bit, present⟩ := dw.present p mem
      have up : data p.sentAt ≤ s.acknowledged + 1 := (inv.dataBound _ present).2
      have upper : data p.sentAt ≤ s.accepted.length + 1 := by
        have h : s.acknowledged ≤ s.accepted.length := inv.ackLower
        omega
      have guard : p.body.1 = tag (s.accepted.length + 1) ↔
          data p.sentAt = s.accepted.length + 1 := bit ▸ tag_next_iff lo upper
      have lifted := Stenning.Step.receiveData (s := embed s ds as) (time := t)
        (stampedData data p) (keepCopy present)
      by_cases accept : data p.sentAt = s.accepted.length + 1
      · have accepts := guard.mpr accept
        refine ⟨?_, ?_, aw⟩
        · simpa [relabel, recordData, recordAck, embed, stampedData, accepts, accept] using lifted
        · simpa [relabel, recordData, accepts, accept] using dw.advance atIndex
      · have rejects : ¬ p.body.1 = tag (s.accepted.length + 1) := fun h => accept (guard.mp h)
        refine ⟨?_, ?_, aw⟩
        · simpa [relabel, recordData, recordAck, embed, stampedData, rejects, accept] using lifted
        · simpa [relabel, recordData, rejects] using dw.restrict (List.drop_sublist i s.dataWire)
  | receiveAck p i atIndex =>
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp atIndex
      have mem : p ∈ s.ackWire := value ▸ List.getElem_mem bound
      obtain ⟨lo, bit, present⟩ := aw.present p mem
      have up : ack p.sentAt ≤ s.accepted.length := inv.ackBound _ present
      have upper : ack p.sentAt ≤ s.acknowledged + 1 := by
        have h : s.accepted.length ≤ s.acknowledged + 1 := inv.ackUpper
        omega
      have guard : p.body = tag (s.acknowledged + 1) ↔
          ack p.sentAt = s.acknowledged + 1 := by
        change p.body = tag (ack p.sentAt) at bit
        rw [bit]
        exact tag_next_iff lo upper
      have lifted := Stenning.Step.receiveAck (s := embed s ds as) (time := t)
        (stampedAck ack p) (keepCopy present)
      by_cases advance : ack p.sentAt = s.acknowledged + 1
      · have advances := guard.mpr advance
        refine ⟨?_, dw, ?_⟩
        · simpa [relabel, recordData, recordAck, embed, stampedAck, advances, advance] using lifted
        · simpa [relabel, recordAck, advances, advance] using aw.advance atIndex
      · have stays : ¬ p.body = tag (s.acknowledged + 1) := fun h => advance (guard.mp h)
        refine ⟨?_, dw, ?_⟩
        · simpa [relabel, recordData, recordAck, embed, stampedAck, stays, advance] using lifted
        · simpa [relabel, recordAck, stays] using aw.restrict (List.drop_sublist i s.ackWire)

private theorem Run.evidence (r : Run M) (t : Nat) : Evidence r t := by
  induction t with
  | zero =>
      constructor
      · simpa [shadowState, r.start, State.empty, embed, dataHistory, ackHistory, Stenning.State.empty] using
          (Stenning.Invariant.empty (M := M))
      · constructor <;> simp [r.start, State.empty]
      · constructor <;> simp [r.start, State.empty]
  | succ t ih =>
      obtain ⟨shadow, data, ack⟩ := (r.step t).simulate rfl rfl ih.inv ih.data ih.ack
      exact ⟨shadow.invariant ih.inv, data, ack⟩

private theorem Run.shadowStep (r : Run M) (t : Nat) :
    Stenning.Step t (shadowState r t) (shadowAction r t) (shadowState r (t + 1)) := by
  have h := r.evidence t
  exact ((r.step t).simulate rfl rfl h.inv h.data h.ack).1

private def Run.shadow (r : Run M) : Stenning.Run M where
  state := shadowState r
  action := shadowAction r
  start := by simp [shadowState, r.start, State.empty, embed, dataHistory, ackHistory,
    Stenning.State.empty]
  step := r.shadowStep

private theorem sentData_iff (r : Run M) (t : Nat) :
    (∃ p, shadowAction r t = .sendData p) ↔ ∃ p, r.action t = .sendData p := by
  cases h : r.action t <;> simp [shadowAction, relabel, h]

private theorem sentAck_iff (r : Run M) (t : Nat) :
    (∃ n, shadowAction r t = .sendAck n) ↔ ∃ bit, r.action t = .sendAck bit := by
  cases h : r.action t <;> simp [shadowAction, relabel, h]

private theorem Fair.shadow {r : Run M} (fair : Fair r) : Stenning.Fair r.shadow := by
  constructor
  · intro start enabled
    obtain ⟨t, ht, sent⟩ := fair.sender start enabled
    exact ⟨t, ht, (sentData_iff r t).mpr sent⟩
  · intro start enabled
    obtain ⟨t, ht, m, h⟩ := fair.receiver start enabled
    exact ⟨t, ht, m, by simp [Run.shadow, shadowAction, relabel, h]⟩
  · intro start
    obtain ⟨t, ht, sent⟩ := fair.acknowledgements start
    exact ⟨t, ht, (sentAck_iff r t).mpr sent⟩
  · intro sent start
    have concrete : Cofinal (fun t => ∃ p, r.action t = .sendData p) := by
      intro n
      obtain ⟨t, ht, h⟩ := sent n
      exact ⟨t, ht, (sentData_iff r t).mp h⟩
    obtain ⟨t, p, ht, cause, h⟩ := fair.dataLoss concrete start
    exact ⟨t, stampedData (dataEpoch r) p, ht, cause, by
      simp [Run.shadow, shadowAction, relabel, h]⟩
  · intro sent start
    have concrete : Cofinal (fun t => ∃ bit, r.action t = .sendAck bit) := by
      intro n
      obtain ⟨t, ht, h⟩ := sent n
      exact ⟨t, ht, (sentAck_iff r t).mp h⟩
    obtain ⟨t, p, ht, cause, h⟩ := fair.ackLoss concrete start
    exact ⟨t, stampedAck (ackEpoch r) p, ht, cause, by
      simp [Run.shadow, shadowAction, relabel, h]⟩

/-- No run repeats an application delivery or delivers a later occurrence
ahead of an earlier one. This also holds on unfair runs. -/
theorem Run.fifo_safety (r : Run M) (t : Nat) : (r.state t).outputs <+: (r.state t).inputs :=
  r.shadow.fifo_safety t

/-- Under endpoint and distinct-send fairness every submission is delivered
at its original FIFO position, including repeated equal payloads. -/
theorem Run.reliable_fifo (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  r.shadow.reliable_fifo fair.shadow


def State.queue (s : State M) : List M := s.inputs.drop s.outputs.length

def Action.visible (a : Action M) : QueueAction M :=
  match a with
  | .submit m => .submit m
  | .deliver m => .deliver m
  | _ => .internal

/-- The simulation preserves every visible action and its queue state at
the same cut, including when a physical reception discards a prefix. -/
theorem Run.queue_refinement (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue := by
  have h := r.shadow.queue_refinement
  refine ⟨h.1, fun t => ?_⟩
  have visible : (shadowAction r t).visible = (r.action t).visible := by
    cases ha : r.action t <;> simp [shadowAction, relabel, Stenning.Action.visible, Action.visible, ha]
  exact visible ▸ h.2 t

end DistributedAlgorithms.IOA.DataLink.AlternatingBit
