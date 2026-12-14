import DistributedAlgorithms.IOA.AlternatingBit
import DistributedAlgorithms.IOA.BoundedReorderingAdapter
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Reliable FIFO from Alternating Bit and two query adapters over shared
physical links that allow loss and reordering without duplication. Each
physical direction distinguishes one query port and one response port.
-/

namespace DistributedAlgorithms.IOA.DataLink.BoundedReordering

namespace Composed

open QueryAdapter

/-- Physical packets sent from AB-sender to AB-receiver (two logical ports:
ack-adapter query tag and data-adapter response carrying `(bit, msg)`). -/
inductive ForwardPacket (M : Type)
  | ackQuery
  | dataResponse (packet : AlternatingBit.Packet M)
  deriving DecidableEq

/-- Physical packets sent from AB-receiver to AB-sender (two logical ports:
data-adapter query tag and ack-adapter response carrying `bit`). -/
inductive BackwardPacket
  | dataQuery
  | ackResponse (bit : Bool)
  deriving DecidableEq

/-- Complete physical wire alphabet across both directions: two single query
tags plus `(Bool × M)` data responses and `Bool` ack responses. -/
abbrev WirePacket (M : Type) := ForwardPacket M ⊕ BackwardPacket

def forwardPacketEquiv (M : Type) : ForwardPacket M ≃ Unit ⊕ AlternatingBit.Packet M where
  toFun
    | .ackQuery => .inl ()
    | .dataResponse pkt => .inr pkt
  invFun
    | .inl () => .ackQuery
    | .inr pkt => .dataResponse pkt
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | inl u => cases u; rfl
    | inr pkt => rfl

def backwardPacketEquiv : BackwardPacket ≃ Unit ⊕ Bool where
  toFun
    | .dataQuery => .inl ()
    | .ackResponse b => .inr b
  invFun
    | .inl () => .dataQuery
    | .inr b => .ackResponse b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | inl u => cases u; rfl
    | inr b => rfl

instance [Fintype M] : Fintype (ForwardPacket M) :=
  Fintype.ofEquiv (Unit ⊕ AlternatingBit.Packet M) (forwardPacketEquiv M).symm

instance : Fintype BackwardPacket :=
  Fintype.ofEquiv (Unit ⊕ Bool) backwardPacketEquiv.symm

/-- Finite application alphabet `M` implies finite physical wire alphabet. -/
instance [Fintype M] : Fintype (WirePacket M) :=
  inferInstance

/-- Channel occurrence on the shared forward wire (`Sender → Receiver`). -/
inductive ForwardOcc (M : Type)
  | ackQuery (q : Occurrence Unit)
  | dataResponse (r : ResponseOcc (AlternatingBit.Packet M))

/-- Physical packet value of a forward wire occurrence (hides all ghost IDs). -/
def ForwardOcc.packet {M : Type} : ForwardOcc M → ForwardPacket M
  | .ackQuery _ => .ackQuery
  | .dataResponse r => .dataResponse r.body

/-- Channel occurrence on the shared backward wire (`Receiver → Sender`). -/
inductive BackwardOcc
  | dataQuery (q : Occurrence Unit)
  | ackResponse (r : ResponseOcc Bool)

/-- Physical packet value of a backward wire occurrence (hides all ghost IDs). -/
def BackwardOcc.packet : BackwardOcc → BackwardPacket
  | .dataQuery _ => .dataQuery
  | .ackResponse r => .ackResponse r.body

/-- Logical port projections from the two shared physical wires. -/
def forwardDataResp {M : Type} (w : List (ForwardOcc M)) :
    List (ResponseOcc (AlternatingBit.Packet M)) :=
  w.filterMap (fun | .dataResponse r => some r | .ackQuery _ => none)

def forwardAckQuery {M : Type} (w : List (ForwardOcc M)) : List (Occurrence Unit) :=
  w.filterMap (fun | .ackQuery q => some q | .dataResponse _ => none)

def backwardDataQuery (w : List BackwardOcc) : List (Occurrence Unit) :=
  w.filterMap (fun | .dataQuery q => some q | .ackResponse _ => none)

def backwardAckResp (w : List BackwardOcc) : List (ResponseOcc Bool) :=
  w.filterMap (fun | .ackResponse r => some r | .dataQuery _ => none)

private theorem forwardDataResp_remove_data {M : Type} {r : ResponseOcc (AlternatingBit.Packet M)}
    {w w' : List (ForwardOcc M)} (h : Remove (.dataResponse r) w w') :
    Remove r (forwardDataResp w) (forwardDataResp w') := by
  cases h with
  | here before after =>
      simp only [forwardDataResp, List.filterMap_append, List.filterMap]
      exact Remove.here _ _

private theorem forwardAckQuery_remove_data {M : Type} {r : ResponseOcc (AlternatingBit.Packet M)}
    {w w' : List (ForwardOcc M)} (h : Remove (.dataResponse r) w w') :
    forwardAckQuery w' = forwardAckQuery w := by
  cases h with
  | here before after =>
      simp [forwardAckQuery, List.filterMap]

private theorem forwardAckQuery_remove_ack {M : Type} {q : Occurrence Unit}
    {w w' : List (ForwardOcc M)} (h : Remove (.ackQuery q) w w') :
    Remove q (forwardAckQuery w) (forwardAckQuery w') := by
  cases h with
  | here before after =>
      simp only [forwardAckQuery, List.filterMap_append, List.filterMap]
      exact Remove.here _ _

private theorem forwardDataResp_remove_ack {M : Type} {q : Occurrence Unit}
    {w w' : List (ForwardOcc M)} (h : Remove (.ackQuery q) w w') :
    forwardDataResp w' = forwardDataResp w := by
  cases h with
  | here before after =>
      simp [forwardDataResp, List.filterMap]

private theorem backwardDataQuery_remove_data {q : Occurrence Unit}
    {w w' : List BackwardOcc} (h : Remove (.dataQuery q) w w') :
    Remove q (backwardDataQuery w) (backwardDataQuery w') := by
  cases h with
  | here before after =>
      simp only [backwardDataQuery, List.filterMap_append, List.filterMap]
      exact Remove.here _ _

private theorem backwardAckResp_remove_data {q : Occurrence Unit}
    {w w' : List BackwardOcc} (h : Remove (.dataQuery q) w w') :
    backwardAckResp w' = backwardAckResp w := by
  cases h with
  | here before after =>
      simp [backwardAckResp, List.filterMap]

private theorem backwardAckResp_remove_ack {r : ResponseOcc Bool}
    {w w' : List BackwardOcc} (h : Remove (.ackResponse r) w w') :
    Remove r (backwardAckResp w) (backwardAckResp w') := by
  cases h with
  | here before after =>
      simp only [backwardAckResp, List.filterMap_append, List.filterMap]
      exact Remove.here _ _

private theorem backwardDataQuery_remove_ack {r : ResponseOcc Bool}
    {w w' : List BackwardOcc} (h : Remove (.ackResponse r) w w') :
    backwardDataQuery w' = backwardDataQuery w := by
  cases h with
  | here before after =>
      simp [backwardDataQuery, List.filterMap]

/-- Composed system state: AB-sender + Data-sender + Ack-receiver on one side,
AB-receiver + Data-receiver + Ack-sender on the other, connected by two shared
non-duplicating unordered physical channels. -/
structure State (M : Type) where
  inputs : List M
  acknowledged : Nat
  accepted : List M
  outputs : List M
  dataLatest : Option (Occurrence (AlternatingBit.Packet M))
  dataCredits : List Nat
  dataPending : Nat
  dataOld : Nat
  dataCount : AlternatingBit.Packet M → Nat
  ackLatest : Option (Occurrence Bool)
  ackCredits : List Nat
  ackPending : Nat
  ackOld : Nat
  ackCount : Bool → Nat
  forwardWire : List (ForwardOcc M)
  backwardWire : List BackwardOcc

def State.empty {M : Type} : State M where
  inputs := []
  acknowledged := 0
  accepted := []
  outputs := []
  dataLatest := none
  dataCredits := []
  dataPending := 0
  dataOld := 0
  dataCount := fun _ => 0
  ackLatest := none
  ackCredits := []
  ackPending := 0
  ackOld := 0
  ackCount := fun _ => 0
  forwardWire := []
  backwardWire := []

def State.dataAdapter {M : Type} (s : State M) :
    QueryAdapter.State (AlternatingBit.Packet M) where
  latest := s.dataLatest
  credits := s.dataCredits
  pending := s.dataPending
  old := s.dataOld
  count := s.dataCount
  queryWire := backwardDataQuery s.backwardWire
  respWire := forwardDataResp s.forwardWire

def State.ackAdapter {M : Type} (s : State M) : QueryAdapter.State Bool where
  latest := s.ackLatest
  credits := s.ackCredits
  pending := s.ackPending
  old := s.ackOld
  count := s.ackCount
  queryWire := forwardAckQuery s.forwardWire
  respWire := backwardAckResp s.backwardWire

def State.queue {M : Type} (s : State M) : List M :=
  s.inputs.drop s.outputs.length

inductive Action (M : Type)
  | submit (msg : M)
  | deliver (msg : M)
  | sendData (packet : AlternatingBit.Packet M)
  | sendAck (bit : Bool)
  | sendDataQuery
  | receiveDataQuery (q : Occurrence Unit)
  | sendDataResponse (r : ResponseOcc (AlternatingBit.Packet M))
  | receiveDataResponse (r : ResponseOcc (AlternatingBit.Packet M))
  | deliverDataResponse (r : ResponseOcc (AlternatingBit.Packet M))
  | sendAckQuery
  | receiveAckQuery (q : Occurrence Unit)
  | sendAckResponse (r : ResponseOcc Bool)
  | receiveAckResponse (r : ResponseOcc Bool)
  | deliverAckResponse (r : ResponseOcc Bool)
  | loseForward
  | loseBackward
  | idle

def Action.visible {M : Type} : Action M → QueueAction M
  | .submit m => .submit m
  | .deliver m => .deliver m
  | _ => .internal

/-- Transition relation of the composed protocol. Endpoint guards examine only
physical packet bodies, parities, counts, and local queues. -/
inductive Step {M : Type} [DecidableEq M] (t : Nat) (s : State M) :
    Action M → State M → Prop
  | submit (m : M) :
      Step t s (.submit m) { s with inputs := s.inputs ++ [m] }
  | deliver (m : M) (ready : s.accepted[s.outputs.length]? = some m) :
      Step t s (.deliver m) { s with outputs := s.outputs ++ [m] }
  | sendData (m : M) (ready : s.inputs[s.acknowledged]? = some m) :
      Step t s (.sendData (AlternatingBit.tag (s.acknowledged + 1), m))
        { s with dataLatest := some ⟨t, (AlternatingBit.tag (s.acknowledged + 1), m)⟩ }
  | sendAck :
      Step t s (.sendAck (AlternatingBit.tag s.accepted.length))
        { s with ackLatest := some ⟨t, AlternatingBit.tag s.accepted.length⟩ }
  | sendDataQuery :
      Step t s .sendDataQuery
        { s with
          dataPending := s.dataPending + 1
          backwardWire := s.backwardWire ++ [.dataQuery ⟨t, ()⟩] }
  | receiveDataQuery (q : Occurrence Unit) {nextWire : List BackwardOcc}
      (recv : Remove (.dataQuery q) s.backwardWire nextWire) :
      Step t s (.receiveDataQuery q)
        { s with
          dataCredits := q.sentAt :: s.dataCredits
          backwardWire := nextWire }
  | sendDataResponse (qid : Nat) (v : Occurrence (AlternatingBit.Packet M))
      {nextCredits : List Nat}
      (takeCredit : Remove qid s.dataCredits nextCredits)
      (hasLatest : s.dataLatest = some v) :
      Step t s (.sendDataResponse ⟨t, qid, v.sentAt, v.body⟩)
        { s with
          dataCredits := nextCredits
          forwardWire := s.forwardWire ++ [.dataResponse ⟨t, qid, v.sentAt, v.body⟩] }
  | receiveDataResponse (r : ResponseOcc (AlternatingBit.Packet M))
      {nextWire : List (ForwardOcc M)}
      (recv : Remove (.dataResponse r) s.forwardWire nextWire)
      (below : s.dataCount r.body + 1 ≤ s.dataOld) :
      Step t s (.receiveDataResponse r)
        { s with
          dataPending := s.dataPending - 1
          dataCount := QueryAdapter.updateCount s.dataCount r.body
          forwardWire := nextWire }
  | deliverDataResponse (r : ResponseOcc (AlternatingBit.Packet M))
      {nextWire : List (ForwardOcc M)}
      (recv : Remove (.dataResponse r) s.forwardWire nextWire)
      (exceeds : s.dataOld < s.dataCount r.body + 1) :
      Step t s (.deliverDataResponse r)
        { s with
          dataPending := s.dataPending - 1
          dataOld := s.dataPending - 1
          dataCount := fun _ => 0
          accepted := if r.body.1 = AlternatingBit.tag (s.accepted.length + 1)
                      then s.accepted ++ [r.body.2] else s.accepted
          forwardWire := nextWire }
  | sendAckQuery :
      Step t s .sendAckQuery
        { s with
          ackPending := s.ackPending + 1
          forwardWire := s.forwardWire ++ [.ackQuery ⟨t, ()⟩] }
  | receiveAckQuery (q : Occurrence Unit) {nextWire : List (ForwardOcc M)}
      (recv : Remove (.ackQuery q) s.forwardWire nextWire) :
      Step t s (.receiveAckQuery q)
        { s with
          ackCredits := q.sentAt :: s.ackCredits
          forwardWire := nextWire }
  | sendAckResponse (qid : Nat) (v : Occurrence Bool)
      {nextCredits : List Nat}
      (takeCredit : Remove qid s.ackCredits nextCredits)
      (hasLatest : s.ackLatest = some v) :
      Step t s (.sendAckResponse ⟨t, qid, v.sentAt, v.body⟩)
        { s with
          ackCredits := nextCredits
          backwardWire := s.backwardWire ++ [.ackResponse ⟨t, qid, v.sentAt, v.body⟩] }
  | receiveAckResponse (r : ResponseOcc Bool)
      {nextWire : List BackwardOcc}
      (recv : Remove (.ackResponse r) s.backwardWire nextWire)
      (below : s.ackCount r.body + 1 ≤ s.ackOld) :
      Step t s (.receiveAckResponse r)
        { s with
          ackPending := s.ackPending - 1
          ackCount := QueryAdapter.updateCount s.ackCount r.body
          backwardWire := nextWire }
  | deliverAckResponse (r : ResponseOcc Bool)
      {nextWire : List BackwardOcc}
      (recv : Remove (.ackResponse r) s.backwardWire nextWire)
      (exceeds : s.ackOld < s.ackCount r.body + 1) :
      Step t s (.deliverAckResponse r)
        { s with
          ackPending := s.ackPending - 1
          ackOld := s.ackPending - 1
          ackCount := fun _ => 0
          acknowledged := if r.body = AlternatingBit.tag (s.acknowledged + 1)
                          then s.acknowledged + 1 else s.acknowledged
          backwardWire := nextWire }
  | loseForward {wire : List (ForwardOcc M)} (loss : wire.Sublist s.forwardWire) :
      Step t s .loseForward { s with forwardWire := wire }
  | loseBackward {wire : List BackwardOcc} (loss : wire.Sublist s.backwardWire) :
      Step t s .loseBackward { s with backwardWire := wire }
  | idle : Step t s .idle s

structure Run (M : Type) [DecidableEq M] where
  state : Nat → State M
  action : Nat → Action M
  start : state 0 = State.empty
  step : ∀ t, Step t (state t) (action t) (state (t + 1))

/-! ### Action-Aligned Projections onto the Two Independent Query Adapters -/

def projectDataAction {M : Type} : Action M → QueryAdapter.Action (AlternatingBit.Packet M)
  | .sendData pkt => .virtualSend pkt
  | .sendDataQuery => .sendQuery
  | .receiveDataQuery q => .receiveQuery q
  | .sendDataResponse r => .sendResponse r
  | .receiveDataResponse r => .receiveResponse r
  | .deliverDataResponse r => .deliverResponse r
  | .loseForward => .loseResponse
  | .loseBackward => .loseQuery
  | _ => .idle

def projectAckAction {M : Type} : Action M → QueryAdapter.Action Bool
  | .sendAck bit => .virtualSend bit
  | .sendAckQuery => .sendQuery
  | .receiveAckQuery q => .receiveQuery q
  | .sendAckResponse r => .sendResponse r
  | .receiveAckResponse r => .receiveResponse r
  | .deliverAckResponse r => .deliverResponse r
  | .loseForward => .loseQuery
  | .loseBackward => .loseResponse
  | _ => .idle

private theorem Step.projectData {M : Type} [DecidableEq M] {t : Nat} {s s' : State M}
    {a : Action M} (hstep : Step t s a s') :
    QueryAdapter.Step t s.dataAdapter (projectDataAction a) s'.dataAdapter := by
  cases hstep with
  | submit _ | deliver _ _ | sendAck | idle =>
      exact .idle
  | sendData m _ =>
      exact .virtualSend (AlternatingBit.tag (s.acknowledged + 1), m)
  | sendDataQuery =>
      simpa [projectDataAction, projectAckAction, State.dataAdapter, backwardDataQuery, List.filterMap] using
        (QueryAdapter.Step.sendQuery (t := t) (s := s.dataAdapter))
  | receiveDataQuery q recv =>
      exact .receiveQuery q (backwardDataQuery_remove_data recv)
  | sendDataResponse qid v takeCredit hasLatest =>
      simpa [projectDataAction, projectAckAction, State.dataAdapter, forwardDataResp, List.filterMap] using
        (QueryAdapter.Step.sendResponse (t := t) (s := s.dataAdapter) qid v takeCredit hasLatest)
  | receiveDataResponse r recv below =>
      exact .receiveResponse r (forwardDataResp_remove_data recv) below
  | deliverDataResponse r recv exceeds =>
      exact .deliverResponse r (forwardDataResp_remove_data recv) exceeds
  | sendAckQuery =>
      have h : forwardDataResp (s.forwardWire ++ [.ackQuery ⟨t, ()⟩]) =
          forwardDataResp s.forwardWire := by
        simp [forwardDataResp, List.filterMap]
      simpa [projectDataAction, projectAckAction, State.dataAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.dataAdapter))
  | receiveAckQuery _ recv =>
      have h := forwardDataResp_remove_ack recv
      simpa [projectDataAction, projectAckAction, State.dataAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.dataAdapter))
  | sendAckResponse qid v _ _ =>
      have h : backwardDataQuery (s.backwardWire ++ [.ackResponse ⟨t, qid, v.sentAt, v.body⟩]) =
          backwardDataQuery s.backwardWire := by
        simp [backwardDataQuery, List.filterMap]
      simpa [projectDataAction, projectAckAction, State.dataAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.dataAdapter))
  | receiveAckResponse _ recv _ =>
      have h := backwardDataQuery_remove_ack recv
      simpa [projectDataAction, projectAckAction, State.dataAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.dataAdapter))
  | deliverAckResponse _ recv _ =>
      have h := backwardDataQuery_remove_ack recv
      simpa [projectDataAction, projectAckAction, State.dataAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.dataAdapter))
  | loseForward loss =>
      exact .loseResponse (List.Sublist.filterMap _ loss)
  | loseBackward loss =>
      exact .loseQuery (List.Sublist.filterMap _ loss)

private theorem Step.projectAck {M : Type} [DecidableEq M] {t : Nat} {s s' : State M}
    {a : Action M} (hstep : Step t s a s') :
    QueryAdapter.Step t s.ackAdapter (projectAckAction a) s'.ackAdapter := by
  cases hstep with
  | submit _ | deliver _ _ | sendData _ _ | idle =>
      exact .idle
  | sendAck =>
      exact .virtualSend (AlternatingBit.tag s.accepted.length)
  | sendAckQuery =>
      simpa [projectDataAction, projectAckAction, State.ackAdapter, forwardAckQuery, List.filterMap] using
        (QueryAdapter.Step.sendQuery (t := t) (s := s.ackAdapter))
  | receiveAckQuery q recv =>
      exact .receiveQuery q (forwardAckQuery_remove_ack recv)
  | sendAckResponse qid v takeCredit hasLatest =>
      simpa [projectDataAction, projectAckAction, State.ackAdapter, backwardAckResp, List.filterMap] using
        (QueryAdapter.Step.sendResponse (t := t) (s := s.ackAdapter) qid v takeCredit hasLatest)
  | receiveAckResponse r recv below =>
      exact .receiveResponse r (backwardAckResp_remove_ack recv) below
  | deliverAckResponse r recv exceeds =>
      exact .deliverResponse r (backwardAckResp_remove_ack recv) exceeds
  | sendDataQuery =>
      have h : backwardAckResp (s.backwardWire ++ [.dataQuery ⟨t, ()⟩]) =
          backwardAckResp s.backwardWire := by
        simp [backwardAckResp, List.filterMap]
      simpa [projectDataAction, projectAckAction, State.ackAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.ackAdapter))
  | receiveDataQuery _ recv =>
      have h := backwardAckResp_remove_data recv
      simpa [projectDataAction, projectAckAction, State.ackAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.ackAdapter))
  | sendDataResponse qid v _ _ =>
      have h : forwardAckQuery (s.forwardWire ++ [.dataResponse ⟨t, qid, v.sentAt, v.body⟩]) =
          forwardAckQuery s.forwardWire := by
        simp [forwardAckQuery, List.filterMap]
      simpa [projectDataAction, projectAckAction, State.ackAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.ackAdapter))
  | receiveDataResponse _ recv _ =>
      have h := forwardAckQuery_remove_data recv
      simpa [projectDataAction, projectAckAction, State.ackAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.ackAdapter))
  | deliverDataResponse _ recv _ =>
      have h := forwardAckQuery_remove_data recv
      simpa [projectDataAction, projectAckAction, State.ackAdapter, h] using (QueryAdapter.Step.idle (t := t) (s := s.ackAdapter))
  | loseForward loss =>
      exact .loseQuery (List.Sublist.filterMap _ loss)
  | loseBackward loss =>
      exact .loseResponse (List.Sublist.filterMap _ loss)

def Run.dataRun {M : Type} [DecidableEq M] (r : Run M) :
    QueryAdapter.Run (AlternatingBit.Packet M) where
  state t := (r.state t).dataAdapter
  action t := projectDataAction (r.action t)
  start := by simp [r.start, State.empty, State.dataAdapter, QueryAdapter.State.empty,
    backwardDataQuery, forwardDataResp]
  step t := (r.step t).projectData

def Run.ackRun {M : Type} [DecidableEq M] (r : Run M) :
    QueryAdapter.Run Bool where
  state t := (r.state t).ackAdapter
  action t := projectAckAction (r.action t)
  start := by simp [r.start, State.empty, State.ackAdapter, QueryAdapter.State.empty,
    forwardAckQuery, backwardAckResp]
  step t := (r.step t).projectAck

/-! ### Derived AlternatingBit Simulation and Unconditional Safety -/

private noncomputable def abState {M : Type} [DecidableEq M] (r : Run M) (t : Nat) :
    AlternatingBit.State M where
  inputs := (r.state t).inputs
  acknowledged := (r.state t).acknowledged
  accepted := (r.state t).accepted
  outputs := (r.state t).outputs
  dataWire := r.dataRun.virtualWire t
  ackWire := r.ackRun.virtualWire t

private noncomputable def abAction {M : Type} [DecidableEq M] (r : Run M) (t : Nat) :
    AlternatingBit.Action M :=
  match r.action t with
  | .submit m => .submit m
  | .deliver m => .deliver m
  | .sendData pkt => .sendData pkt
  | .deliverDataResponse _ =>
      match r.dataRun.deliveredOcc t with
      | some p => .receiveData p
      | none => .idle
  | .sendAck bit => .sendAck bit
  | .deliverAckResponse _ =>
      match r.ackRun.deliveredOcc t with
      | some p => .receiveAck p
      | none => .idle
  | _ => .idle

private theorem abStep_aux {M : Type} [DecidableEq M] (r : Run M) (t : Nat)
    {s s' : State M} {a : Action M}
    (hs : r.state t = s) (ha : r.action t = a) (hs' : r.state (t + 1) = s')
    (hstep : Step t s a s') :
    AlternatingBit.Step t (abState r t) (abAction r t) (abState r (t + 1)) := by
  cases hstep with
  | submit m =>
      have hd : r.dataRun.virtualWire (t + 1) = r.dataRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      have hk : r.ackRun.virtualWire (t + 1) = r.ackRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      simpa [abState, abAction, hs, hs', ha, hd, hk] using
        (AlternatingBit.Step.submit (t := t) (s := abState r t) m)
  | deliver m ready =>
      have hd : r.dataRun.virtualWire (t + 1) = r.dataRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      have hk : r.ackRun.virtualWire (t + 1) = r.ackRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      have hready : (abState r t).accepted[(abState r t).outputs.length]? = some m := by
        simpa [abState, hs] using ready
      simpa [abState, abAction, hs, hs', ha, hd, hk] using
        (AlternatingBit.Step.deliver (t := t) (s := abState r t) m hready)
  | sendData m ready =>
      have hd : r.dataRun.virtualWire (t + 1) =
          r.dataRun.virtualWire t ++ [⟨t, (AlternatingBit.tag (s.acknowledged + 1), m)⟩] := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      have hk : r.ackRun.virtualWire (t + 1) = r.ackRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      have hready : (abState r t).inputs[(abState r t).acknowledged]? = some m := by
        simpa [abState, hs] using ready
      simpa [abState, abAction, hs, hs', ha, hd, hk] using
        (AlternatingBit.Step.sendData (t := t) (s := abState r t) m hready)
  | sendAck =>
      have hd : r.dataRun.virtualWire (t + 1) = r.dataRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      have hk : r.ackRun.virtualWire (t + 1) =
          r.ackRun.virtualWire t ++ [⟨t, AlternatingBit.tag s.accepted.length⟩] := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      simpa [abState, abAction, hs, hs', ha, hd, hk] using
        (AlternatingBit.Step.sendAck (t := t) (s := abState r t))
  | deliverDataResponse resp _ _ =>
      have hdel : r.dataRun.action t = .deliverResponse resp := by
        simp [Run.dataRun, projectDataAction, ha]
      have hocc := r.dataRun.deliveredOcc_eq_some hdel
      obtain ⟨i, hi, hdrop⟩ := r.dataRun.virtualWire_deliver hdel
      have hk : r.ackRun.virtualWire (t + 1) = r.ackRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      let p : Occurrence (AlternatingBit.Packet M) :=
        ⟨(r.dataRun.witness t resp hdel).virtualAt, resp.body⟩
      have hact : abAction r t = .receiveData p := by
        simp [abAction, ha, hocc, p]
      rw [hact]
      have hstep_ab := AlternatingBit.Step.receiveData (t := t) (s := abState r t) p i hi
      simpa [abState, hs, hs', hdrop, hk, p] using hstep_ab
  | deliverAckResponse resp _ _ =>
      have hdel : r.ackRun.action t = .deliverResponse resp := by
        simp [Run.ackRun, projectAckAction, ha]
      have hocc := r.ackRun.deliveredOcc_eq_some hdel
      obtain ⟨i, hi, hdrop⟩ := r.ackRun.virtualWire_deliver hdel
      have hd : r.dataRun.virtualWire (t + 1) = r.dataRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      let p : Occurrence Bool :=
        ⟨(r.ackRun.witness t resp hdel).virtualAt, resp.body⟩
      have hact : abAction r t = .receiveAck p := by
        simp [abAction, ha, hocc, p]
      rw [hact]
      have hstep_ab := AlternatingBit.Step.receiveAck (t := t) (s := abState r t) p i hi
      simpa [abState, hs, hs', hdrop, hd, p] using hstep_ab
  | _ =>
      have hd : r.dataRun.virtualWire (t + 1) = r.dataRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.dataRun, projectDataAction, ha]
      have hk : r.ackRun.virtualWire (t + 1) = r.ackRun.virtualWire t := by
        simp [QueryAdapter.Run.virtualWire, Run.ackRun, projectAckAction, ha]
      simpa [abState, abAction, hs, hs', ha, hd, hk] using
        (AlternatingBit.Step.idle (t := t) (s := abState r t))

/-- Every legal composed run refines an `AlternatingBit.Run` with virtual wires
derived from the query adapters' fresh-query ordering theorem. -/
noncomputable def Run.toAlternatingBit {M : Type} [DecidableEq M] (r : Run M) :
    AlternatingBit.Run M where
  state := abState r
  action := abAction r
  start := by simp [abState, r.start, State.empty, QueryAdapter.Run.virtualWire,
    AlternatingBit.State.empty]
  step t := abStep_aux r t rfl rfl rfl (r.step t)

/-- **FIFO safety on all runs** (no fairness or finiteness assumptions needed). -/
theorem Run.fifo_safety {M : Type} [DecidableEq M] (r : Run M) (t : Nat) :
    (r.state t).outputs <+: (r.state t).inputs :=
  r.toAlternatingBit.fifo_safety t

/-- **Queue refinement on all runs**: visible submit/deliver actions match the
abstract FIFO message queue step-for-step at every cut. -/
theorem Run.queue_refinement {M : Type} [DecidableEq M] (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue := by
  have h := r.toAlternatingBit.queue_refinement
  refine ⟨h.1, fun t => ?_⟩
  have hvis : (abAction r t).visible = (r.action t).visible := by
    cases ha : r.action t <;> simp [abAction, AlternatingBit.Action.visible, Action.visible, ha]
    · cases r.dataRun.deliveredOcc t <;> rfl
    · cases r.ackRun.deliveredOcc t <;> rfl
  exact hvis ▸ h.2 t

/-! ### Explicit Scheduler and Per-Port Physical Loss Fairness, and Eventual Delivery -/

/-- Explicit fairness conditions on the composed protocol:
- AB writer (`sender`), AB delivery (`receiver`), and AB ack (`acknowledgements`) schedulers;
- cofinal query generation and weak reply fairness for both adapters;
- per-port physical `FairLoss` on each logical port over the two shared wires.
Neither virtual FIFO nor virtual fair loss is assumed; both are derived. -/
structure Fair {M : Type} [DecidableEq M] (r : Run M) : Prop where
  sender : ∀ start,
    (∀ t ≥ start, (r.state t).acknowledged < (r.state t).inputs.length) →
    ∃ t ≥ start, ∃ p, r.action t = .sendData p
  receiver : ∀ start,
    (∀ t ≥ start, (r.state t).outputs.length < (r.state t).accepted.length) →
    ∃ t ≥ start, ∃ m, r.action t = .deliver m
  acknowledgements : Cofinal (fun t => ∃ bit, r.action t = .sendAck bit)
  dataQueries : Cofinal (fun t => r.action t = .sendDataQuery)
  dataResponder : ∀ start,
    (∀ t ≥ start, (r.state t).dataCredits ≠ [] ∧ (r.state t).dataLatest.isSome) →
    ∃ t ≥ start, ∃ resp, r.action t = .sendDataResponse resp
  dataQueryLoss : FairLoss (fun t => r.action t = .sendDataQuery)
    (fun t q => r.action t = .receiveDataQuery q)
  dataResponseLoss : FairLoss (fun t => ∃ resp, r.action t = .sendDataResponse resp)
    (fun t p => ∃ resp,
      (r.action t = .receiveDataResponse resp ∨ r.action t = .deliverDataResponse resp) ∧
      resp.toOccurrence = p)
  ackQueries : Cofinal (fun t => r.action t = .sendAckQuery)
  ackResponder : ∀ start,
    (∀ t ≥ start, (r.state t).ackCredits ≠ [] ∧ (r.state t).ackLatest.isSome) →
    ∃ t ≥ start, ∃ resp, r.action t = .sendAckResponse resp
  ackQueryLoss : FairLoss (fun t => r.action t = .sendAckQuery)
    (fun t q => r.action t = .receiveAckQuery q)
  ackResponseLoss : FairLoss (fun t => ∃ resp, r.action t = .sendAckResponse resp)
    (fun t p => ∃ resp,
      (r.action t = .receiveAckResponse resp ∨ r.action t = .deliverAckResponse resp) ∧
      resp.toOccurrence = p)

theorem Fair.dataAdapter {M : Type} [DecidableEq M] {r : Run M} (fair : Fair r) :
    QueryAdapter.Fair r.dataRun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro start
    obtain ⟨t, ht, h⟩ := fair.dataQueries start
    exact ⟨t, ht, by simp [Run.dataRun, projectDataAction, h]⟩
  · intro start henab
    obtain ⟨t, ht, resp, h⟩ := fair.dataResponder start henab
    exact ⟨t, ht, resp, by simp [Run.dataRun, projectDataAction, h]⟩
  · intro hcof start
    have hq : Cofinal (fun t => r.action t = .sendDataQuery) := by
      intro s
      obtain ⟨t, ht, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t <;> simp [Run.dataRun, projectDataAction, ha] at h ⊢
    obtain ⟨t, q, ht, hq_sent, hrecv⟩ := fair.dataQueryLoss hq start
    exact ⟨t, q, ht, hq_sent, by simp [Run.dataRun, projectDataAction, hrecv]⟩
  · intro hcof start
    have hsr : Cofinal (fun t => ∃ resp, r.action t = .sendDataResponse resp) := by
      intro s
      obtain ⟨t, ht, resp, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t <;> simp [Run.dataRun, projectDataAction, ha] at h ⊢

    obtain ⟨t, p, ht, hp_sent, resp, hcons, hp_eq⟩ := fair.dataResponseLoss hsr start
    refine ⟨t, p, ht, hp_sent, resp, ?_, hp_eq⟩
    rcases hcons with h | h <;> simp [Run.dataRun, projectDataAction,
      QueryAdapter.Action.consumedResponse, h]

theorem Fair.ackAdapter {M : Type} [DecidableEq M] {r : Run M} (fair : Fair r) :
    QueryAdapter.Fair r.ackRun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro start
    obtain ⟨t, ht, h⟩ := fair.ackQueries start
    exact ⟨t, ht, by simp [Run.ackRun, projectAckAction, h]⟩
  · intro start henab
    obtain ⟨t, ht, resp, h⟩ := fair.ackResponder start henab
    exact ⟨t, ht, resp, by simp [Run.ackRun, projectAckAction, h]⟩
  · intro hcof start
    have hq : Cofinal (fun t => r.action t = .sendAckQuery) := by
      intro s
      obtain ⟨t, ht, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t <;> simp [Run.ackRun, projectAckAction, ha] at h ⊢
    obtain ⟨t, q, ht, hq_sent, hrecv⟩ := fair.ackQueryLoss hq start
    exact ⟨t, q, ht, hq_sent, by simp [Run.ackRun, projectAckAction, hrecv]⟩
  · intro hcof start
    have hsr : Cofinal (fun t => ∃ resp, r.action t = .sendAckResponse resp) := by
      intro s
      obtain ⟨t, ht, resp, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t <;> simp [Run.ackRun, projectAckAction, ha] at h ⊢

    obtain ⟨t, p, ht, hp_sent, resp, hcons, hp_eq⟩ := fair.ackResponseLoss hsr start
    refine ⟨t, p, ht, hp_sent, resp, ?_, hp_eq⟩
    rcases hcons with h | h <;> simp [Run.ackRun, projectAckAction,
      QueryAdapter.Action.consumedResponse, h]

/-- Derive `AlternatingBit.Fair` (including both virtual `FairLoss` properties)
from composed fairness and finiteness of `M`. -/
theorem Fair.toAlternatingBit {M : Type} [DecidableEq M] [Fintype M]
    {r : Run M} (fair : Fair r) : AlternatingBit.Fair r.toAlternatingBit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro start henab
    obtain ⟨t, ht, p, h⟩ := fair.sender start henab
    exact ⟨t, ht, p, by simp [Run.toAlternatingBit, abAction, h]⟩
  · intro start henab
    obtain ⟨t, ht, m, h⟩ := fair.receiver start henab
    exact ⟨t, ht, m, by simp [Run.toAlternatingBit, abAction, h]⟩
  · intro start
    obtain ⟨t, ht, bit, h⟩ := fair.acknowledgements start
    exact ⟨t, ht, bit, by simp [Run.toAlternatingBit, abAction, h]⟩
  · intro hcof start
    have hvs : Cofinal (fun t => ∃ p, r.dataRun.action t = .virtualSend p) := by
      intro s
      obtain ⟨t, ht, p, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t with
      | sendData pkt => exact ⟨pkt, by simp [Run.dataRun, projectDataAction, ha]⟩
      | deliverDataResponse _ =>
          simp [Run.toAlternatingBit, abAction, ha] at h
          split at h <;> contradiction
      | deliverAckResponse _ =>
          simp [Run.toAlternatingBit, abAction, ha] at h
          split at h <;> contradiction
      | _ => simp [Run.toAlternatingBit, abAction, ha] at h
    obtain ⟨t, p, ht, hp_sent, hocc⟩ := r.dataRun.virtual_fairLoss fair.dataAdapter hvs start
    refine ⟨t, p, ht, hp_sent, ?_⟩
    cases ha : r.action t with
    | deliverDataResponse _ =>
        simp [Run.toAlternatingBit, abAction, ha, hocc]
    | _ =>
        simp [QueryAdapter.Run.deliveredOcc, Run.dataRun, projectDataAction, ha] at hocc
  · intro hcof start
    have hvs : Cofinal (fun t => ∃ bit, r.ackRun.action t = .virtualSend bit) := by
      intro s
      obtain ⟨t, ht, bit, h⟩ := hcof s
      refine ⟨t, ht, ?_⟩
      cases ha : r.action t with
      | sendAck b => exact ⟨b, by simp [Run.ackRun, projectAckAction, ha]⟩
      | deliverDataResponse _ =>
          simp [Run.toAlternatingBit, abAction, ha] at h
          split at h <;> contradiction
      | deliverAckResponse _ =>
          simp [Run.toAlternatingBit, abAction, ha] at h
          split at h <;> contradiction
      | _ => simp [Run.toAlternatingBit, abAction, ha] at h
    obtain ⟨t, p, ht, hp_sent, hocc⟩ := r.ackRun.virtual_fairLoss fair.ackAdapter hvs start
    refine ⟨t, p, ht, hp_sent, ?_⟩
    cases ha : r.action t with
    | deliverAckResponse _ =>
        simp [Run.toAlternatingBit, abAction, ha, hocc]
    | _ =>
        simp [QueryAdapter.Run.deliveredOcc, Run.ackRun, projectAckAction, ha] at hocc

/-- **End-to-end reliable FIFO delivery**: for finite `M`, any fair run of the
composed protocol over two lossy, reordering, non-duplicating physical channels
delivers every submitted message at its exact FIFO position. -/
theorem Run.reliable_fifo {M : Type} [DecidableEq M] [Fintype M]
    (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  r.toAlternatingBit.reliable_fifo fair.toAlternatingBit

end Composed

end DistributedAlgorithms.IOA.DataLink.BoundedReordering
