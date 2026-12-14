import DistributedAlgorithms.IOA.DataLink

/-! The five-packet data link with persistent UID allocators. Each direction
may lose, reorder, and finitely duplicate physical sends. -/

namespace DistributedAlgorithms.IOA.DataLink.FivePacketHandshake

variable {M : Type}

inductive Forward (M : Type)
  | need (senderUID : Nat)
  | data (receiverUID : Nat) (message : M)
  | cleanup (receiverUID : Nat)
  deriving DecidableEq

inductive Backward
  | accept (receiverUID senderUID : Nat)
  | ack (receiverUID : Nat)
  deriving DecidableEq

inductive Sender
  | idle
  | need (senderUID : Nat)
  | data (receiverUID : Nat)
  | crashed
  deriving DecidableEq

inductive Receiver (M : Type)
  | idle
  | accept (receiverUID senderUID : Nat)
  | ready (receiverUID : Nat) (message : M)
  | ack (receiverUID : Nat)
  | crashed
  deriving DecidableEq

def Receiver.last : Receiver M → Option Nat
  | .ready u _ | .ack u => some u
  | _ => none

def Receiver.clean (u : Nat) (r : Receiver M) : Receiver M :=
  match r with
  | .accept v _ | .ack v => if v = u then .idle else r
  | _ => r

/-- Submission identity is a trace annotation. The sender transmits just its payload. -/
structure Submission (M : Type) where
  submittedAt : Nat
  message : M

structure State (M : Type) where
  sender : Sender
  receiver : Receiver M
  senderUID : Nat
  receiverUID : Nat
  pending : List (Submission M)
  cleanups : List Nat
  oldAcks : List Nat

def State.initial : State M := ⟨.idle, .idle, 0, 0, [], [], []⟩

inductive Action (M : Type)
  | submit (message : M)
  | deliver (message : M)
  | choose
  | sendForward (body : Forward M)
  | receiveForward (body : Occurrence (Forward M))
  | sendBackward (body : Backward)
  | receiveBackward (body : Occurrence Backward)
  | crashSender
  | recoverSender
  | crashReceiver
  | recoverReceiver
  | idle

def State.onNeed (s : State M) (v : Nat) : State M :=
  match s.receiver with
  | .idle => {s with receiver := .accept s.receiverUID v, receiverUID := s.receiverUID + 1}
  | _ => s

def State.onData (s : State M) (u : Nat) (m : M) : State M :=
  match s.receiver with
  | .crashed => s
  | .accept v _ =>
    if v = u then {s with receiver := .ready u m}
    else {s with oldAcks := s.oldAcks ++ [u]}
  | _ => if s.receiver.last = some u then s
         else {s with oldAcks := s.oldAcks ++ [u]}

def State.onAccept (s : State M) (u v : Nat) : State M :=
  if s.sender = .crashed then s
  else if s.sender = .need v then {s with sender := .data u}
  else if s.sender = .data u then s
  else {s with cleanups := s.cleanups ++ [u]}

def State.onAck (s : State M) (u : Nat) : State M :=
  if s.sender = .crashed then s
  else
    let next := if s.sender = .data u then {s with sender := .idle, pending := s.pending.drop 1}
                else s
    {next with cleanups := s.cleanups ++ [u]}

def State.onForward (s : State M) : Forward M → State M
  | .need v => s.onNeed v
  | .data u m => s.onData u m
  | .cleanup u => {s with receiver := s.receiver.clean u}

def State.onBackward (s : State M) : Backward → State M
  | .accept u v => s.onAccept u v
  | .ack u => s.onAck u

/-- The counters are the only live protocol state carried across recovery.
The receiver emits application delivery separately from accepting data. -/
inductive Step (time : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step time s (.submit m)
      (if s.sender = .crashed then s else {s with pending := s.pending ++ [⟨time, m⟩]})
  | choose (idle : s.sender = .idle) (head : s.pending ≠ []) :
      Step time s .choose {s with sender := .need s.senderUID, senderUID := s.senderUID + 1}
  | sendNeed (v : Nat) (mode : s.sender = .need v) :
      Step time s (.sendForward (.need v)) s
  | sendData (u : Nat) (item : Submission M) (mode : s.sender = .data u)
      (head : s.pending.head? = some item) :
      Step time s (.sendForward (.data u item.message)) s
  | sendCleanup (u : Nat) (up : s.sender ≠ .crashed) (head : s.cleanups.head? = some u) :
      Step time s (.sendForward (.cleanup u)) {s with cleanups := s.cleanups.drop 1}
  | sendAccept (u v : Nat) (mode : s.receiver = .accept u v) :
      Step time s (.sendBackward (.accept u v)) s
  | sendAck (u : Nat) (up : s.receiver ≠ .crashed)
      (enabled : s.receiver = .ack u ∨ s.oldAcks.head? = some u) :
      Step time s (.sendBackward (.ack u))
        (if s.oldAcks.head? = some u then {s with oldAcks := s.oldAcks.drop 1} else s)
  | receiveForward (p : Occurrence (Forward M)) : Step time s (.receiveForward p) (s.onForward p.body)
  | receiveBackward (p : Occurrence Backward) : Step time s (.receiveBackward p) (s.onBackward p.body)
  | deliver (u : Nat) (m : M) (mode : s.receiver = .ready u m) :
      Step time s (.deliver m) {s with receiver := .ack u}
  | crashSender : Step time s .crashSender {s with sender := .crashed}
  | recoverSender (crashed : s.sender = .crashed) :
      Step time s .recoverSender {s with sender := .idle, pending := [], cleanups := []}
  | crashReceiver : Step time s .crashReceiver {s with receiver := .crashed}
  | recoverReceiver (crashed : s.receiver = .crashed) :
      Step time s .recoverReceiver {s with receiver := .idle, oldAcks := []}
  | idle : Step time s .idle s

/-- A physical delivery names an earlier send with exactly the received
value. Dropping a send requires no separate action. -/
structure Run (M : Type) where
  state : Nat → State M
  action : Nat → Action M
  start : state 0 = State.initial
  step : ∀ t, Step t (state t) (action t) (state (t + 1))
  forwardCause : ∀ t p, action t = .receiveForward p →
    p.sentAt < t ∧ action p.sentAt = .sendForward p.body
  backwardCause : ∀ t p, action t = .receiveBackward p →
    p.sentAt < t ∧ action p.sentAt = .sendBackward p.body

/-- Per-value strong loss limitation and finite duplication of physical
sends. The latter can be stated as draining every finite prefix of sends. -/
structure ChannelFair (r : Run M) : Prop where
  forwardLoss : ∀ p, Cofinal (fun t => r.action t = .sendForward p) →
    Cofinal (fun t => ∃ k, r.action t = .receiveForward ⟨k, p⟩)
  backwardLoss : ∀ p, Cofinal (fun t => r.action t = .sendBackward p) →
    Cofinal (fun t => ∃ k, r.action t = .receiveBackward ⟨k, p⟩)
  forwardDrain : ∀ cut, ∃ bound, ∀ t p, bound ≤ t →
    r.action t = .receiveForward p → cut ≤ p.sentAt
  backwardDrain : ∀ cut, ∃ bound, ∀ t p, bound ≤ t →
    r.action t = .receiveBackward p → cut ≤ p.sentAt

end DistributedAlgorithms.IOA.DataLink.FivePacketHandshake
