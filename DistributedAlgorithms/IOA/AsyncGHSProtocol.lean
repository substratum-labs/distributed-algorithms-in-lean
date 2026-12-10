import DistributedAlgorithms.IOA.AsyncSpanningTreeModel

/-! An executable local semantics for the GHS protocol. The three queues at
the network boundary are separate: incoming work, pending transmissions,
and the transport channel for each directed port. -/
namespace DistributedAlgorithms.GHS.Protocol

inductive Status where
  | basic | branch | rejected
  deriving DecidableEq, Repr

inductive Mode where
  | searching | settled
  deriving DecidableEq, Repr

inductive Phase where
  | asleep | searching | settled | halted
  deriving DecidableEq, Repr

inductive Packet where
  | connect (level : Nat)
  | initiate (level core : Nat) (mode : Mode)
  | test (level : Nat) (core : Option Nat)
  | accept | reject
  | report (best : Option Nat)
  | changeRoot
  deriving DecidableEq, Repr

structure State (Port : Type) where
  phase : Phase
  level : Nat
  core : Option Nat
  status : Port → Status
  parent : Option Port
  testing : Option Port
  bestHop : Option Port
  bestWeight : Option Nat
  reportsDue : Nat
  inbox : List (Port × Packet)
  outbox : List (Port × Packet)
  stopped : Bool

def initial : State Port :=
  ⟨.asleep, 0, none, fun _ => .basic, none, none, none, none, 0, [], [], false⟩

variable {Port : Type} [DecidableEq Port]

def least (weight : Port → Nat) : List Port → Option Port
  | [] => none
  | e :: rest =>
    match least weight rest with
    | none => some e
    | some d => some (if weight e ≤ weight d then e else d)

def emit (s : State Port) (e : Port) (m : Packet) : State Port :=
  { s with outbox := s.outbox ++ [(e,m)] }

def select (s : State Port) (e : Port) : State Port :=
  { s with status := Function.update s.status e .branch }

def rejectBasic (s : State Port) (e : Port) : State Port :=
  if s.status e = .basic then
    { s with status := Function.update s.status e .rejected }
  else s

def wake (ports : List Port) (weight : Port → Nat) (s : State Port) : State Port :=
  if s.phase = .asleep then
    match least weight ports with
    | none => { s with phase := .halted }
    | some p => emit (select {s with phase := .settled, level := 0, reportsDue := 0} p)
        p (.connect 0)
  else s

def relayReport (s : State Port) : State Port :=
  if s.reportsDue = 0 ∧ s.testing = none then
    match s.parent with
    | none => s
    | some p => emit {s with phase := .settled} p (.report s.bestWeight)
  else s

def probe (ports : List Port) (weight : Port → Nat) (s : State Port) : State Port :=
  match least weight (ports.filter fun e => s.status e == .basic) with
  | none => relayReport {s with testing := none}
  | some p => emit {s with testing := some p} p (.test s.level s.core)

/-- None represents an unbounded candidate weight. -/
def improves (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => x < y
  | some _, none => true
  | none, _ => false

def updateBest (s : State Port) (p : Port) (w : Option Nat) : State Port :=
  if improves w s.bestWeight then {s with bestHop := some p, bestWeight := w} else s

def followBest (s : State Port) : State Port :=
  match s.bestHop with
  | none => s
  | some p =>
    if s.status p = .branch then emit s p .changeRoot
    else emit (select s p) p (.connect s.level)

def defer (s : State Port) (p : Port) (m : Packet) : State Port :=
  {s with inbox := s.inbox ++ [(p, m)]}

def receiveConnect (ports : List Port) (weight : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) : State Port :=
  let s := wake ports weight s
  if l < s.level then
    let joined := select s p
    match s.core with
    | none => joined
    | some f =>
      if s.phase = .searching then
        emit {joined with reportsDue := s.reportsDue + 1} p (.initiate s.level f .searching)
      else emit joined p (.initiate s.level f .settled)
  else if s.status p = .basic then defer s p (.connect l)
  else emit s p (.initiate (s.level + 1) (weight p) .searching)

def receiveInitiate (ports : List Port) (weight : Port → Nat)
    (s : State Port) (p : Port) (l f : Nat) (m : Mode) : State Port :=
  let children := ports.filter fun e => e != p && s.status e == .branch
  let next := {s with
    level := l
    core := some f
    phase := match m with | .searching => .searching | .settled => .settled
    parent := some p
    bestHop := none
    bestWeight := none
    reportsDue := s.reportsDue + if m = .searching then children.length else 0
    outbox := s.outbox ++ children.map (fun e => (e, .initiate l f m)) }
  if m = .searching then probe ports weight next else next

def receiveTest (ports : List Port) (weight : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) (f : Option Nat) : State Port :=
  let s := wake ports weight s
  if l > s.level then defer s p (.test l f)
  else if f ≠ s.core then emit s p .accept
  else
    let next := rejectBasic s p
    if s.testing = some p then probe ports weight next else emit next p .reject

def receiveReport (s : State Port) (p : Port) (w : Option Nat) : State Port :=
  if s.parent ≠ some p then
    relayReport (updateBest {s with reportsDue := s.reportsDue - 1} p w)
  else if s.phase = .searching then defer s p (.report w)
  else if improves s.bestWeight w then followBest s
  else if w = none ∧ s.bestWeight = none then {s with phase := .halted}
  else s

/-- Interpret one serviced packet. Network delivery itself only adds to the
receiver's inbox. A deferred packet goes behind previously delivered work. -/
def dispatch (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) : Packet → State Port
  | .connect l => receiveConnect ports weight s p l
  | .initiate l f m => receiveInitiate ports weight s p l f m
  | .test l f => receiveTest ports weight s p l f
  | .accept => relayReport (updateBest {s with testing := none} p (some (weight p)))
  | .reject => probe ports weight (rejectBasic s p)
  | .report w => receiveReport s p w
  | .changeRoot => followBest s

def handle (ports : List Port) (weight : Port → Nat) (s : State Port) : State Port :=
  match s.inbox with
  | [] => s
  | (p, m) :: rest => dispatch ports weight {s with inbox := rest} p m

end DistributedAlgorithms.GHS.Protocol

