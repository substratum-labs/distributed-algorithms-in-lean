import DistributedAlgorithms.StoppingConsensus

/-!
# Source-signed EIG trees and their synchronous execution

Nancy A. Lynch, *Distributed Algorithms* (Morgan Kaufmann, 1996), §§6.2.3–4,
printed pp. 115–116, Exercise 6.16. Chapter 6 ·
[English](../docs/chapter-06.en.md#section-6-5).

One trusted source signs values in one run. A source credential is identified
by its domain and value. Any holder may copy it. Giving the adversary access to
the union of the initial stocks overapproximates possession and includes every
credential obtainable by copying a legal initial credential. Process signatures
cover that credential and the whole path up to and including the signer.



-/

namespace DistributedAlgorithms.SourceSignedEIG

inductive Mode where
  | ordinary
  | optimized
  deriving DecidableEq, Repr

structure Credential (V : Type) where
  domain : Nat
  value : V
  deriving DecidableEq, Repr

/-- The outermost signature is first in storage. `label` reads the EIG path
from the root to the child, ending at the physical sender. -/
structure Report (n : Nat) (V : Type) where
  source : Credential V
  outerFirst : List (Fin n)
  deriving DecidableEq, Repr

variable {n : Nat} {V : Type}

def Report.label (c : Report n V) := c.outerFirst.reverse

def Report.sign (c : Report n V) (p : Fin n) : Report n V :=
  {c with outerFirst := p :: c.outerFirst}

/-- A bundle preserves the parser's entry order. `none` represents rejected
bytes, including structurally undecodable data or a corrupt seal. Parsed
candidates still undergo source, exact-prefix, port and timing checks. -/
abbrev Bundle (n : Nat) (V : Type) := List (Option (Report n V))

/-- Fix the recipient-specific traffic transcript of one run. Any choices of
an adaptive adversary along that run give such a transcript. Verification uses
the honest sends actually made along it. Faulty readouts are arbitrary. -/
structure Execution (n : Nat) (V : Type) where
  domain : Nat
  f : Nat
  default : V
  good : Fin n → Bool
  input : Fin n → V
  faultyStock : Fin n → List V
  traffic : Nat → Fin n → Fin n → Bundle n V
  faultyObserve : Nat → Fin n → Option V := fun _ _ => none

def stock (e : Execution n V) (p : Fin n) :=
  if e.good p then [e.input p] else e.faultyStock p

def supply (e : Execution n V) := (List.finRange n).flatMap (stock e)

def faulty (e : Execution n V) := (List.finRange n).filter fun p => !e.good p

/-- The only schedule restriction is on the static population. -/
def Admissible (e : Execution n V) := (faulty e).length ≤ e.f ∧ e.f < n

instance (e : Execution n V) : Decidable (Admissible e) :=
  inferInstanceAs (Decidable ((faulty e).length ≤ e.f ∧ e.f < n))

def root (e : Execution n V) (p : Fin n) : Report n V :=
  ⟨⟨e.domain, e.input p⟩, []⟩

/-- The latest layer and the older non-null decorations, in arrival order. -/
structure Local (n : Nat) (V : Type) where
  older : List (Report n V)
  layer : List (Report n V)
  deriving Repr

def Local.slots (s : Local n V) := s.older ++ s.layer

/-- Query a chronological label. An unwritten or null slot has no value. -/
def Local.lookup (s : Local n V) (label : List (Fin n)) : Option V :=
  (s.slots.find? fun c => c.outerFirst == label.reverse).map (·.source.value)

def Local.values (s : Local n V) := s.slots.map (·.source.value)

variable [DecidableEq V]

def different (own : V) (c : Report n V) := c.source.value != own

/-- At a positive boundary only a conflict in the latest layer can still
trigger a send. Port order and the order of valid entries break ties. -/
def parents (mode : Mode) (own : V) (s : Local n V) : List (Report n V) :=
  match mode with
  | .ordinary => s.layer
  | .optimized =>
    if s.older.any (different own) then []
    else (s.layer.find? (different own)).toList

/-- Send index zero is round one. Only the preceding local state, input and
public run parameters are available to the signing algorithm. -/
def localOut (mode : Mode) (own : Credential V) (k : Nat) (p : Fin n) (s : Local n V) :=
  if k = 0 then [(⟨own, []⟩ : Report n V).sign p]
  else ((parents mode own.value s).filter fun c => p ∉ c.outerFirst).map (·.sign p)

/-- Per-signer history used by the interpretation of ideal verification. -/
abbrev Log (n : Nat) (V : Type) := Vector (List (Report n V)) n

def signatures (e : Execution n V) (log : Log n V) (source : Credential V) :
    List (Fin n) → Bool
  | [] => true
  | p :: ps =>
    (!e.good p || (log[p.val]).contains ⟨source, p :: ps⟩) && signatures e log source ps

/-- Every receiver uses the same verifier, including on self delivery. An old
signature still verifies in a later enclosing path. Timing applies to the
outer message, whose last signer must equal the authenticated physical port. -/
def valid (e : Execution n V) (log : Log n V) (round : Nat) (port : Fin n)
    (c : Report n V) : Bool :=
  decide (c.source.domain = e.domain ∧ c.source.value ∈ supply e ∧
    c.outerFirst.length = round ∧ c.outerFirst.head? = some port ∧
    c.outerFirst.Nodup ∧ signatures e log c.source c.outerFirst = true)

/-- Keep the first independently valid entry for each label in a port bundle.
The first occurrence of each valid label determines its place in the layer. -/
def decorate (xs : List (Report n V)) :=
  (xs.map Report.outerFirst).eraseDups.filterMap fun path =>
    xs.find? fun c => c.outerFirst == path

def receivePort (e : Execution n V) (log : Log n V) (round : Nat) (port : Fin n)
    (wire : Bundle n V) :=
  decorate ((wire.filterMap id).filter (valid e log round port))

structure Boundary (n : Nat) (V : Type) where
  nodes : Vector (Local n V) n
  log : Log n V

/-- Materialize the send phase once, before computing any receiver's step. -/
def boxes (mode : Mode) (e : Execution n V) (k : Nat) (b : Boundary n V) : Log n V :=
  Vector.ofFn fun p => if e.good p = true ∧ k ≤ e.f then
    localOut mode (root e p).source k p b.nodes[p.val] else []

omit [DecidableEq V] in
def extend (old now : Log n V) : Log n V :=
  Vector.ofFn fun p => now[p.val] ++ old[p.val]

omit [DecidableEq V] in
def wire (e : Execution n V) (k : Nat) (now : Log n V) (p q : Fin n) : Bundle n V :=
  if e.good p then now[p.val].map some
  else e.traffic (k+1) p q

def incoming (e : Execution n V) (k : Nat) (now log : Log n V) (q : Fin n) :=
  if k ≤ e.f then
    (List.finRange n).flatMap fun p => receivePort e log (k+1) p (wire e k now p q)
  else []

def step (mode : Mode) (e : Execution n V) (k : Nat) (b : Boundary n V) : Boundary n V :=
  let now := boxes mode e k b
  let log := extend b.log now
  ⟨Vector.ofFn (fun q => ⟨b.nodes[q.val].slots, incoming e k now log q⟩), log⟩

def run (mode : Mode) (e : Execution n V) : Nat → Boundary n V
  | 0 => ⟨Vector.ofFn (fun p => ⟨[], [root e p]⟩), Vector.replicate n []⟩
  | k+1 => step mode e k (run mode e k)

/-- Local algorithm state. At a faulty index this is just a shadow receiver.
Faulty traffic and observations are supplied independently by the adversary. -/
def localState (mode : Mode) (e : Execution n V) (t : Nat) (q : Fin n) :=
  (run mode e t).nodes[q.val]

/-- Round-numbered honest broadcast. Faulty ports and round zero return empty. -/
def sent (mode : Mode) (e : Execution n V) : Nat → Fin n → List (Report n V)
  | 0, _ => []
  | k+1, p => (boxes mode e k (run mode e k))[p.val]

/-- The recipient-specific raw bundle on a physical port, including omissions. -/
def delivery (mode : Mode) (e : Execution n V) : Nat → Fin n → Fin n → Bundle n V
  | 0, _, _ => []
  | k+1, p, q => wire e k (boxes mode e k (run mode e k)) p q

def decision (mode : Mode) (e : Execution n V) (q : Fin n) :=
  StoppingConsensus.decideValue e.default (localState mode e (e.f+1) q).values

def observe (mode : Mode) (e : Execution n V) (q : Fin n) (t : Nat) : Option V :=
  if e.good q then
    if e.f+1 ≤ t then some (decision mode e q) else none
  else e.faultyObserve t q

end DistributedAlgorithms.SourceSignedEIG
