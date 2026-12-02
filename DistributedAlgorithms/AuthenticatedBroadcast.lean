import Std

/-! Round-indexed broadcast with ideal transferable signatures. The verifier checks
candidate certificates. Its assumed correctness and unforgeability are stated
over locally computed outgoing records in `HonestOutputsVerify` and `Authentic`. -/
namespace DistributedAlgorithms.AuthenticatedBroadcast

/-- The session and origin are both covered by every signature. -/
structure Certificate (n : Nat) (V : Type) where
  session : Nat
  origin : Fin n
  value : V
  signers : List (Fin n)
  deriving DecidableEq, Repr

/-- Well-formed signed bytes have a nonempty, origin-led, distinct chain. -/
def wellFormed {n : Nat} {V : Type} (c : Certificate n V) : Bool :=
  c.signers.head? == some c.origin && decide c.signers.Nodup

/-- Syntactic and timing checks after signature verification. -/
def accept {n : Nat} {V : Type} (session : Nat) (origin : Fin n)
    (round : Nat) (c : Certificate n V) : Bool :=
  c.session == session && c.origin == origin && c.signers.length == round &&
    wellFormed c

/-- Extend the entire preceding chain; callers check freshness. -/
def relay {n : Nat} {V : Type} (signer : Fin n) (c : Certificate n V) : Certificate n V :=
  { c with signers := c.signers ++ [signer] }

/-- Local acceptance additionally checks the independent verification result. -/
def received {n : Nat} {V : Type} (verify : Certificate n V → Bool)
    (session : Nat) (origin : Fin n) (round : Nat)
    (inbox : List (Certificate n V)) : List (Certificate n V) :=
  inbox.filter (fun c => verify c && accept session origin round c)

/-- A relay forwards every previously accepted chain in which it is fresh. -/
def outbox {n : Nat} {V : Type} (signer : Fin n)
    (accepted : List (Certificate n V)) : List (Certificate n V) :=
  (accepted.filter (fun c => !(c.signers.contains signer))).map (relay signer)

/-- Values accumulate without requiring an ordering on the value type. -/
def remember {n : Nat} {V : Type} [DecidableEq V] (values : List V)
    (accepted : List (Certificate n V)) : List V :=
  (values ++ accepted.map Certificate.value).eraseDups

/-- The origin creates its own initial signed report. -/
def initial {n : Nat} {V : Type} (session : Nat) (origin : Fin n) (value : V) : Certificate n V :=
  ⟨session, origin, value, [origin]⟩

/-- Outgoing records computed from the immediately preceding boundary's accepted
    packets. The caller supplies only a correct process's local history. -/
def phaseOut {n : Nat} {V : Type} (session : Nat) (origin : Fin n)
    (input : Fin n → V) (round : Nat) (signer : Fin n)
    (previous : List (Certificate n V)) : List (Certificate n V) :=
  if round = 1 then
    if signer = origin then [initial session origin (input origin)] else []
  else if 2 ≤ round then outbox signer previous else []

/-- The arbitrary inbox contains adversarial bytes, indexed by round, sender
    port and receiver. The verifier is abstract until constrained by an ideal
    authenticity condition on the computed outputs. -/
structure Execution (n : Nat) (V : Type) where
  session : Nat
  origin : Fin n
  f : Nat
  input : Fin n → V
  good : Fin n → Bool
  verify : Certificate n V → Bool
  adversarial : Nat → Fin n → Fin n → List (Certificate n V)

/-- Arbitrary per-recipient traffic occupies faulty ports during active rounds. -/
def faultyInbox {n : Nat} {V : Type} (e : Execution n V) (round : Nat) (p q : Fin n) :=
  if !e.good p && round ≤ e.f+1 then e.adversarial round p q else []

structure Local (n : Nat) (V : Type) where
  accepted : List (Certificate n V)
  values : List V

/-- Boundary states. A correct sender's entire outbox is delivered to every
    recipient, including itself as local simulation; arbitrary traffic is
    separate. Verification and the timing check are applied at reception. -/
def run {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V) :
    Nat → Fin n → Local n V
  | 0 => fun _ => ⟨[], []⟩
  | k + 1 => fun receiver =>
    let old := run e k
    let arrival := (List.finRange n).flatMap fun sender =>
      (if e.good sender && k + 1 ≤ e.f + 1 then phaseOut e.session e.origin e.input (k + 1)
          sender (old sender).accepted else []) ++ faultyInbox e (k + 1) sender receiver
    let accepted := received e.verify e.session e.origin (k + 1) arrival
    ⟨accepted, remember (old receiver).values accepted⟩

/-- Honest output records computed from the boundary immediately before send. -/
def sent {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V)
    (round : Nat) (signer : Fin n) : List (Certificate n V) :=
  if e.good signer && round ≤ e.f + 1 then
    match round with
    | 0 => []
    | k + 1 => phaseOut e.session e.origin e.input (k + 1) signer (run e k signer).accepted
  else []

/-- Ideal authenticity, stated only in terms of exact computed output records.
    This is an execution restriction, not a theorem or an axiom. Each honest
    occurrence of a signer must have emitted that precise prefix by reception. -/
def Authentic {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V) : Prop :=
  ∀ k port receiver c, c ∈ faultyInbox e k port receiver → e.verify c = true → wellFormed c = true →
    c.session = e.session → c.origin = e.origin →
    ∀ j signer, 0 < j → j ≤ c.signers.length → c.signers[j - 1]? = some signer →
      e.good signer = true →
      ∃ t, t ≤ k ∧ { c with signers := c.signers.take j } ∈ sent e t signer

/-- Correctly generated output records pass the verification abstraction. -/
def HonestOutputsVerify {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V) : Prop :=
  ∀ k signer c, c ∈ sent e k signer → e.verify c = true

/-- Acceptance enforces the exact round, independently of signature validity. -/
theorem accepted_length {n : Nat} {V : Type} (session : Nat) (origin : Fin n)
    (round : Nat) (c : Certificate n V) (h : accept session origin round c = true) :
    c.signers.length = round := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- Accumulated values are retained across a boundary. -/
theorem retains {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V)
    (k : Nat) (p : Fin n) (v : V) (h : v ∈ (run e k p).values) :
    v ∈ (run e (k + 1) p).values := by
  simp only [run, remember, List.mem_eraseDups, List.mem_append]
  exact Or.inl h

end DistributedAlgorithms.AuthenticatedBroadcast
