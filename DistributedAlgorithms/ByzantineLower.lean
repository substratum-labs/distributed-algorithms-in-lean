import Std

/-! Lemma 6.26: three deterministic processes cannot tolerate one Byzantine
fault. The six-copy cycle is a reference computation, not a consensus run.
The general population reduction and the two-process case are separate. -/
namespace DistributedAlgorithms.ByzantineLower

universe u v

/-- Uniform, unrestricted state/message types; every method may distinguish
identities, and every post-initialization method sees the global round/boundary.
`none` is an omitted message or an absent decision. -/
structure Protocol (n : Nat) (S : Type u) (M : Type v) where
  init : Fin n → Bool → S
  send : Fin n → Fin n → Nat → S → Option M
  next : Fin n → Nat → S → (Fin n → Option M) → S
  decide : Fin n → Nat → S → Option Bool

/-- Sending round, sender, receiver. In particular, faulty sends need not
broadcast the same value to different receivers. -/
abbrev Transcript (n : Nat) (M : Type v) := Nat → Fin n → Fin n → Option M

/-- The good mask is static. Faulty ports are an arbitrary external transcript;
no constraint is placed on a faulty process's input or decisions. -/
structure Run (n : Nat) (M : Type v) where
  input : Fin n → Bool
  good : Fin n → Bool
  faultyWire : Transcript n M

variable {n : Nat} {S : Type u} {M : Type v}

def faultCount (r : Run n M) : Nat :=
  (List.finRange n).countP (fun p => !(r.good p))

/-- Inbox arguments are receiver, then sender. Self messages always come from
the receiver's own old state, even for a faulty ghost. Other good ports use
the sender's old state; other faulty ports use the external transcript. -/
def inbox (P : Protocol n S M) (r : Run n M) (t : Nat) (s : Fin n → S)
    (q p : Fin n) : Option M :=
  if p = q then P.send q q t (s q)
  else if r.good p then P.send p q t (s p) else r.faultyWire t p q

def state (P : Protocol n S M) (r : Run n M) : Nat → Fin n → S
  | 0, p => P.init p (r.input p)
  | t + 1, p => P.next p t (state P r t p) (inbox P r t (state P r t) p)

/-- Faulty states above are only ghosts used to make the recursion total;
neither correctness nor good peer inboxes inspect their decisions/states. -/
def observe (P : Protocol n S M) (r : Run n M) (t : Nat) (p : Fin n) : Option Bool :=
  P.decide p t (state P r t p)

@[simp] theorem state_zero (P : Protocol n S M) (r : Run n M) (p : Fin n) :
    state P r 0 p = P.init p (r.input p) := rfl

theorem state_succ (P : Protocol n S M) (r : Run n M) (t : Nat) (p : Fin n) :
    state P r (t + 1) p = P.next p t (state P r t p)
      (inbox P r t (state P r t) p) := rfl

@[simp] theorem inbox_self (P : Protocol n S M) (r : Run n M) (t : Nat)
    (s : Fin n → S) (p : Fin n) :
    inbox P r t s p p = P.send p p t (s p) := by simp [inbox]

theorem inbox_good (P : Protocol n S M) (r : Run n M) (t : Nat)
    (s : Fin n → S) (q p : Fin n) (hp : r.good p = true) :
    inbox P r t s q p = P.send p q t (s p) := by
  by_cases h : p = q
  · subst p; simp [inbox]
  · simp [inbox, h, hp]

theorem inbox_faulty (P : Protocol n S M) (r : Run n M) (t : Nat)
    (s : Fin n → S) (q p : Fin n) (hne : p ≠ q) (hp : r.good p = false) :
    inbox P r t s q p = r.faultyWire t p q := by simp [inbox, hne, hp]

/-- Correctness constrains only good identities. Termination is eventual per
observer, with no common deadline. Validity constrains every actual decision;
agreement compares arbitrary, possibly different observation boundaries. -/
structure Correct (P : Protocol n S M) (r : Run n M) : Prop where
  termination : ∀ p, r.good p = true → ∃ t value, observe P r t p = some value
  validity : ∀ value, (∀ p, r.good p = true → r.input p = value) →
    ∀ p, r.good p = true → ∀ t decision,
      observe P r t p = some decision → decision = value
  agreement : ∀ p q, r.good p = true → r.good q = true →
    ∀ t₁ t₂ v₁ v₂, observe P r t₁ p = some v₁ →
      observe P r t₂ q = some v₂ → v₁ = v₂

/-- Quantifies all Boolean inputs, static masks within budget, and arbitrary
per-recipient transcripts, including transcripts computed from another run. -/
def Solves (P : Protocol n S M) (f : Nat) : Prop :=
  ∀ r : Run n M, faultCount r ≤ f → Correct P r

/-- Clones 0..5 are A0, B0, C0, A1, B1, C1. -/
def nominal (c : Fin 6) : Fin 3 := ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩

def cloneInput (c : Fin 6) : Bool := decide (3 ≤ c.val)

def previous (c : Fin 6) : Fin 6 := ⟨(c.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
def following (c : Fin 6) : Fin 6 := ⟨(c.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- The self slot is local; each other nominal identity has exactly one
adjacent copy. The routing table (columns A,B,C) is
  A0: (A0,B0,C1)    B0: (A0,B0,C0)    C0: (A1,B0,C0)
  A1: (A1,B1,C0)    B1: (A1,B1,C1)    C1: (A0,B1,C1). -/
def neighbor (c : Fin 6) (p : Fin 3) : Fin 6 :=
  if p = nominal c then c
  else if p = nominal (previous c) then previous c else following c

@[simp] theorem neighbor_self (c : Fin 6) : neighbor c (nominal c) = c := by
  simp [neighbor]

theorem nominal_neighbor : ∀ c p, nominal (neighbor c p) = p := by decide

/-- `p` is exactly the nominal identity of the routed sender. Sends retain
both actual nominal identities and the original global round. -/
def cycleInbox (P : Protocol 3 S M) (t : Nat) (s : Fin 6 → S)
    (c : Fin 6) (p : Fin 3) : Option M :=
  P.send p (nominal c) t (s (neighbor c p))

def cycleState (P : Protocol 3 S M) : Nat → Fin 6 → S
  | 0, c => P.init (nominal c) (cloneInput c)
  | t + 1, c => P.next (nominal c) t (cycleState P t c)
      (cycleInbox P t (cycleState P t) c)

def cycleObserve (P : Protocol 3 S M) (t : Nat) (c : Fin 6) : Option Bool :=
  P.decide (nominal c) t (cycleState P t c)

/-- Local-neighbor simulation in an actual three-process run. The hypotheses
specify only names, inputs, finite wiring, and the external faulty ports. No
state/decision equivalence is assumed. The proof inducts full good states
and compares inboxes one sender slot at a time. -/
theorem local_neighbor_simulation (P : Protocol 3 S M) (r : Run 3 M)
    (copy : Fin 3 → Fin 6)
    (names : ∀ p, r.good p = true → nominal (copy p) = p)
    (inputs : ∀ p, r.good p = true → r.input p = cloneInput (copy p))
    (neighbors : ∀ p q, r.good p = true → r.good q = true →
      neighbor (copy p) q = copy q)
    (ports : ∀ t p q, r.good p = true → r.good q = false →
      r.faultyWire t q p = P.send q p t (cycleState P t (neighbor (copy p) q))) :
    ∀ t p, r.good p = true → state P r t p = cycleState P t (copy p) := by
  intro t
  induction t with
  | zero =>
      intro p hp
      change P.init p (r.input p) = P.init (nominal (copy p)) (cloneInput (copy p))
      rw [names p hp, inputs p hp]
  | succ t ih =>
      intro p hp
      change P.next p t (state P r t p) (inbox P r t (state P r t) p) =
        P.next (nominal (copy p)) t (cycleState P t (copy p))
          (cycleInbox P t (cycleState P t) (copy p))
      rw [names p hp, ih p hp]
      congr 1
      funext q
      change inbox P r t (state P r t) p q =
        P.send q (nominal (copy p)) t (cycleState P t (neighbor (copy p) q))
      rw [names p hp]
      cases hq : r.good q with
      | true => rw [inbox_good P r t _ p q hq, ih q hq, neighbors p q hp hq]
      | false =>
          have hne : q ≠ p := by
            intro eq
            subst q
            simp [hp] at hq
          rw [inbox_faulty P r t _ p q hne hq]
          exact ports t p q hp hq

/-- The two unanimous-input runs and the mixed-input seam run. -/
inductive Pair where
  | zero | one | seam
  deriving DecidableEq, Repr

def pairGood : Pair → Fin 3 → Bool
  | .zero, p => p != 0
  | .one, p => p != 2
  | .seam, p => p != 1

/-- The value for the faulty identity is immaterial to the simulation. -/
def pairCopy : Pair → Fin 3 → Fin 6
  | .zero, p => ⟨p.val, Nat.lt_trans p.isLt (by decide)⟩
  | .one, p => ⟨p.val + 3, by omega⟩
  | .seam, p => if p = 0 then 3 else if p = 1 then 1 else 2

/-- A normal execution with two good identities. Its external transcript is
computed exclusively from the independently unfolded cycle. On the relevant
faulty ports this replays:
  zero: A0→B0, A1→C0; one: C0→A1, C1→B1; seam: B0→C0, B1→A1. -/
def pairRun (P : Protocol 3 S M) (pair : Pair) : Run 3 M where
  input p := cloneInput (pairCopy pair p)
  good := pairGood pair
  faultyWire t p q := P.send p q t (cycleState P t (neighbor (pairCopy pair q) p))

theorem pair_names (pair : Pair) :
    ∀ p, pairGood pair p = true → nominal (pairCopy pair p) = p := by
  cases pair <;> decide

theorem pair_neighbors (pair : Pair) :
    ∀ p q, pairGood pair p = true → pairGood pair q = true →
      neighbor (pairCopy pair p) q = pairCopy pair q := by
  cases pair <;> decide

@[simp] theorem pair_faultCount (P : Protocol 3 S M) (pair : Pair) :
    faultCount (pairRun P pair) = 1 := by
  cases pair <;> rfl

theorem pair_state (P : Protocol 3 S M) (pair : Pair) (t : Nat) (p : Fin 3)
    (hp : pairGood pair p = true) :
    state P (pairRun P pair) t p = cycleState P t (pairCopy pair p) := by
  apply local_neighbor_simulation P (pairRun P pair) (pairCopy pair)
    (pair_names pair) (by intro p _; rfl) (pair_neighbors pair)
    (by intro t p q _ _; rfl) t p hp

theorem pair_observe (P : Protocol 3 S M) (pair : Pair) (t : Nat) (p : Fin 3)
    (hp : pairGood pair p = true) :
    observe P (pairRun P pair) t p = cycleObserve P t (pairCopy pair p) := by
  unfold observe cycleObserve
  rw [pair_state P pair t p hp, pair_names pair p hp]

/-- Lemma 6.26, for arbitrary uniform types and arbitrary identity/round-aware
deterministic methods. Termination and honest-input unanimity force opposite
cycle decisions at independently obtained times; the actual seam run preserves
both, contradicting cross-time agreement. No property of `Solves` is applied
to the six-copy cycle itself. -/
theorem no_three_process_protocol (P : Protocol 3 S M) : ¬ Solves P 1 := by
  intro solves
  have zero := solves (pairRun P .zero) (by simp)
  have one := solves (pairRun P .one) (by simp)
  have seam := solves (pairRun P .seam) (by simp)
  obtain ⟨t₀, v₀, h₀⟩ := zero.termination 2 (by rfl)
  obtain ⟨t₁, v₁, h₁⟩ := one.termination 0 (by rfl)
  have vzero : v₀ = false := zero.validity false
    (by change ∀ p, pairGood .zero p = true → cloneInput (pairCopy .zero p) = false; decide)
    2 (by rfl) t₀ v₀ h₀
  have vone : v₁ = true := one.validity true
    (by change ∀ p, pairGood .one p = true → cloneInput (pairCopy .one p) = true; decide)
    0 (by rfl) t₁ v₁ h₁
  have c₀ : cycleObserve P t₀ 2 = some false := by
    simpa [pair_observe P .zero t₀ 2 (by decide), pairCopy, vzero] using h₀
  have c₁ : cycleObserve P t₁ 3 = some true := by
    simpa [pair_observe P .one t₁ 0 (by decide), pairCopy, vone] using h₁
  have s₀ : observe P (pairRun P .seam) t₀ 2 = some false := by
    rw [pair_observe P .seam t₀ 2 (by decide)]
    exact c₀
  have s₁ : observe P (pairRun P .seam) t₁ 0 = some true := by
    rw [pair_observe P .seam t₁ 0 (by decide)]
    exact c₁
  exact Bool.false_ne_true (seam.agreement 2 0 (by rfl) (by rfl) t₀ t₁ false true s₀ s₁)

end DistributedAlgorithms.ByzantineLower
