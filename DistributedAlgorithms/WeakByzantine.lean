import DistributedAlgorithms.NetworkConsensus

/-! Weak Byzantine agreement under failure-free unanimity. Two processes
exchange their inputs in round zero and retain the resulting decisions. -/
namespace DistributedAlgorithms.WeakByzantine

open ByzantineLower

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Every good process eventually decides, and good decisions agree across
observation times. Unanimity constrains decisions only in a failure-free run. -/
structure WeakCorrect (P : Protocol n S M) (r : Run n M) : Prop where
  termination : ∀ p, r.good p = true → ∃ t value, observe P r t p = some value
  validity : ∀ value, (∀ p, r.good p = true) → (∀ p, r.input p = value) →
    ∀ p, r.good p = true → ∀ t decision, observe P r t p = some decision → decision = value
  agreement : ∀ p q, r.good p = true → r.good q = true →
    ∀ t₁ t₂ v₁ v₂, observe P r t₁ p = some v₁ → observe P r t₂ q = some v₂ → v₁ = v₂

def WeakSolves (P : Protocol n S M) (f : Nat) : Prop :=
  ∀ r : Run n M, faultCount r ≤ f → WeakCorrect P r

theorem correct_to_weak {P : Protocol n S M} {r : Run n M} (h : Correct P r) :
    WeakCorrect P r where
  termination := h.termination
  validity v _ inputs := h.validity v (fun p _ => inputs p)
  agreement := h.agreement

theorem solves_to_weak {P : Protocol n S M} (h : Solves P f) : WeakSolves P f :=
  fun r budget => correct_to_weak (h r budget)

theorem eig_weak_solves (d : Bool) (f : Nat) (size : 3 * f < n) :
    WeakSolves (NetworkConsensus.eigProtocol (n := n) d f) f :=
  solves_to_weak (NetworkConsensus.eig_solves d f size)

open ByzantineConnectivity NetworkConsensus in
theorem graphEIG_weak_solves (d : Bool) (E : Adjacency n) (sym : Symmetric E)
    (hn : 2 ≤ n) (size : 3 * f < n) (robust : RobustConnectivity E (2 * f)) :
    WeakSolves (masked E (graphEIG d E sym f robust)) f :=
  solves_to_weak (graphEIG_solvesOn d E sym hn size robust)

def peer (p : Fin 2) : Fin 2 := if p = 0 then 1 else 0

/-- Exchange own inputs once. An omitted peer message contributes false to
the conjunction. The stored option is observable at every later boundary. -/
def twoProtocol : Protocol 2 (Bool × Option Bool) Bool where
  init _ bit := (bit, none)
  send p q t old := match t with
    | 0 => if p = q then none else some old.1
    | _ + 1 => none
  next p t old received := match t with
    | 0 => (old.1, some (old.1 && (received (peer p)).getD false))
    | _ + 1 => old
  decide _ _ old := old.2

theorem two_state_zero (r : Run 2 Bool) (p : Fin 2) :
    state twoProtocol r 0 p = (r.input p, none) := rfl

/-- The full first update uses the peer slot of this receiver's actual inbox.
It also describes the ghost state of a faulty receiver. -/
theorem two_state_one (r : Run 2 Bool) (p : Fin 2) :
    state twoProtocol r 1 p = (r.input p,
      some (r.input p && (inbox twoProtocol r 0 (state twoProtocol r 0) p (peer p)).getD false)) :=
  rfl

theorem two_state_persist (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    state twoProtocol r (t + 1) p = state twoProtocol r 1 p := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- The data determining a receiver's decision, after resolving the first
peer port against the static sender mask. -/
def firstValue (r : Run 2 Bool) (p : Fin 2) : Bool :=
  r.input p && (if r.good (peer p) then r.input (peer p) else (r.faultyWire 0 (peer p) p).getD false)

theorem two_state_succ (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    state twoProtocol r (t + 1) p = (r.input p, some (firstValue r p)) := by
  have remote : ∀ q : Fin 2, peer q ≠ q := by decide
  rw [two_state_persist, two_state_one]
  cases good : r.good (peer p) <;> simp [inbox, remote p, good, twoProtocol, firstValue]

theorem two_observe_zero (r : Run 2 Bool) (p : Fin 2) : observe twoProtocol r 0 p = none := rfl

theorem two_observe_succ (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (firstValue r p) := by
  unfold observe
  rw [two_state_succ]
  rfl

theorem two_observe_all_good (r : Run 2 Bool) (good : ∀ p, r.good p = true) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (r.input 0 && r.input 1) := by
  rw [two_observe_succ]
  have names : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  rcases names p with rfl | rfl <;> simp [firstValue, good, peer, Bool.and_comm]

private theorem observed_value (r : Run 2 Bool) (p : Fin 2) (t : Nat) (v : Bool)
    (seen : observe twoProtocol r t p = some v) : v = firstValue r p := by
  cases t with
  | zero => rw [two_observe_zero] at seen; contradiction
  | succ t => exact Option.some.inj (seen.symm.trans (two_observe_succ r t p))

theorem two_correct (r : Run 2 Bool) : WeakCorrect twoProtocol r := by
  constructor
  · intro p _
    exact ⟨1, firstValue r p, two_observe_succ r 0 p⟩
  · intro v good inputs p _ t d seen
    rw [observed_value r p t d seen]
    simp [firstValue, good, inputs]
  · intro p q hp hq t u a b ha hb
    rw [observed_value r p t a ha, observed_value r q u b hb]
    by_cases same : p = q
    · rw [same]
    · have other : ∀ i j : Fin 2, i ≠ j → peer i = j := by decide
      simp [firstValue, other p q same, other q p (Ne.symm same), hp, hq, Bool.and_comm]

theorem two_solves (f : Nat) : WeakSolves twoProtocol f := fun r _ => two_correct r

/-- Both inputs are true. Process 1 omits its packet to the sole good process 0. -/
def oneBad : Run 2 Bool where
  input _ := true
  good p := p == 0
  faultyWire _ _ _ := none

theorem oneBad_faultCount : faultCount oneBad = 1 := by decide

theorem oneBad_decisions (t : Nat) : observe twoProtocol oneBad (t + 1) 0 = some false ∧
    observe twoProtocol oneBad (t + 1) 1 = some true := by
  rw [two_observe_succ, two_observe_succ]
  decide

theorem not_strong : ¬ Correct twoProtocol oneBad := by
  intro strong
  exact Bool.false_ne_true (strong.validity true (fun _ _ => rfl) 0 rfl 1 false (oneBad_decisions 0).1)

/-- Enumerate nonempty outgoing peer ports of good senders in their actual
local states at the start of sending round `t`. -/
def honestSendsInRound (r : Run 2 Bool) (t : Nat) : Nat :=
  ((List.finRange 2).map fun p =>
    if r.good p then (List.finRange 2).countP fun q =>
      p != q && (twoProtocol.send p q t (state twoProtocol r t p)).isSome
    else 0).sum

/-- Total honest emissions in the sending rounds before a boundary. -/
def cumulativeHonestSends (r : Run 2 Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => cumulativeHonestSends r t + honestSendsInRound r t

theorem two_honest_sends_first (r : Run 2 Bool) :
    honestSendsInRound r 0 = (List.finRange 2).countP r.good := by
  rw [honestSendsInRound, show List.finRange 2 = [0, 1] from rfl]
  change (if r.good 0 then 1 else 0) + ((if r.good 1 then 1 else 0) + 0) = _
  cases h₀ : r.good 0 <;> cases h₁ : r.good 1 <;> simp [h₀, h₁]

theorem two_honest_sends_later (r : Run 2 Bool) (t : Nat) :
    honestSendsInRound r (t + 1) = 0 := by
  rw [honestSendsInRound, show List.finRange 2 = [0, 1] from rfl]
  change (if r.good 0 then 0 else 0) + ((if r.good 1 then 0 else 0) + 0) = 0
  simp

theorem two_cumulative_honest_sends_zero (r : Run 2 Bool) : cumulativeHonestSends r 0 = 0 := rfl

theorem two_cumulative_honest_sends (r : Run 2 Bool) (t : Nat) :
    cumulativeHonestSends r (t + 1) = (List.finRange 2).countP r.good := by
  induction t with
  | zero => exact (Nat.zero_add _).trans (two_honest_sends_first r)
  | succ t ih => rw [cumulativeHonestSends, two_honest_sends_later, Nat.add_zero, ih]

end DistributedAlgorithms.WeakByzantine
