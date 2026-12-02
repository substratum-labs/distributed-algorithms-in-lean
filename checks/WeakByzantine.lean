import DistributedAlgorithms.WeakByzantine

open DistributedAlgorithms
open ByzantineLower WeakByzantine

section Specification

variable {n f : Nat} {S : Type u} {M : Type v} {P : Protocol n S M} {r : Run n M}

example (h : Correct P r) : WeakCorrect P r := correct_to_weak h
example (h : Solves P f) : WeakSolves P f := solves_to_weak h
example (h : WeakSolves P f) (budget : faultCount r ≤ f) : WeakCorrect P r := h r budget

example (h : WeakCorrect P r) (p : Fin n) (hp : r.good p = true) :
    ∃ t v, observe P r t p = some v := h.termination p hp

example (h : WeakCorrect P r) (v : Bool) (good : ∀ p, r.good p = true)
    (inputs : ∀ p, r.input p = v) (p : Fin n) (t : Nat) (d : Bool)
    (seen : observe P r t p = some d) : d = v :=
  h.validity v good inputs p (good p) t d seen

example (h : WeakCorrect P r) (p q : Fin n) (hp : r.good p = true) (hq : r.good q = true)
    (t u : Nat) (a b : Bool) (ha : observe P r t p = some a) (hb : observe P r u q = some b) :
    a = b := h.agreement p q hp hq t u a b ha hb

example (d : Bool) (size : 3 * f < n) : WeakSolves (NetworkConsensus.eigProtocol (n := n) d f) f :=
  eig_weak_solves d f size

open ByzantineConnectivity NetworkConsensus in
example (d : Bool) (E : Adjacency n) (sym : Symmetric E) (hn : 2 ≤ n) (size : 3 * f < n)
    (robust : RobustConnectivity E (2 * f)) :
    WeakSolves (masked E (graphEIG d E sym f robust)) f :=
  graphEIG_weak_solves d E sym hn size robust

end Specification

-- Every observer, including a faulty ghost, keeps both components of its first updated state.
example (r : Run 2 Bool) (p : Fin 2) :
    state twoProtocol r 0 p = (r.input p, none) ∧ observe twoProtocol r 0 p = none := by
  exact ⟨two_state_zero r p, two_observe_zero r p⟩

example (r : Run 2 Bool) (p : Fin 2) :
    state twoProtocol r 1 p = (r.input p,
      some (r.input p && (inbox twoProtocol r 0 (state twoProtocol r 0) p (peer p)).getD false)) :=
  two_state_one r p

example (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    state twoProtocol r (t + 1) p = state twoProtocol r 1 p := two_state_persist r t p

example (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (r.input p && (if r.good (peer p) then
      r.input (peer p) else (r.faultyWire 0 (peer p) p).getD false)) :=
  two_observe_succ r t p

example (r : Run 2 Bool) (good : ∀ p, r.good p = true) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (r.input 0 && r.input 1) :=
  two_observe_all_good r good t p

example (r : Run 2 Bool) : WeakCorrect twoProtocol r := two_correct r
example (f : Nat) : WeakSolves twoProtocol f := two_solves f
example : WeakSolves twoProtocol 0 ∧ WeakSolves twoProtocol 1 ∧
    WeakSolves twoProtocol 2 ∧ WeakSolves twoProtocol 7 :=
  ⟨two_solves _, two_solves _, two_solves _, two_solves _⟩

-- A false payload is an actual send. Check all ports, including the excluded self slots.
example : ∀ p q : Fin 2, ∀ b : Bool, twoProtocol.send p q 0 (b, none) =
    (if p = q then none else some b) := by decide
example (t : Nat) (p q : Fin 2) (s : Bool × Option Bool) :
    twoProtocol.send p q (t + 1) s = none := rfl

private def fixture (g₀ g₁ a b : Bool) : Run 2 Bool where
  input p := if p = 0 then a else b
  good p := if p = 0 then g₀ else g₁
  faultyWire t sender receiver :=
    if t = 0 ∧ sender = 1 ∧ receiver = 0 then none else some true

-- All four masks and all four input pairs. The two faulty peer ports behave differently.
example : ∀ g₀ g₁ a b : Bool,
    let r := fixture g₀ g₁ a b
    state twoProtocol r 1 0 = (a, some (a && (if g₁ then b else false))) ∧
    state twoProtocol r 1 1 = (b, some (b && (if g₀ then a else true))) ∧
    observe twoProtocol r 3 0 = some (a && (if g₁ then b else false)) ∧
    observe twoProtocol r 3 1 = some (b && (if g₀ then a else true)) := by decide

example (r : Run 2 Bool) : cumulativeHonestSends r 0 = 0 := two_cumulative_honest_sends_zero r
example (r : Run 2 Bool) (t : Nat) :
    cumulativeHonestSends r (t + 1) = (List.finRange 2).countP r.good :=
  two_cumulative_honest_sends r t

example : ∀ a b : Bool,
    cumulativeHonestSends (fixture false false a b) 3 = 0 ∧
    cumulativeHonestSends (fixture false true a b) 3 = 1 ∧
    cumulativeHonestSends (fixture true false a b) 3 = 1 ∧
    cumulativeHonestSends (fixture true true a b) 3 = 2 := by decide

-- A good receiver gets an omission; the ghost receives the good sender's true input.
example : (∀ p, oneBad.input p = true) ∧ oneBad.good 0 = true ∧ oneBad.good 1 = false ∧
    oneBad.faultyWire 0 1 0 = none ∧ faultCount oneBad = 1 := by decide
example : state twoProtocol oneBad 1 0 = (true, some false) ∧
    state twoProtocol oneBad 1 1 = (true, some true) ∧
    observe twoProtocol oneBad 1 0 = some false ∧ observe twoProtocol oneBad 1 1 = some true := by
  decide
example : WeakCorrect twoProtocol oneBad ∧ ¬ Correct twoProtocol oneBad :=
  ⟨two_correct oneBad, not_strong⟩

#print axioms correct_to_weak
#print axioms solves_to_weak
#print axioms eig_weak_solves
#print axioms graphEIG_weak_solves
#print axioms two_state_zero
#print axioms two_state_one
#print axioms two_state_persist
#print axioms two_state_succ
#print axioms two_observe_zero
#print axioms two_observe_succ
#print axioms two_observe_all_good
#print axioms two_correct
#print axioms two_solves
#print axioms oneBad_faultCount
#print axioms oneBad_decisions
#print axioms not_strong
#print axioms two_honest_sends_first
#print axioms two_honest_sends_later
#print axioms two_cumulative_honest_sends_zero
#print axioms two_cumulative_honest_sends
