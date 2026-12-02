import DistributedAlgorithms.GraphStopping

namespace DistributedAlgorithms.GraphStopping.Checks

open ByzantineConnectivity (Adjacency)
open StoppingConsensus (live)
open StoppingRounds (stopped)

universe w u v
variable {n f : Nat} {V : Type w} {S : Type u} {M : Type v}
variable (E : Adjacency n) (P : Protocol n V S M)

-- Expand the run quantifier so the input, static mask, and transcript can
-- each be chosen independently, including different faulty sends per recipient.
example : Solves E P f ↔ ∀ (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option M),
    (List.finRange n).countP (fun p => !(good p)) ≤ f → Correct E P ⟨x, good, wire⟩ := by
  constructor
  · intro solves x good wire budget
    exact solves ⟨x, good, wire⟩ budget
  · intro solves r budget
    exact solves r.input r.good r.faultyWire budget

example (r : Run n V M) (correct : Correct E P r) (a : V)
    (unanimous : ∀ p, r.good p = true → r.input p = a) (q : Fin n) (hq : r.good q = true)
    (t : Nat) (b : V) : observe E P r t q = some b → b = a :=
  correct.validity a unanimous q hq t b

example (r : Run n V M) (t : Nat) (s : Fin n → S) (q : Fin n) :
    inbox E P r t s q q = P.send q q t (s q) := by simp [inbox]

example (r : Run n V M) (t : Nat) (s : Fin n → S) (p q : Fin n) (hpq : p ≠ q)
    (edge : E p q = true) (bad : r.good p = false) :
    inbox E P r t s q p = r.faultyWire t p q := by simp [inbox, hpq, edge, bad]

example (r : Run n V M) (t : Nat) (s : Fin n → S) (p q : Fin n) (hpq : p ≠ q)
    (edge : E p q = true) (good : r.good p = true) (silent : P.send p q t (s p) = none) :
    inbox E P r t s q p = none := by simp [inbox, hpq, edge, good, silent]

example (r : Run n V M) (t : Nat) (s : Fin n → S) (p q : Fin n) (hpq : p ≠ q)
    (missing : E p q = false) : inbox E P r t s q p = none := by simp [inbox, hpq, missing]

variable (e : Execution n V)

example (e' : Execution n V) (q : Fin n) (own : e.input q = e'.input q) :
    stoppingState E P e 0 q = stoppingState E P e' 0 q := by
  rw [stoppingState_zero, stoppingState_zero, own]

example (t : Nat) (p q : Fin n) :
    (replay E P e).input = e.input ∧ (replay E P e).faultyWire t p q = arrival E P e t p q :=
  ⟨rfl, rfl⟩

example (h : Nat) (p : Fin n) :
    (extend e h).input = e.input ∧ (extend e h).fragment = e.fragment ∧
    (extend e h).stop p = (e.stop p).filter (· < h) := ⟨rfl, rfl, rfl⟩

example (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event E P (extend e h) j q = event E P e j q ∧ seen E P (extend e h) j q = seen E P e j q :=
  ⟨event_extend E P e h j hj q, seen_extend E P e h j hj q⟩

example (h j : Nat) (hj : j < h) (p q : Fin n) :
    arrival E P (extend e h) j p q = arrival E P e j p q :=
  arrival_extend E P e h j hj p q

example (q : Fin n) (t : Nat) (last : e.stop q = some t) :
    event E P e t q = P.decide q t (stoppingState E P e t q) ∧
    event E P e (t+1) q = none := by simp [event, live, last, Nat.not_succ_le_self]

variable (solves : Solves E P f) (budget : (stopped e.stop).length ≤ f)
include solves budget

example (q : Fin n) (hq : e.stop q = none) : ∃ t b, event E P e t q = some b :=
  (exercise_6_1 E P solves).survivorTermination e budget q hq

example (p q : Fin n) (hp : e.stop p = none) (hq : e.stop q = none) (k l : Nat) (a b : V) :
    event E P e k p = some a → event E P e l q = some b → a = b :=
  (exercise_6_1 E P solves).survivorAgreement e budget p q hp hq k l a b

example (a : V) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : V) :
    event E P e t q = some b → b = a :=
  (exercise_6_1 E P solves).unanimousValidity e budget a unanimous q t b

example (a : V) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : V) :
    seen E P e t q = some b → b = a := recorded_validity E P solves e budget a unanimous q t b

omit solves budget in
example (B : ByzantineLower.Protocol n S M) (h : ByzantineConnectivity.SolvesOn E B f) :
    Exercise61 E (.ofBinary B) f := exercise_6_1 E _ (solves_ofBinary E B h)

#print axioms state_zero
#print axioms state_succ
#print axioms Correct.termination
#print axioms Correct.agreement
#print axioms Correct.validity
#print axioms arrival_eq
#print axioms stoppingInbox_eq
#print axioms stoppingState_zero
#print axioms stoppingState_succ
#print axioms seen_witness
#print axioms replay_good_iff
#print axioms replay_faultCount
#print axioms replay_state
#print axioms replay_inbox
#print axioms replay_observe
#print axioms replay_seen
#print axioms stoppingState_extend
#print axioms arrival_extend
#print axioms event_extend
#print axioms seen_extend
#print axioms survivor_termination
#print axioms survivor_agreement
#print axioms survivor_validity
#print axioms event_validity
#print axioms recorded_validity
#print axioms Exercise61.survivorTermination
#print axioms Exercise61.survivorAgreement
#print axioms Exercise61.unanimousValidity
#print axioms exercise_6_1
#print axioms state_ofBinary
#print axioms observe_ofBinary
#print axioms solves_ofBinary

end DistributedAlgorithms.GraphStopping.Checks
