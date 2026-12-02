import DistributedAlgorithms.StoppingPrefix

namespace DistributedAlgorithms.StoppingPrefix.Checks

open StoppingConsensus (live)
open StoppingRounds (Execution Program run event arrival stopped)
open StoppingReplay (adapter)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v} (A : Program n S M) (e : Execution n)

example (h : Nat) :
    (extend e h).input = e.input ∧ (extend e h).fragment = e.fragment := ⟨rfl, rfl⟩

example (h k : Nat) (p : Fin n) :
    (extend e h).stop p = some k ↔ e.stop p = some k ∧ k < h :=
  extend_stop_some_iff e h p k

example (h : Nat) (p : Fin n) : live e.stop h p = true → (extend e h).stop p = none :=
  (extend_survivor_iff e h p).2

example (h : Nat) : (stopped (extend e h).stop).length ≤ (stopped e.stop).length :=
  extend_fault_count_le e h

example (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    live (extend e h).stop j q = live e.stop j q := live_extend e h j hj q

-- These projections quantify over frozen processes as well as live ones.
example (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    (run A (extend e h) j q).state = (run A e j q).state ∧
    (run A (extend e h) j q).seen = (run A e j q).seen := by
  rw [run_extend A e h j hj]
  exact ⟨rfl, rfl⟩

example (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event A (extend e h) j q = event A e j q := event_extend A e h j hj q

example (h j : Nat) (hj : j < h) (p q : Fin n) :
    arrival A (extend e h) j p q = arrival A e j p q := arrival_extend A e h j hj p q

variable (P : ByzantineLower.Protocol n S M) (solves : ByzantineLower.Solves P f)
variable (budget : (stopped e.stop).length ≤ f)
include solves budget

example (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool) :
    event (adapter P) e t q = some b → b = a :=
  event_validity P solves e budget a unanimous q t b

example (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool) :
    (run (adapter P) e t q).seen = some b → b = a :=
  recorded_validity P solves e budget a unanimous q t b

example (q : Fin n) (hq : e.stop q = none) : ∃ t b, event (adapter P) e t q = some b :=
  (exercise_6_1 P solves).survivorTermination e budget q hq

example (p q : Fin n) (hp : e.stop p = none) (hq : e.stop q = none) (k l : Nat) (a b : Bool) :
    event (adapter P) e k p = some a → event (adapter P) e l q = some b → a = b :=
  (exercise_6_1 P solves).survivorAgreement e budget p q hp hq k l a b

example (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool) :
    event (adapter P) e t q = some b → b = a :=
  (exercise_6_1 P solves).unanimousValidity e budget a unanimous q t b

#print axioms extend_stop_some_iff
#print axioms extend_survivor_iff
#print axioms extend_fault_count_le
#print axioms live_extend
#print axioms run_extend
#print axioms event_extend
#print axioms arrival_extend
#print axioms event_validity
#print axioms recorded_validity
#print axioms Exercise61.survivorTermination
#print axioms Exercise61.survivorAgreement
#print axioms Exercise61.unanimousValidity
#print axioms exercise_6_1

end DistributedAlgorithms.StoppingPrefix.Checks
