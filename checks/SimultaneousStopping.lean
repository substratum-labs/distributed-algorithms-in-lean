import DistributedAlgorithms.SimultaneousStopping

namespace DistributedAlgorithms.SimultaneousStopping.Checks

open ByzantineConnectivity (Adjacency)
open GraphStopping
open StoppingRounds (stopped)

universe w u v
variable {n f : Nat} {V : Type w} {S : Type u} {M : Type v}
variable (E : Adjacency n) (P : Protocol n V S M)

-- The input assignment, static good mask and faulty transcript vary independently.
-- The boundary depends on the run, and each good process supplies its own value.
example : HonestSimultaneous E P f ↔
    ∀ (x : Fin n → V) (good : Fin n → Bool) (wire : Nat → Fin n → Fin n → Option M),
      (List.finRange n).countP (fun p => !(good p)) ≤ f →
      ∃ t, ∀ q, good q = true → ∃ b,
        observe E P ⟨x, good, wire⟩ t q = some b ∧
        ∀ j < t, observe E P ⟨x, good, wire⟩ j q = none := by
  constructor
  · intro timing x good wire budget
    exact timing ⟨x, good, wire⟩ budget
  · intro timing r budget
    exact timing r.input r.good r.faultyWire budget

example (r : Run n V M) (empty : ∀ q, r.good q = false) (t : Nat) :
    ∀ q, r.good q = true → ∃ b, FirstObserve E P r q t b := by
  intro q good
  simp [empty q] at good

variable (e : Execution n V) (budget : (stopped e.stop).length ≤ f)

example (timing : HonestSimultaneous E P f) :
    ∃ t, ∀ q, e.stop q = none → ∃ b,
      event E P e t q = some b ∧ ∀ j < t, event E P e j q = none :=
  survivorSimultaneous_of_honest E P timing e budget

example (h t : Nat) (ht : t ≤ h) (q : Fin n) (b : V) :
    firstEvent? E P (extend e h) t q = some b ↔ firstEvent? E P e t q = some b := by
  rw [firstEvent?_eq_some_iff, firstEvent?_eq_some_iff, firstEvent_extend_iff E P e h t ht]

example (q : Fin n) (m : Nat) (b : V) :
    seen E P e m q = some b ↔ ∃ k ≤ m, firstEvent? E P e k q = some b := by
  simp only [firstEvent?_eq_some_iff, seen_eq_some_iff]

variable (solves : Solves E P f) (timing : HonestSimultaneous E P f)

example (q : Fin n) (hq : e.stop q = none) : ∃ t b, event E P e t q = some b :=
  (exercise_6_2 E P solves timing).survivorTermination e budget q hq

example (a : V) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : V) :
    event E P e t q = some b → b = a :=
  (exercise_6_2 E P solves timing).unanimousValidity e budget a unanimous q t b

example (p q : Fin n) (k l : Nat) (a b : V) :
    event E P e k p = some a → event E P e l q = some b → a = b :=
  (exercise_6_2 E P solves timing).agreement e budget p q k l a b

example (p q : Fin n) (k l : Nat) (a b : V) :
    seen E P e k p = some a → seen E P e l q = some b → a = b :=
  recorded_agreement E P (exercise_6_2 E P solves timing) e budget

example : ∃ t, ∀ q m b, event E P e m q = some b →
    event E P e t q = some b ∧ ∀ j < t, event E P e j q = none :=
  all_deciders_simultaneous E P (exercise_6_1 E P solves) (survivorSimultaneous_of_honest E P timing)
    e budget

#print axioms firstEvent?_eq_some_iff
#print axioms seen_eq_none_iff
#print axioms seen_eq_some_iff
#print axioms exists_firstEvent_le
#print axioms firstEvent_unique
#print axioms firstObserve_replay_iff
#print axioms survivorSimultaneous_of_honest
#print axioms firstEvent_extend_iff
#print axioms firstEvent_agreement_of_le
#print axioms firstEvent_agreement
#print axioms firstEvent_same_value
#print axioms all_event_agreement
#print axioms all_deciders_simultaneous
#print axioms Exercise62.survivorTermination
#print axioms Exercise62.unanimousValidity
#print axioms Exercise62.agreement
#print axioms recorded_agreement
#print axioms exercise_6_2_of_stopping
#print axioms exercise_6_2

end DistributedAlgorithms.SimultaneousStopping.Checks
