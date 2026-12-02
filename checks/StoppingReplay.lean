import DistributedAlgorithms.StoppingReplay

namespace StoppingReplayChecks

open DistributedAlgorithms
open StoppingReplay
open StoppingRounds (Execution run event arrival stopped)
open ByzantineLower (Protocol faultCount state inbox observe)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v} (P : Protocol n S M) (e : Execution n)

-- Both method clocks and the original optional payloads survive the adapter.
example (p q : Fin n) (x : Bool) (t : Nat) (s : S) (wire : Fin n → Option M) :
    (adapter P).init q x = P.init q x ∧ (adapter P).send t p q s = P.send p q t s ∧
    (adapter P).next t q s wire = P.next q t s (fun i => if i = q then P.send q q t s else wire i) ∧
    (adapter P).decide t q s = P.decide q t s := ⟨rfl, rfl, rfl, rfl⟩

example (t : Nat) (p q : Fin n) :
    (replay P e).input p = e.input p ∧
    (replay P e).faultyWire t p q = arrival (adapter P) e t p q := ⟨rfl, rfl⟩

example (q : Fin n) : (replay P e).good q = true ↔ e.stop q = none :=
  replay_good_iff P e q

example : faultCount (replay P e) = (stopped e.stop).length := replay_faultCount P e

example (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    state P (replay P e) t q = (run (adapter P) e t q).state := replay_state P e t q hq

example (t : Nat) (q : Fin n) (hq : e.stop q = none) (p : Fin n) :
    inbox P (replay P e) t (state P (replay P e) t) q p =
      if p = q then P.send q q t (run (adapter P) e t q).state else arrival (adapter P) e t p q :=
  replay_inbox P e t q hq p

example (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    observe P (replay P e) t q = event (adapter P) e t q := replay_observe P e t q hq

example (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen =
      (List.range (t+1)).findSome? (fun k => observe P (replay P e) k q) :=
  replay_seen P e t q hq

example (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen = none ↔ ∀ k ≤ t, observe P (replay P e) k q = none :=
  replay_latch_none_iff P e t q hq

variable (solves : ByzantineLower.Solves P f)

example (budget : (stopped e.stop).length ≤ f) (q : Fin n) (hq : e.stop q = none) :
    ∃ t b, event (adapter P) e t q = some b := survivor_termination P solves e budget q hq

example (budget : (stopped e.stop).length ≤ f) (p q : Fin n)
    (hp : e.stop p = none) (hq : e.stop q = none) (k l : Nat) (a b : Bool) :
    event (adapter P) e k p = some a → event (adapter P) e l q = some b → a = b :=
  survivor_agreement P solves e budget p q hp hq k l a b

example (budget : (stopped e.stop).length ≤ f) (a : Bool)
    (unanimous : ∀ p, e.stop p = none → e.input p = a) (q : Fin n)
    (hq : e.stop q = none) (t : Nat) (b : Bool) : event (adapter P) e t q = some b → b = a :=
  survivor_validity P solves e budget a unanimous q hq t b

example : StoppingRounds.Solves (adapter P) f := stopping_solves P solves

example (hn : f+2 ≤ n) : ∃ (e : Execution n) (q : Fin n), faultCount (replay P e) ≤ f ∧
    (replay P e).good q = true ∧ ∀ k ≤ f, observe P (replay P e) k q = none :=
  byzantine_round_lower_bound P hn solves

-- The inclusive result also applies with no failures allowed and two processes.
example (P₂ : Protocol 2 S M) (h : ByzantineLower.Solves P₂ 0) :
    ∃ (e : Execution 2) (q : Fin 2), faultCount (replay P₂ e) = 0 ∧
      (replay P₂ e).good q = true ∧ observe P₂ (replay P₂ e) 0 q = none := by
  obtain ⟨e, q, budget, good, silent⟩ := byzantine_round_lower_bound P₂ (by decide) h
  exact ⟨e, q, Nat.le_zero.mp budget, good, silent 0 (by decide)⟩

#print axioms replay_good_iff
#print axioms replay_faultCount
#print axioms replay_state
#print axioms replay_inbox
#print axioms replay_observe
#print axioms replay_seen
#print axioms replay_latch_none_iff
#print axioms survivor_termination
#print axioms survivor_agreement
#print axioms survivor_validity
#print axioms stopping_solves
#print axioms byzantine_round_lower_bound

end StoppingReplayChecks
