import DistributedAlgorithms.ByzantineLower
import DistributedAlgorithms.StoppingRounds

/-! # Replaying stopping executions of binary Byzantine protocols

The static good identities are the permanent survivors. Exercise 6.1 calls
agreement among nonfaulty processes “validity”; below, `survivor_agreement`
compares decisions across time, and `survivor_validity` uses unanimous survivor
inputs. Both conclusions concern permanent survivors. StoppingPrefix extends
a live decider’s prefix to prove validity when all inputs agree. Exercise 6.2
introduces a further hypothesis about simultaneous first decisions.
-/

namespace DistributedAlgorithms.StoppingReplay

open ByzantineLower (Protocol)
open StoppingRounds (Program Execution run arrival event stopped)
open StoppingConsensus (live emitted)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v} (P : Protocol n S M)

/-- Fill the self slot from the receiver's old state. Every other slot is
exactly the optional arrival on its incoming wire. -/
def localInbox (t : Nat) (q : Fin n) (own : S) (wire : Fin n → Option M)
    (p : Fin n) : Option M :=
  if p = q then P.send q q t own else wire p

/-- Run the protocol on stopping links, with the original round and boundary clocks. -/
def adapter : Program n S M where
  init := P.init
  send t p q := P.send p q t
  next t q own wire := P.next q t own (localInbox P t q own wire)
  decide t q := P.decide q t

/-- Even before it stops, a statically bad sender replays the actual stopping
wire. On its crash transition this includes the fragment for each recipient. -/
def replay (e : Execution n) : ByzantineLower.Run n M where
  input := e.input
  good p := (e.stop p).isNone
  faultyWire t p q := arrival (adapter P) e t p q

@[simp] theorem replay_good_iff (e : Execution n) (q : Fin n) :
    (replay P e).good q = true ↔ e.stop q = none :=
  Option.isNone_iff_eq_none

@[simp] theorem replay_faultCount (e : Execution n) :
    ByzantineLower.faultCount (replay P e) = (stopped e.stop).length := by
  simp only [ByzantineLower.faultCount, replay, Option.not_isNone, List.countP_eq_length_filter,
    stopped]

private theorem inbox_of_state (e : Execution n) (t : Nat) (s : Fin n → S)
    (same : ∀ p, e.stop p = none → s p = (run (adapter P) e t p).state)
    (q : Fin n) (hq : e.stop q = none) (p : Fin n) :
    ByzantineLower.inbox P (replay P e) t s q p =
      localInbox P t q (run (adapter P) e t q).state (fun i => arrival (adapter P) e t i q) p := by
  by_cases self : p = q
  · subst p
    simp [localInbox, same q hq]
  · cases hp : e.stop p with
    | none =>
        simp [ByzantineLower.inbox, replay, localInbox, self, hp, arrival, StoppingRounds.slot,
          emitted, same p hp, adapter]
    | some k =>
        simp [ByzantineLower.inbox, replay, localInbox, self, hp]

/-- At each boundary the induction compares states only at permanent survivors. -/
theorem replay_state (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    ByzantineLower.state P (replay P e) t q = (run (adapter P) e t q).state := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
      have alive : live e.stop (t+1) q = true := by simp [live, hq]
      calc
        _ = P.next q t (run (adapter P) e t q).state
            (localInbox P t q (run (adapter P) e t q).state (fun p => arrival (adapter P) e t p q)) := by
          rw [ByzantineLower.state_succ, funext (inbox_of_state P e t _ ih q hq), ih q hq]
        _ = _ := by simp [run, alive, StoppingRounds.advance, adapter, arrival]

/-- Slotwise equality includes the synthesized self message and all remote omissions. -/
theorem replay_inbox (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none)
    (p : Fin n) :
    ByzantineLower.inbox P (replay P e) t (ByzantineLower.state P (replay P e) t) q p =
      localInbox P t q (run (adapter P) e t q).state (fun i => arrival (adapter P) e t i q) p :=
  inbox_of_state P e t _ (replay_state P e t) q hq p

theorem replay_observe (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    ByzantineLower.observe P (replay P e) t q = event (adapter P) e t q := by
  simp [ByzantineLower.observe, replay_state P e t q hq, event, live, hq, adapter]

/-- The latch records the first present observation in the inclusive prefix, even
when the observer subsequently returns to silence or reports a different value. -/
theorem replay_seen (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen =
      (List.range (t+1)).findSome? (fun k => ByzantineLower.observe P (replay P e) k q) := by
  induction t with
  | zero =>
      rw [StoppingRounds.seen_zero, ← replay_observe P e 0 q hq, List.range_succ]
      simp
  | succ t ih =>
      rw [StoppingRounds.seen_succ, ih, ← replay_observe P e (t+1) q hq,
        List.range_succ (n := t+1), List.findSome?_append, List.findSome?_singleton]

theorem replay_latch_none_iff (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen = none ↔
      ∀ k ≤ t, ByzantineLower.observe P (replay P e) k q = none := by
  simpa only [replay_observe P e _ q hq] using StoppingRounds.latch_none_iff (adapter P) e t q

private theorem correct_replay (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) : ByzantineLower.Correct P (replay P e) :=
  solves (replay P e) (by simpa only [replay_faultCount] using budget)

theorem survivor_termination (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (q : Fin n) (hq : e.stop q = none) :
    ∃ t b, event (adapter P) e t q = some b := by
  obtain ⟨t, b, obs⟩ := (correct_replay P solves e budget).termination q ((replay_good_iff P e q).2 hq)
  exact ⟨t, b, (replay_observe P e t q hq).symm.trans obs⟩

theorem survivor_agreement (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (p q : Fin n) (hp : e.stop p = none)
    (hq : e.stop q = none) (k l : Nat) (a b : Bool)
    (ha : event (adapter P) e k p = some a) (hb : event (adapter P) e l q = some b) :
    a = b :=
  (correct_replay P solves e budget).agreement p q ((replay_good_iff P e p).2 hp)
    ((replay_good_iff P e q).2 hq) k l a b ((replay_observe P e k p hp).trans ha)
    ((replay_observe P e l q hq).trans hb)

theorem survivor_validity (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (a : Bool)
    (unanimous : ∀ p, e.stop p = none → e.input p = a)
    (q : Fin n) (hq : e.stop q = none) (t : Nat) (b : Bool)
    (hb : event (adapter P) e t q = some b) : b = a :=
  (correct_replay P solves e budget).validity a
    (fun p good => unanimous p ((replay_good_iff P e p).1 good)) q
    ((replay_good_iff P e q).2 hq) t b ((replay_observe P e t q hq).trans hb)

/-- The §6.7 validity premise specializes survivor validity to the two fault-free
constant inputs. Its termination and agreement fields still quantify over stops. -/
theorem stopping_solves (solves : ByzantineLower.Solves P f) : StoppingRounds.Solves (adapter P) f where
  termination := survivor_termination P solves
  agreement := survivor_agreement P solves
  validity e a unanimous clean q t b hb := by
    have empty : stopped e.stop = [] := by simp [stopped, List.filter_eq_nil_iff, clean]
    have budget : (stopped e.stop).length ≤ f := by simp [empty]
    exact survivor_validity P solves e budget a (fun p _ => unanimous p) q (clean q) t b hb

/-- One stopping-shaped Byzantine run has a good observer silent at every
boundary from initialization through `f`, inclusive. -/
theorem byzantine_round_lower_bound (hn : f+2 ≤ n) (solves : ByzantineLower.Solves P f) :
    ∃ (e : Execution n) (q : Fin n), ByzantineLower.faultCount (replay P e) ≤ f ∧
      (replay P e).good q = true ∧ ∀ k ≤ f, ByzantineLower.observe P (replay P e) k q = none := by
  obtain ⟨e, q, budget, hq, empty⟩ :=
    StoppingRounds.stopping_round_lower_bound (adapter P) hn (stopping_solves P solves)
  exact ⟨e, q, (replay_faultCount P e) ▸ budget, (replay_good_iff P e q).2 hq,
    (replay_latch_none_iff P e f q hq).1 empty⟩

end DistributedAlgorithms.StoppingReplay
