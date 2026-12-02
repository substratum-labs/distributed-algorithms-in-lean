import DistributedAlgorithms.StoppingReplay

/-! # Stopping validity at the last live boundary

Lynch (1996), §6.1, pp. 101–102 and Exercise 6.1, p. 153. In the binary
complete-network instance, extending the schedule at an actual decision makes
its observer a permanent survivor and preserves that decision.

Exercise 6.1 uses “validity” for the change that restricts agreement to
nonfaulty processes. The three clauses below name survivor termination,
survivor agreement, and all-input validity separately. GraphStopping extends Exercise 6.1
to arbitrary value types on a fixed graph. Exercise 6.2 adds simultaneity
to obtain uniform stopping agreement.
-/

namespace DistributedAlgorithms.StoppingPrefix

open StoppingConsensus (live emitted)
open StoppingRounds (Execution Program run arrival event stopped)
open StoppingReplay (adapter)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Keep exactly the crashes on transitions before boundary `h`, with their
original partial sends. The input and fragment functions are copied verbatim. -/
def extend (e : Execution n) (h : Nat) : Execution n :=
  { e with stop := fun p => (e.stop p).filter (· < h) }

theorem extend_stop_some_iff (e : Execution n) (h : Nat) (p : Fin n) (k : Nat) :
    (extend e h).stop p = some k ↔ e.stop p = some k ∧ k < h := by
  simp [extend, Option.filter_eq_some_iff]

theorem extend_survivor_iff (e : Execution n) (h : Nat) (p : Fin n) :
    (extend e h).stop p = none ↔ live e.stop h p = true := by
  cases hs : e.stop p with
  | none => simp [extend, live, hs]
  | some k => simp [extend, live, hs]

theorem extend_fault_count_le (e : Execution n) (h : Nat) :
    (stopped (extend e h).stop).length ≤ (stopped e.stop).length := by
  simp only [stopped, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro p _ hp
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hp
  exact Option.isSome_iff_exists.mpr ⟨k, ((extend_stop_some_iff e h p k).mp hk).1⟩

theorem live_extend (e : Execution n) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    live (extend e h).stop j q = live e.stop j q := by
  cases hs : e.stop q with
  | none => simp [live, extend, hs]
  | some k =>
    by_cases past : k < h
    · simp [live, extend, hs, Option.filter_some, past]
    · have before : j ≤ k := Nat.le_trans hj (Nat.le_of_not_gt past)
      simp [live, extend, hs, Option.filter_some, past, before]

private theorem emitted_extend (e : Execution n) (h j : Nat) (hj : j < h) (p q : Fin n) :
    emitted (extend e h).stop (extend e h).fragment j p q = emitted e.stop e.fragment j p q := by
  cases hs : e.stop p with
  | none => simp [emitted, extend, hs]
  | some k =>
    by_cases past : k < h
    · simp [emitted, extend, hs, Option.filter_some, past]
    · have before : j < k := Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt past)
      simp [emitted, extend, hs, Option.filter_some, past, before]

variable (A : Program n S M)

/-- Equality of the entire local record compares both state and first-decision
latch at every identity, including a process already frozen before `j`. -/
theorem run_extend (e : Execution n) (h j : Nat) (hj : j ≤ h) :
    run A (extend e h) j = run A e j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have before : j < h := hj
    funext q
    simp only [run, ih (Nat.le_of_lt before), live_extend e h (j+1) hj,
      StoppingRounds.slot, emitted_extend e h j before]

theorem event_extend (e : Execution n) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event A (extend e h) j q = event A e j q := by
  simp only [event, live_extend e h j hj, run_extend A e h j hj]

theorem arrival_extend (e : Execution n) (h j : Nat) (hj : j < h) (p q : Fin n) :
    arrival A (extend e h) j p q = arrival A e j p q := by
  simp only [arrival, StoppingRounds.slot, emitted_extend e h j hj,
    run_extend A e h j (Nat.le_of_lt hj)]

variable (P : ByzantineLower.Protocol n S M)

/-- All inputs are unanimous. An actual event supplies liveness at exactly the
boundary where the schedule is extended. -/
theorem event_validity (solves : ByzantineLower.Solves P f)
    (e : Execution n) (budget : (stopped e.stop).length ≤ f)
    (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool)
    (hb : event (adapter P) e t q = some b) : b = a := by
  have alive : live e.stop t q = true := by
    cases hl : live e.stop t q with
    | false => simp [event, hl] at hb
    | true => rfl
  exact StoppingReplay.survivor_validity P solves (extend e t)
    (Nat.le_trans (extend_fault_count_le e t) budget) a (fun p _ => unanimous p) q
    ((extend_survivor_iff e t q).2 alive) t b
    ((event_extend (adapter P) e t t (Nat.le_refl t) q).trans hb)

/-- The first decision has the unanimous input value even if its observer has
since stopped or its decision function has since returned to silence. -/
theorem recorded_validity (solves : ByzantineLower.Solves P f)
    (e : Execution n) (budget : (stopped e.stop).length ≤ f)
    (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool)
    (hb : (run (adapter P) e t q).seen = some b) : b = a := by
  obtain ⟨k, _, hk⟩ := StoppingRounds.latch_witness (adapter P) e t q hb
  exact event_validity P solves e budget a unanimous q k b hk

/-- The three stopping requirements in the binary complete-network instance
of Exercise 6.1. Agreement compares events at independently chosen boundaries. -/
structure Exercise61 (A : Program n S M) (f : Nat) : Prop where
  survivorTermination : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ q, e.stop q = none → ∃ t b, event A e t q = some b
  survivorAgreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ p q, e.stop p = none → e.stop q = none → ∀ k l a b,
      event A e k p = some a → event A e l q = some b → a = b
  unanimousValidity : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ a, (∀ p, e.input p = a) → ∀ q t b, event A e t q = some b → b = a

theorem exercise_6_1 (solves : ByzantineLower.Solves P f) : Exercise61 (adapter P) f where
  survivorTermination := StoppingReplay.survivor_termination P solves
  survivorAgreement := StoppingReplay.survivor_agreement P solves
  unanimousValidity := event_validity P solves

end DistributedAlgorithms.StoppingPrefix
