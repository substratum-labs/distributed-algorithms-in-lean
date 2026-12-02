import DistributedAlgorithms.StoppingRounds

/-! # Two-phase commit under stopping failures

Nancy A. Lynch, *Distributed Algorithms* (1996), §§7.3.1–7.3.2, Theorem 7.21,
pp. 183–185. See also MIT 6.852J (2009), Class 6, pp. 39–44.

The coordinator is one of the voters. The first wire round has index zero.
A wire carries an unsigned bit on an identified port. False/true means no/yes
in the vote round and abort/commit in the notification round. Absence is a
separate value. A process that stops retains its entire last local state.
-/

namespace DistributedAlgorithms.TwoPhaseCommit

open StoppingConsensus (live emitted)
open StoppingRounds (Execution Program)

variable {n : Nat} (c : Fin n)

structure Local where
  vote : Bool
  decision : Option Bool
  deriving DecidableEq, Repr

/-- The coordinator fills its own position from local storage. Every remote
position must actually contain a yes for the tally to succeed. -/
def tally (own : Bool) (inbox : Fin n → Option Bool) : Bool :=
  decide (∀ p, (if p = c then some own else inbox p) = some true)

/-- The only two wire formats are distinguished by the synchronous round. -/
def offer (t : Nat) (u v : Fin n) (own : Local) : Option Bool :=
  match t with
  | 0 => if u ≠ c ∧ v = c then some own.vote else none
  | 1 => if u = c ∧ v ≠ c then own.decision else none
  | _ + 2 => none

/-- A negative voter can decide during its first update. In round two a peer
consults only the coordinator's port. The program latches the first decision. -/
def newDecision (t : Nat) (q : Fin n) (own : Local) (inbox : Fin n → Option Bool) : Option Bool :=
  match t with
  | 0 => if q = c then some (tally c own.vote inbox) else if own.vote then none else some false
  | 1 => if q = c then none else inbox c
  | _ + 2 => none

def program : Program n Local Bool where
  init _ vote := ⟨vote, none⟩
  send := offer c
  next t q own inbox := {own with decision := own.decision.or (newDecision c t q own inbox)}
  decide _ _ own := own.decision

variable (e : Execution n)

/-- Local state at a boundary, including at stopped processes. -/
def run (t : Nat) (q : Fin n) : Local := (StoppingRounds.run (program c) e t q).state

/-- Physical packet from boundary t, even if the receiver cannot update. -/
def packet : Nat → Fin n → Fin n → Option Bool := StoppingRounds.arrival (program c) e

theorem run_zero (q : Fin n) : run c e 0 q = ⟨e.input q, none⟩ := rfl

theorem frozen (t : Nat) (q : Fin n) (h : live e.stop (t+1) q = false) :
    run c e (t+1) q = run c e t q :=
  congrArg StoppingRounds.Local.state (StoppingRounds.frozen (program c) e t q h)

theorem run_succ (t : Nat) (q : Fin n) :
    run c e (t+1) q =
      let own := run c e t q
      if live e.stop (t+1) q then
        {own with decision := own.decision.or (newDecision c t q own (fun p => packet c e t p q))}
      else own := by
  cases h : live e.stop (t+1) q <;> simp [run, StoppingRounds.run, h] <;> rfl

theorem vote_immutable (t : Nat) (q : Fin n) : (run c e t q).vote = e.input q := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ]; split <;> exact ih

theorem decision_persistent {k l : Nat} (q : Fin n) {b : Bool}
    (h : (run c e k q).decision = some b) (le : k ≤ l) : (run c e l q).decision = some b := by
  induction le with
  | refl => exact h
  | step _ ih => rw [run_succ]; split <;> simp [ih]

theorem packet_zero (u v : Fin n) :
    packet c e 0 u v = (if emitted e.stop e.fragment 0 u v ∧ u ≠ c ∧ v = c
      then some (e.input u) else none) := by
  cases gate : emitted e.stop e.fragment 0 u v <;>
    simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, StoppingRounds.run, gate]

theorem packet_one (u v : Fin n) :
    packet c e 1 u v = (if emitted e.stop e.fragment 1 u v ∧ u = c ∧ v ≠ c
      then (run c e 1 c).decision else none) := by
  by_cases eq : u = c
  · subst u
    cases gate : emitted e.stop e.fragment 1 c v <;>
      simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, run, gate]
  · simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, eq]

theorem packet_silent {t : Nat} (ht : 2 ≤ t) (u v : Fin n) : packet c e t u v = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer]

/-- No local field changes after the second update, even when a later crash occurs. -/
theorem run_after_two (k : Nat) (q : Fin n) : run c e (k+2) q = run c e 2 q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, run_succ]
    split <;> simp [newDecision, ih]

/-- Value of the round-one tally on the actual incoming wires. It enters the
coordinator's record only if the coordinator takes that update. -/
def result := tally c (e.input c) (fun p => packet c e 0 p c)

theorem coordinator_one :
    (run c e 1 c).decision = (if live e.stop 1 c then some (result c e) else none) := by
  rw [run_succ]
  split <;> simp [run_zero, newDecision, result]

theorem peer_one (q : Fin n) (ne : q ≠ c) :
    (run c e 1 q).decision =
      (if live e.stop 1 q ∧ e.input q = false then some false else none) := by
  rw [run_succ]
  cases alive : live e.stop 1 q <;> cases vote : e.input q <;>
    simp [run_zero, newDecision, ne, vote]

theorem result_yes_iff : result c e = true ↔
    e.input c = true ∧ ∀ p, p ≠ c → packet c e 0 p c = some true := by
  simp only [result, tally, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨by simpa using h c, fun p ne => by simpa [ne] using h p⟩
  · rintro ⟨own, peers⟩ p
    by_cases eq : p = c
    · simp [eq, own]
    · simp [eq, peers p eq]

theorem abort_of_missing_vote (p : Fin n) (ne : p ≠ c) (missing : packet c e 0 p c = none)
    (alive : live e.stop 1 c = true) : (run c e 1 c).decision = some false := by
  simp only [coordinator_one, alive, ↓reduceIte]
  cases r : result c e with
  | false => rfl
  | true =>
    have yes := ((result_yes_iff c e).mp r).2 p ne
    simp [missing] at yes

theorem result_requires_yes (h : result c e = true) (p : Fin n) : e.input p = true := by
  obtain ⟨own, peers⟩ := (result_yes_iff c e).mp h
  by_cases eq : p = c
  · simpa [eq] using own
  · have wire := peers p eq
    rw [packet_zero] at wire
    split at wire <;> simp_all

theorem first_agrees (q : Fin n) {b : Bool} (h : (run c e 1 q).decision = some b) :
    b = result c e := by
  by_cases eq : q = c
  · subst q
    rw [coordinator_one] at h
    split at h <;> simp_all
  · rw [peer_one c e q eq] at h
    split at h
    · rename_i early
      cases r : result c e with
      | false => simpa using h.symm
      | true =>
        have yes := result_requires_yes c e r q
        simp [early.2] at yes
    · contradiction

theorem record_agrees (t : Nat) (q : Fin n) {b : Bool} (h : (run c e t q).decision = some b) :
    b = result c e := by
  match t with
  | 0 => simp [run_zero] at h
  | 1 => exact first_agrees c e q h
  | k+2 =>
    rw [run_after_two, run_succ] at h
    split at h
    · cases old : (run c e 1 q).decision with
      | some a =>
        have eq : a = b := by simpa [old] using h
        exact eq ▸ first_agrees c e q old
      | none =>
        simp only [old, Option.none_or, newDecision] at h
        split at h
        · contradiction
        · rw [packet_one] at h
          split at h
          · exact first_agrees c e c h
          · contradiction
    · exact first_agrees c e q h

/-- Uniform agreement compares records across arbitrary times, including frozen records. -/
theorem uniform_agreement {t s : Nat} {p q : Fin n} {a b : Bool}
    (hp : (run c e t p).decision = some a) (hq : (run c e s q).decision = some b) : a = b :=
  (record_agrees c e t p hp).trans (record_agrees c e s q hq).symm

theorem commit_only_if_unanimous {t : Nat} {q : Fin n} (h : (run c e t q).decision = some true) :
    ∀ p, e.input p = true := result_requires_yes c e (record_agrees c e t q h).symm

theorem result_of_delivery (delivered : ∀ p, p ≠ c → emitted e.stop e.fragment 0 p c = true) :
    result c e = decide (∀ p, e.input p = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [result_yes_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact result_requires_yes c e ((result_yes_iff c e).mpr h)
  · intro h
    exact ⟨h c, fun p ne => by simp [packet_zero, delivered p ne, ne, h p]⟩

/-- Every vote assignment yields a decision at every process by boundary two
when all processes survive. The recorded bit is the conjunction of the votes. -/
theorem failure_free_decision (clean : ∀ p, e.stop p = none) (q : Fin n) :
    (run c e 2 q).decision = some (decide (∀ p, e.input p = true)) := by
  have reliable (t : Nat) (p v : Fin n) (ne : p ≠ v) :=
    StoppingConsensus.never_crashing_sends e.stop e.fragment t p v (clean p) ne
  rw [← result_of_delivery c e (reliable 0 · c ·)]
  have coordinator : (run c e 1 c).decision = some (result c e) := by
    simp [coordinator_one, live, clean]
  by_cases eq : q = c
  · subst q
    exact decision_persistent c e c coordinator (by decide)
  · cases old : (run c e 1 q).decision with
    | some b =>
      rw [← first_agrees c e q old]
      exact decision_persistent c e q old (by decide)
    | none =>
      rw [run_succ]
      simp [live, clean, old, newDecision, eq, packet_one, reliable 1 c q (Ne.symm eq), coordinator]

/-- Theorem 7.21 combines uniform agreement, commit validity, and the exact
outcome in every failure-free execution of the stopping-round program. -/
theorem theorem_7_21 :
    (∀ t s p q a b, (run c e t p).decision = some a → (run c e s q).decision = some b → a = b) ∧
    (∀ t q, (run c e t q).decision = some true → ∀ p, e.input p = true) ∧
    ((∀ p, e.stop p = none) → ∀ q, (run c e 2 q).decision = some (decide (∀ p, e.input p = true))) :=
  ⟨fun _ _ _ _ _ _ => uniform_agreement c e, fun _ _ => commit_only_if_unanimous c e,
    failure_free_decision c e⟩

/-- Count all n-by-n directed slots, including sends to a stopped receiver.
An offered but suppressed packet contributes zero. -/
def roundMessages (t : Nat) : Nat :=
  ((List.finRange n).map fun u =>
    ((List.finRange n).map fun v => (packet c e t u v).isSome.toNat).sum).sum

/-- Boundary t has seen exactly the transitions with indices less than t. -/
def messages : Nat → Nat
  | 0 => 0
  | t+1 => messages t + roundMessages c e t

/-- A sum with one possible nonzero position reduces to that position. -/
theorem sum_single_port (f : Fin n → Nat) (silent : ∀ p, p ≠ c → f p = 0) :
    ((List.finRange n).map f).sum = f c := by
  have forList (xs : List (Fin n)) : (xs.map f).sum = xs.count c * f c := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      by_cases eq : p = c
      · simp [eq, ih, Nat.add_mul, Nat.add_comm]
      · simp [eq, ih, silent p eq]
  simpa [(List.nodup_finRange n).count_of_mem (List.mem_finRange c)] using forList (List.finRange n)

theorem sum_occupied (xs : List (Fin n)) (f : Fin n → Bool) :
    (xs.map fun p => (f p).toNat).sum = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases h : f p <;> simp [h, ih, Nat.add_comm]

theorem roundMessages_zero :
    roundMessages c e 0 = (List.finRange n).countP (fun p => (packet c e 0 p c).isSome) := by
  unfold roundMessages
  have row (p : Fin n) := sum_single_port c (fun q => (packet c e 0 p q).isSome.toNat)
    (fun q ne => by simp [packet_zero, ne])
  simp only [row]
  apply sum_occupied

theorem roundMessages_one :
    roundMessages c e 1 = (List.finRange n).countP (fun q => (packet c e 1 c q).isSome) := by
  unfold roundMessages
  rw [sum_single_port c]
  · apply sum_occupied
  · intro p ne
    simp [packet_one, ne, List.map_const', List.sum_replicate_nat]

theorem roundMessages_silent {t : Nat} (ht : 2 ≤ t) : roundMessages c e t = 0 := by
  simp [roundMessages, packet_silent c e ht, List.map_const', List.sum_replicate_nat]

theorem count_peers : (List.finRange n).countP (fun p => p != c) = n-1 := by
  rw [List.countP_eq_length_filter, ← (List.nodup_finRange n).erase_eq_filter,
    List.length_erase_of_mem (List.mem_finRange c), List.length_finRange]

theorem roundMessages_bound (t : Nat) : roundMessages c e t ≤ n-1 := by
  rw [← count_peers c]
  match t with
  | 0 =>
    rw [roundMessages_zero]
    apply List.countP_mono_left
    intro p _ h
    by_cases eq : p = c <;> simp_all [packet_zero]
  | 1 =>
    rw [roundMessages_one]
    apply List.countP_mono_left
    intro p _ h
    by_cases eq : p = c <;> simp_all [packet_one]
  | k+2 => simp [roundMessages_silent c e (show 2 ≤ k+2 by omega)]

theorem messages_after_two (k : Nat) : messages c e (k+2) = messages c e 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, messages, roundMessages_silent c e (by omega), Nat.add_zero, ih]

theorem messages_bound (t : Nat) : messages c e t ≤ 2*(n-1) := by
  have first := roundMessages_bound c e 0
  have second := roundMessages_bound c e 1
  match t with
  | 0 => simp [messages]
  | 1 => simp only [messages, Nat.zero_add]; omega
  | k+2 => rw [messages_after_two]; simp only [messages, Nat.zero_add]; omega

theorem failure_free_messages (clean : ∀ p, e.stop p = none) : messages c e 2 = 2*(n-1) := by
  have recorded : (run c e 1 c).decision = some (result c e) := by
    simp [coordinator_one, live, clean]
  have first (p : Fin n) : (packet c e 0 p c).isSome = (p != c) := by
    by_cases eq : p = c <;> simp [packet_zero, emitted, clean, eq]
  have second (p : Fin n) : (packet c e 1 c p).isSome = (p != c) := by
    by_cases eq : p = c <;> simp [packet_one, emitted, clean, eq, Ne.symm, recorded]
  simp only [messages, Nat.zero_add, roundMessages_zero, roundMessages_one, first, second, count_peers]
  omega

/-- Stopping at wire index zero prevents even the coordinator's first update. -/
theorem coordinator_crash_zero (stop : e.stop c = some 0) (t : Nat) :
    (run c e t c).decision = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [frozen c e t c (by simp [live, stop]), ih]

/-- All peers remain live and vote yes. The coordinator votes b, then stops on
the notification transition without releasing any fragment. -/
def hiddenVoteRun (b : Bool) : Execution n where
  input p := if p = c then b else true
  stop p := if p = c then some 1 else none
  fragment _ _ _ := false

theorem hidden_coordinator (b : Bool) (k : Nat) :
    (run c (hiddenVoteRun c b) (k+1) c).decision = some b := by
  apply decision_persistent c _ c (k := 1) _ (by omega)
  have delivery (p : Fin n) (ne : p ≠ c) :
      emitted (hiddenVoteRun c b).stop (hiddenVoteRun c b).fragment 0 p c = true := by
    simp [hiddenVoteRun, emitted, ne]
  rw [coordinator_one, result_of_delivery c _ delivery]
  cases b <;> simp [hiddenVoteRun, live]

theorem hidden_peer_packet (b : Bool) (q : Fin n) (ne : q ≠ c) (t : Nat) (p : Fin n) :
    packet c (hiddenVoteRun c b) t p q = none := by
  match t with
  | 0 => simp [packet_zero, ne]
  | 1 =>
    by_cases eq : p = c
    · subst p
      simp [packet_one, emitted, hiddenVoteRun]
    · simp [packet_one, eq]
  | k+2 => exact packet_silent c _ (by omega) p q

/-- An indefinitely live yes voter stays undecided at every boundary. -/
theorem blocking_peer (b : Bool) (q : Fin n) (ne : q ≠ c) (t : Nat) :
    (hiddenVoteRun c b).stop q = none ∧ (hiddenVoteRun c b).input q = true ∧
    (run c (hiddenVoteRun c b) t q).decision = none := by
  refine ⟨by simp [hiddenVoteRun, ne], by simp [hiddenVoteRun, ne], ?_⟩
  have first : (run c (hiddenVoteRun c b) 1 q).decision = none := by
    simp [peer_one c _ q ne, hiddenVoteRun, ne]
  match t with
  | 0 => rfl
  | 1 => exact first
  | k+2 =>
    rw [run_after_two, run_succ]
    split <;> simp [first, newDecision, ne, hidden_peer_packet c b q ne]

structure History (n : Nat) where
  input : Bool
  inboxes : List (Fin n → Option Bool)
  records : List (Option Bool)

/-- At boundary t there have been t receive steps and t+1 local records.
A frozen receiver takes no packets into its local history. -/
def history (t : Nat) (q : Fin n) : History n where
  input := e.input q
  inboxes := (List.range t).map fun k p =>
    if live e.stop (k+1) q then packet c e k p q else none
  records := (List.range (t+1)).map fun k => (run c e k q).decision

/-- Across the two choices of hidden vote, the peer's entire local history
agrees at every boundary. From boundary one the coordinator records opposite bits. -/
theorem paired_witness (q : Fin n) (ne : q ≠ c) (t : Nat) :
    history c (hiddenVoteRun c false) t q = history c (hiddenVoteRun c true) t q ∧
    (run c (hiddenVoteRun c false) (t+1) c).decision = some false ∧
    (run c (hiddenVoteRun c true) (t+1) c).decision = some true := by
  refine ⟨?_, hidden_coordinator c false t, hidden_coordinator c true t⟩
  have same (b : Bool) : history c (hiddenVoteRun c b) t q =
      ⟨true, (List.range t).map fun _ _ => none, (List.range (t+1)).map fun _ => none⟩ := by
    have peer := blocking_peer c b q ne
    simp [history, (peer 0).2.1, hidden_peer_packet c b q ne, fun k => (peer k).2.2]
  exact (same false).trans (same true).symm

end DistributedAlgorithms.TwoPhaseCommit
