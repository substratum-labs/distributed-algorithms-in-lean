import DistributedAlgorithms.ByzantineConnectivity
import DistributedAlgorithms.StoppingPrefix

/-! # Exercise 6.1 on a fixed graph, for arbitrary decision values

Lynch (1996), §6.1, pp. 101–102 and Exercise 6.1, p. 153. Replay uses the
same adjacency in both failure models, so the transfer applies in particular
to every finite connected undirected graph without using either graph hypothesis.

The exercise calls the restriction of agreement to nonfaulty processes
“validity”. `Exercise61` distinguishes survivor termination, agreement of
survivors across times, and validity of every event on all-input unanimity.
The last clause uses a different replay for each decision boundary.
SimultaneousStopping uses this transfer to prove Exercise 6.2.
-/

namespace DistributedAlgorithms.GraphStopping

open ByzantineConnectivity (Adjacency masked maskInbox)
open StoppingConsensus (Schedule PartialSends live emitted)
open StoppingRounds (stopped)

universe w u v

structure Protocol (n : Nat) (V : Type w) (S : Type u) (M : Type v) where
  init : Fin n → V → S
  send : Fin n → Fin n → Nat → S → Option M
  next : Fin n → Nat → S → (Fin n → Option M) → S
  decide : Fin n → Nat → S → Option V

structure Run (n : Nat) (V : Type w) (M : Type v) where
  input : Fin n → V
  good : Fin n → Bool
  faultyWire : ByzantineLower.Transcript n M

structure Execution (n : Nat) (V : Type w) where
  input : Fin n → V
  stop : Schedule n
  fragment : PartialSends n

variable {n f : Nat} {V : Type w} {S : Type u} {M : Type v}
variable (E : Adjacency n) (P : Protocol n V S M)

/-- Specialize only the local initializer at the chosen input assignment.
The round engine carries states and messages. Its Boolean observation is unused. -/
private def driver (x : Fin n → V) : ByzantineLower.Protocol n S M where
  init p _ := P.init p (x p)
  send := P.send
  next := P.next
  decide _ _ _ := none

private def Run.engineRun (r : Run n V M) : ByzantineLower.Run n M :=
  ⟨fun _ => false, r.good, r.faultyWire⟩

private def Execution.rounds (e : Execution n V) : StoppingRounds.Execution n :=
  ⟨fun _ => false, e.stop, e.fragment⟩

def faultCount (r : Run n V M) : Nat := ByzantineLower.faultCount r.engineRun

/-- Sender slot `p` in the original update at receiver `q`. The local port
uses the receiver's own state even on a loopless graph. -/
def inbox (r : Run n V M) (t : Nat) (s : Fin n → S) (q p : Fin n) : Option M :=
  if p = q then P.send q q t (s q)
  else if E p q then
    if r.good p then P.send p q t (s p) else r.faultyWire t p q
  else none

def state (r : Run n V M) : Nat → Fin n → S :=
  ByzantineLower.state (masked E (driver P r.input)) r.engineRun

theorem state_zero (r : Run n V M) (p : Fin n) : state E P r 0 p = P.init p (r.input p) := rfl

/-- The two-sided mask of the engine implements exactly the typed graph step,
including when a faulty transcript supplies a message on a missing edge. -/
theorem state_succ (r : Run n V M) (t : Nat) (q : Fin n) :
    state E P r (t+1) q = P.next q t (state E P r t q) (inbox E P r t (state E P r t) q) :=
  ByzantineConnectivity.masked_state_succ E (driver P r.input) r.engineRun t q

def observe (r : Run n V M) (t : Nat) (q : Fin n) : Option V :=
  P.decide q t (state E P r t q)

structure Correct (r : Run n V M) : Prop where
  termination : ∀ q, r.good q = true → ∃ t b, observe E P r t q = some b
  agreement : ∀ p q, r.good p = true → r.good q = true → ∀ k l a b,
    observe E P r k p = some a → observe E P r l q = some b → a = b
  validity : ∀ a, (∀ p, r.good p = true → r.input p = a) → ∀ q, r.good q = true →
    ∀ t b, observe E P r t q = some b → b = a

/-- Every value assignment, static good mask within budget, and per-recipient
faulty transcript is an instance of this quantifier. -/
def Solves (f : Nat) : Prop := ∀ r : Run n V M, faultCount r ≤ f → Correct E P r

private def adapter (x : Fin n → V) : StoppingRounds.Program n S M :=
  StoppingReplay.adapter (masked E (driver P x))

def stoppingState (e : Execution n V) (t : Nat) (q : Fin n) : S :=
  (StoppingRounds.run (adapter E P e.input) e.rounds t q).state

/-- Physical arrival on transition `t`, even if its recipient has already stopped. -/
def arrival (e : Execution n V) : Nat → Fin n → Fin n → Option M :=
  StoppingRounds.arrival (adapter E P e.input) e.rounds

theorem arrival_eq (e : Execution n V) (t : Nat) (p q : Fin n) :
    arrival E P e t p q =
      (if emitted e.stop e.fragment t p q then
        if p = q ∨ E p q = true then P.send p q t (stoppingState E P e t p) else none
      else none) := rfl

/-- Synthesize the local port before passing the incoming wires through the
same receive mask as the Byzantine execution. -/
def stoppingInbox (e : Execution n V) (t : Nat) (q : Fin n) : Fin n → Option M :=
  maskInbox E q (StoppingReplay.localInbox (masked E (driver P e.input)) t q
    (stoppingState E P e t q) (fun p => arrival E P e t p q))

theorem stoppingInbox_eq (e : Execution n V) (t : Nat) (q p : Fin n) :
    stoppingInbox E P e t q p =
      (if p = q then P.send q q t (stoppingState E P e t q)
       else if E p q then arrival E P e t p q else none) := by
  by_cases self : p = q
  · subst p
    simp [stoppingInbox, maskInbox, StoppingReplay.localInbox, masked, driver]
  · simp [stoppingInbox, maskInbox, StoppingReplay.localInbox, self]

theorem stoppingState_zero (e : Execution n V) (q : Fin n) :
    stoppingState E P e 0 q = P.init q (e.input q) := rfl

theorem stoppingState_succ (e : Execution n V) (t : Nat) (q : Fin n) :
    stoppingState E P e (t+1) q =
      (if live e.stop (t+1) q then
        P.next q t (stoppingState E P e t q) (stoppingInbox E P e t q)
       else stoppingState E P e t q) := by
  cases alive : live e.stop (t+1) q <;>
    simp [stoppingState, StoppingRounds.run, Execution.rounds, alive] <;> rfl

def event (e : Execution n V) (t : Nat) (q : Fin n) : Option V :=
  if live e.stop t q then P.decide q t (stoppingState E P e t q) else none

/-- The earliest actual event in the inclusive prefix, including at an
observer that has since stopped or changed its local decision output. -/
def seen (e : Execution n V) (t : Nat) (q : Fin n) : Option V :=
  (List.range (t+1)).findSome? (fun k => event E P e k q)

theorem seen_witness (e : Execution n V) (t : Nat) (q : Fin n) {b : V}
    (hb : seen E P e t q = some b) : ∃ k ≤ t, event E P e k q = some b := by
  obtain ⟨k, mem, obs⟩ := List.exists_of_findSome?_eq_some hb
  exact ⟨k, Nat.le_of_lt_succ (List.mem_range.mp mem), obs⟩

/-- A statically faulty sender supplies its actual stopping arrivals, including
the recipient-specific fragment on its crash transition. -/
def replay (e : Execution n V) : Run n V M where
  input := e.input
  good p := (e.stop p).isNone
  faultyWire := arrival E P e

theorem replay_good_iff (e : Execution n V) (q : Fin n) :
    (replay E P e).good q = true ↔ e.stop q = none :=
  StoppingReplay.replay_good_iff (masked E (driver P e.input)) e.rounds q

theorem replay_faultCount (e : Execution n V) :
    faultCount (replay E P e) = (stopped e.stop).length :=
  StoppingReplay.replay_faultCount (masked E (driver P e.input)) e.rounds

theorem replay_state (e : Execution n V) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    state E P (replay E P e) t q = stoppingState E P e t q :=
  StoppingReplay.replay_state (masked E (driver P e.input)) e.rounds t q hq

theorem replay_inbox (e : Execution n V) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    inbox E P (replay E P e) t (state E P (replay E P e) t) q = stoppingInbox E P e t q := by
  let D := masked E (driver P e.input)
  change ByzantineConnectivity.networkInbox E (driver P e.input) (StoppingReplay.replay D e.rounds)
    t (ByzantineLower.state D (StoppingReplay.replay D e.rounds) t) q = _
  rw [← ByzantineConnectivity.masked_inbox]
  exact congrArg (maskInbox E q) (funext (StoppingReplay.replay_inbox D e.rounds t q hq))

theorem replay_observe (e : Execution n V) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    observe E P (replay E P e) t q = event E P e t q := by
  simp [observe, event, live, hq, replay_state E P e t q hq]

theorem replay_seen (e : Execution n V) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (List.range (t+1)).findSome? (fun k => observe E P (replay E P e) k q) = seen E P e t q := by
  simp only [replay_observe E P e _ q hq, seen]

/-- Retain precisely the stops on transitions strictly before boundary `h`,
along with their original fragments and every process's original input. -/
def extend (e : Execution n V) (h : Nat) : Execution n V :=
  {e with stop := (StoppingPrefix.extend e.rounds h).stop}

theorem stoppingState_extend (e : Execution n V) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    stoppingState E P (extend e h) j q = stoppingState E P e j q :=
  congrArg (fun states => (states q).state)
    (StoppingPrefix.run_extend (adapter E P e.input) e.rounds h j hj)

theorem arrival_extend (e : Execution n V) (h j : Nat) (hj : j < h) (p q : Fin n) :
    arrival E P (extend e h) j p q = arrival E P e j p q :=
  StoppingPrefix.arrival_extend (adapter E P e.input) e.rounds h j hj p q

theorem event_extend (e : Execution n V) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event E P (extend e h) j q = event E P e j q := by
  have alive := StoppingPrefix.live_extend e.rounds h j hj q
  change live (extend e h).stop j q = live e.stop j q at alive
  simp only [event, alive, stoppingState_extend E P e h j hj]

theorem seen_extend (e : Execution n V) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    seen E P (extend e h) j q = seen E P e j q := by
  have same := List.map_congr_left (l := List.range (j+1)) fun k mem =>
    event_extend E P e h k (Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp mem)) hj) q
  simpa only [List.findSome?_map, Function.id_comp, seen] using congrArg (List.findSome? id) same

private theorem correct_replay (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) : Correct E P (replay E P e) :=
  solves _ ((replay_faultCount E P e).symm ▸ budget)

theorem survivor_termination (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (q : Fin n) (hq : e.stop q = none) :
    ∃ t b, event E P e t q = some b := by
  obtain ⟨t, b, obs⟩ :=
    (correct_replay E P solves e budget).termination q ((replay_good_iff E P e q).2 hq)
  exact ⟨t, b, (replay_observe E P e t q hq).symm.trans obs⟩

theorem survivor_agreement (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (p q : Fin n) (hp : e.stop p = none)
    (hq : e.stop q = none) (k l : Nat) (a b : V)
    (ha : event E P e k p = some a) (hb : event E P e l q = some b) : a = b :=
  (correct_replay E P solves e budget).agreement p q
    ((replay_good_iff E P e p).2 hp) ((replay_good_iff E P e q).2 hq) k l a b
    ((replay_observe E P e k p hp).trans ha) ((replay_observe E P e l q hq).trans hb)

/-- In this replay, good-input unanimity requires only permanent survivors. -/
theorem survivor_validity (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (a : V)
    (unanimous : ∀ p, e.stop p = none → e.input p = a)
    (q : Fin n) (hq : e.stop q = none) (t : Nat) (b : V)
    (hb : event E P e t q = some b) : b = a :=
  (correct_replay E P solves e budget).validity a
    (fun p good => unanimous p ((replay_good_iff E P e p).1 good)) q
    ((replay_good_iff E P e q).2 hq) t b ((replay_observe E P e t q hq).trans hb)

/-- All-input unanimity also covers newly good processes when the cutoff
cancels crashes. A stop on transition `t` still permits a decision at `t`. -/
theorem event_validity (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (a : V) (unanimous : ∀ p, e.input p = a)
    (q : Fin n) (t : Nat) (b : V) (hb : event E P e t q = some b) : b = a := by
  have alive : live e.stop t q = true := by
    cases hl : live e.stop t q with
    | true => rfl
    | false => simp [event, hl] at hb
  exact survivor_validity E P solves (extend e t)
    (Nat.le_trans (StoppingPrefix.extend_fault_count_le e.rounds t) budget)
    a (fun p _ => unanimous p) q ((StoppingPrefix.extend_survivor_iff e.rounds t q).2 alive) t b
    ((event_extend E P e t t (Nat.le_refl t) q).trans hb)

theorem recorded_validity (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (a : V) (unanimous : ∀ p, e.input p = a)
    (q : Fin n) (t : Nat) (b : V) (hb : seen E P e t q = some b) : b = a := by
  obtain ⟨k, _, obs⟩ := seen_witness E P e t q hb
  exact event_validity E P solves e budget a unanimous q k b obs

structure Exercise61 (f : Nat) : Prop where
  survivorTermination : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ q, e.stop q = none → ∃ t b, event E P e t q = some b
  survivorAgreement : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ p q, e.stop p = none → e.stop q = none → ∀ k l a b,
      event E P e k p = some a → event E P e l q = some b → a = b
  unanimousValidity : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ a, (∀ p, e.input p = a) → ∀ q t b, event E P e t q = some b → b = a

theorem exercise_6_1 (solves : Solves E P f) : Exercise61 E P f where
  survivorTermination := survivor_termination E P solves
  survivorAgreement := survivor_agreement E P solves
  unanimousValidity := event_validity E P solves

section Binary

/-- The existing binary client's methods, with their original Boolean decisions. -/
def Protocol.ofBinary (B : ByzantineLower.Protocol n S M) : Protocol n Bool S M :=
  ⟨B.init, B.send, B.next, B.decide⟩

def Run.toBinary (r : Run n Bool M) : ByzantineLower.Run n M :=
  ⟨r.input, r.good, r.faultyWire⟩

variable (B : ByzantineLower.Protocol n S M)

theorem state_ofBinary (r : Run n Bool M) (t : Nat) :
    state E (.ofBinary B) r t = ByzantineLower.state (masked E B) r.toBinary t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext q
    rw [state_succ, ByzantineConnectivity.masked_state_succ, ih]
    rfl

theorem observe_ofBinary (r : Run n Bool M) (t : Nat) (q : Fin n) :
    observe E (.ofBinary B) r t q = ByzantineLower.observe (masked E B) r.toBinary t q :=
  congrArg (B.decide q t) (congrFun (state_ofBinary E B r t) q)

/-- A binary client can use its original correctness proof on its real inputs. -/
theorem solves_ofBinary (h : ByzantineConnectivity.SolvesOn E B f) :
    Solves E (.ofBinary B) f := by
  intro r budget
  have correct := h r.toBinary budget
  constructor
  · simpa only [observe_ofBinary, Run.toBinary] using correct.termination
  · simpa only [observe_ofBinary, Run.toBinary] using correct.agreement
  · simpa only [observe_ofBinary, Run.toBinary] using correct.validity

end Binary

end DistributedAlgorithms.GraphStopping
