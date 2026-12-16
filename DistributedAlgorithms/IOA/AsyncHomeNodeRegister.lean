import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chapter 17 — §17.1.2 Simulating an Atomic Register in a Reliable Network (Home-Node Protocol)

Formalizes the **Shared Memory → Reliable Network** simulation of Lynch Chapter 17 (§17.1.2):
a complete asynchronous point-to-point FIFO network (`PointToPoint.network`) on `Fin n` with a
designated coordinator `home : Fin n` implements a Multi-Writer Multi-Reader (MWMR) **atomic
read/write register** (`RegisterPrecedence.registerStep`) with initial value `v0 : Val`:

1. **Executable `PointToPoint.network` IOA (`HomeNode.network v0 home`)**:
   - Client `i : Fin n` invokes `.read` or `.write v`, sends `.req seq inp` on directed edge
     `(i, home)`, waits for `.resp seq out` on `(home, i)`, and outputs `.respond i out`.
   - `home` receives `.req seq inp` from `(i, home)`, atomically applies
     `RegisterPrecedence.transition regVal inp = (out, nextVal)`, updates `regVal := nextVal`,
     and enqueues `(seq, out)` to `outbox i`.
2. **Per-Client Single-In-Flight Invariant (`homeNode_pipeline_invariant`)**:
   At every reachable configuration, every client `i` has at most one operation in flight across
   `(sending, wire (i, home), home.outbox i, wire (home, i), ready)`, so every channel has queue
   length `≤ 1` and every `outbox i` has length `≤ 1`.
3. **Unconditional Atomicity / Linearizability (`homeNode_linearizable`)**:
   For every finite prefix `N` of every well-formed execution (without fairness or `NoStops`),
   placing each home-processed operation at `cut = (prefixHistory r k_srv).length` yields an
   `AtomicHistory.IntervalWitness`, hence an `AtomicHistory.Linearization registerStep v0` via
   `AtomicHistory.interval_sound`.
4. **Exact Message Complexity (`homeNode_sends_le_two_mul_invokes`)**:
   Total network sends in any prefix `N` are at most `2 * invokeCount r N` (`1` request + `1` reply per op).
5. **Wait-Free Liveness (`homeNode_eventually_responds`)**:
   Under weak fairness and `NoStops`, every invoked operation at any client `i` eventually responds.
6. **Round-Trip Parallel Time Bound (`homeNode_round_trip_time`)**:
   Under local task deadline `≤ ell` and FIFO channel delivery cap `≤ d_wire`, every invoked
   operation responds within `time k0 + 3 * ell + 2 * d_wire`.
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.HomeNode

open NNReal
open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

abbrev RegInput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Input Val
abbrev RegOutput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Output Val

/-- Complete directed topology on `Fin n` (including self-edge `(home, home)` for uniformity). -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source e := e.1
  target e := e.2

/-- Messages exchanged between clients and the home node. -/
inductive HomeMsg (Val : Type) where
  | req (seq : Nat) (inp : RegInput Val)
  | resp (seq : Nat) (out : RegOutput Val)

instance {Val : Type} : Nonempty (HomeMsg Val) := ⟨.req 0 .read⟩

/-- Client-side state machine for a single pending register operation. -/
inductive ClientPhase (Val : Type) where
  | idle
  | sending (inp : RegInput Val)
  | waiting
  | ready (out : RegOutput Val)

/-- Local state of node `i : Fin n` (every node has a client slot; `home` also maintains
`regVal` and per-client reply queues `outbox`). -/
structure NodeState (n : Nat) (Val : Type) where
  phase : ClientPhase Val
  opSeq : Nat
  stopped : Bool
  regVal : Val
  outbox : Fin n → List (Nat × RegOutput Val)

abbrev HomeAct (n : Nat) (Val : Type) :=
  Action (Fin n) (Fin n × Fin n) (HomeMsg Val) (RegInput Val) (RegOutput Val) Empty

abbrev HomeConfig (n : Nat) (Val : Type) :=
  (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ : Fin n => NodeState n Val) (HomeMsg Val) c

def node {n : Nat} {Val : Type} (cfg : HomeConfig n Val) (i : Fin n) : NodeState n Val :=
  cfg (.inl i)

def wire {n : Nat} {Val : Type} (cfg : HomeConfig n Val) (e : Fin n × Fin n) : List (HomeMsg Val) :=
  cfg (.inr e)

/-- Initial state of node `i` with register initial value `v0`. -/
def initState {n : Nat} (v0 : Val) : NodeState n Val where
  phase := .idle
  opSeq := 0
  stopped := false
  regVal := v0
  outbox := fun _ => []

/-- Endpoint automaton for node `i : Fin n` in the Home-Node atomic register protocol. -/
def nodeAutomaton {n : Nat} (v0 : Val) (home i : Fin n) :
    Automaton (NodeState n Val) (HomeAct n Val) where
  role a := PointToPoint.role (completeTopo n) (.inl i) a
  initial s := s = initState v0
  initialized := ⟨initState v0, rfl⟩
  step s a s' :=
    match a with
    | .invoke j inp =>
      j = i ∧
      match s.stopped, s.phase with
      | false, .idle => s' = { s with phase := .sending inp }
      | _, _ => s' = s
    | .respond j out =>
      j = i ∧ s.stopped = false ∧ s.phase = .ready out ∧
      s' = { s with phase := .idle, opSeq := s.opSeq + 1 }
    | .stop j =>
      j = i ∧ s' = { s with stopped := true }
    | .internal _ e => Empty.elim e
    | .send e m =>
      e.1 = i ∧ s.stopped = false ∧
      match m with
      | .req seq inp =>
        e.2 = home ∧ s.phase = .sending inp ∧ seq = s.opSeq ∧
        s' = { s with phase := .waiting }
      | .resp seq out =>
        i = home ∧
        ∃ rest, s.outbox e.2 = (seq, out) :: rest ∧
        s' = { s with outbox := Function.update s.outbox e.2 rest }
    | .receive e m =>
      e.2 = i ∧
      if s.stopped = true then
        s' = s
      else
        match m with
        | .req seq inp =>
          if i = home then
            let (out, nextVal) := transition s.regVal inp
            s' = { s with
              regVal := nextVal
              outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [(seq, out)]) }
          else
            s' = s
        | .resp seq out =>
          match s.phase with
          | .waiting =>
            if e.1 = home ∧ seq = s.opSeq then
              s' = { s with phase := .ready out }
            else
              s' = s
          | _ => s' = s
  step_labeled := by
    intro s a s' h
    cases a with
    | invoke j inp =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener]
    | respond j out =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control]
    | stop j =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener]
    | internal _ e => exact Empty.elim e
    | send e m =>
      obtain ⟨hSrc, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, completeTopo, hSrc]
    | receive e m =>
      obtain ⟨hDst, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDst]
  input_enabled := by
    intro s a ha
    cases a with
    | invoke j inp =>
      have hj : j = i := by
        simp [PointToPoint.role, PointToPoint.control, listener] at ha
        exact ha
      cases hs : s.stopped <;> cases hp : s.phase
      · exact ⟨{ s with phase := .sending inp }, hj, by simp [hs]⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
      · exact ⟨s, hj, rfl⟩
    | stop j =>
      have hj : j = i := by
        simp [PointToPoint.role, PointToPoint.control, listener] at ha
        exact ha
      exact ⟨{ s with stopped := true }, hj, rfl⟩
    | receive e m =>
      have hDst : e.2 = i := by
        simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
        exact ha
      by_cases hSt : s.stopped = true
      · exact ⟨s, hDst, by simp [hSt]⟩
      · cases m with
        | req seq inp =>
          by_cases hH : i = home
          · exact ⟨{ s with
                regVal := (transition s.regVal inp).2
                outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [(seq, (transition s.regVal inp).1)]) },
              hDst, by simp [hSt, hH]⟩
          · exact ⟨s, hDst, by simp [hSt, hH]⟩
        | resp seq out =>
          cases hp : s.phase
          · exact ⟨s, hDst, by simp [hSt]⟩
          · exact ⟨s, hDst, by simp [hSt]⟩
          · by_cases hM : e.1 = home ∧ seq = s.opSeq
            · exact ⟨{ s with phase := .ready out }, hDst, by simp [hSt, hM]⟩
            · exact ⟨s, hDst, by simp [hSt, hM]⟩
          · exact ⟨s, hDst, by simp [hSt]⟩
    | respond j out =>
      simp [PointToPoint.role, PointToPoint.control, listener] at ha
      split_ifs at ha
    | send e m =>
      simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
      split_ifs at ha
    | internal j e => exact Empty.elim e

def endpoints {n : Nat} (v0 : Val) (home : Fin n) :
    Endpoints (completeTopo n) (fun _ : Fin n => NodeState n Val) (HomeMsg Val) (RegInput Val) (RegOutput Val) Empty where
  process i := nodeAutomaton v0 home i
  interface _ _ := rfl

/-- The full `PointToPoint.network` IOA for the Home-Node atomic register protocol. -/
noncomputable def network {n : Nat} (v0 : Val) (home : Fin n) :=
  PointToPoint.network (endpoints v0 home)

/-- Local task partition at node `i`:
- `.inl ()`: send `.req` to `home`
- `.inr (.inl ())`: emit `.respond` to local client
- `.inr (.inr dst)`: (at `home`) send `.resp` to client `dst` -/
abbrev LocalTask (n : Nat) := Unit ⊕ Unit ⊕ Fin n

def nodeTaskPartition {n : Nat} (v0 : Val) (home i : Fin n) :
    TaskPartition (nodeAutomaton v0 home i) where
  Task := LocalTask n
  member t a :=
    match t, a with
    | .inl (), .send e (.req _ _) => e.1 = i
    | .inr (.inl ()), .respond j _ => j = i
    | .inr (.inr dst), .send e (.resp _ _) => e.1 = i ∧ e.2 = dst
    | _, _ => False
  nonempty t := by
    cases t with
    | inl u =>
      cases u
      exact ⟨.send (i, home) (.req 0 .read), rfl⟩
    | inr r =>
      cases r with
      | inl u =>
        cases u
        exact ⟨.respond i .ack, rfl⟩
      | inr dst =>
        exact ⟨.send (i, dst) (.resp 0 .ack), rfl, rfl⟩
  covers a := by
    constructor
    · intro ha
      cases a with
      | send e m =>
        have hSrc : e.1 = i := by
          simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
          rcases ha with h | h
          · exact h
          · split_ifs at h
        cases m with
        | req _ _ => exact ⟨.inl (), hSrc⟩
        | resp _ _ => exact ⟨.inr (.inr e.2), hSrc, rfl⟩
      | respond j _ =>
        have hJ : j = i := by
          simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at ha
          rcases ha with h | h
          · exact h
          · split_ifs at h
        exact ⟨.inr (.inl ()), hJ⟩
      | invoke _ _ =>
        simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at ha
        split_ifs at ha <;> rcases ha with h | h <;> cases h
      | stop _ =>
        simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at ha
        split_ifs at ha <;> rcases ha with h | h <;> cases h
      | receive _ _ =>
        simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
        split_ifs at ha <;> rcases ha with h | h <;> cases h
      | internal _ e => exact Empty.elim e
    · rintro ⟨t, ht⟩
      cases t with
      | inl u =>
        cases u
        cases a with
        | send e m =>
          cases m with
          | req _ _ =>
            simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ht]
          | resp _ _ => cases ht
        | invoke _ _ => cases ht
        | respond _ _ => cases ht
        | stop _ => cases ht
        | receive _ _ => cases ht
        | internal _ e => exact Empty.elim e
      | inr r =>
        cases r with
        | inl u =>
          cases u
          cases a with
          | respond j _ =>
            simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, ht]
          | invoke _ _ => cases ht
          | stop _ => cases ht
          | send _ _ => cases ht
          | receive _ _ => cases ht
          | internal _ e => exact Empty.elim e
        | inr dst =>
          cases a with
          | send e m =>
            cases m with
            | req _ _ => cases ht
            | resp _ _ =>
              simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ht.1]
          | invoke _ _ => cases ht
          | respond _ _ => cases ht
          | stop _ => cases ht
          | receive _ _ => cases ht
          | internal _ e => exact Empty.elim e
  disjoint := by
    intro t1 t2 a h1 h2
    cases t1 with
    | inl u1 =>
      cases u1
      cases a with
      | send e m =>
        cases m with
        | req _ _ =>
          cases t2 with
          | inl u2 => cases u2; rfl
          | inr r2 => cases r2 <;> simp at h2
        | resp _ _ => cases h1
      | invoke _ _ => cases h1
      | respond _ _ => cases h1
      | stop _ => cases h1
      | receive _ _ => cases h1
      | internal _ e => exact Empty.elim e
    | inr r1 =>
      cases r1 with
      | inl u1 =>
        cases u1
        cases a with
        | respond j _ =>
          cases t2 with
          | inl u2 => cases u2; cases h2
          | inr r2 =>
            cases r2 with
            | inl u2 => cases u2; rfl
            | inr _ => cases h2
        | invoke _ _ => cases h1
        | stop _ => cases h1
        | send _ _ => cases h1
        | receive _ _ => cases h1
        | internal _ e => exact Empty.elim e
      | inr dst1 =>
        cases a with
        | send e m =>
          cases m with
          | req _ _ => cases h1
          | resp _ _ =>
            cases t2 with
            | inl u2 => cases u2; cases h2
            | inr r2 =>
              cases r2 with
              | inl u2 => cases u2; cases h2
              | inr dst2 => simp at h1 h2; rw [← h1.2, ← h2.2]
        | invoke _ _ => cases h1
        | respond _ _ => cases h1
        | stop _ => cases h1
        | receive _ _ => cases h1
        | internal _ e => exact Empty.elim e

/-- Combined network task partition (node tasks + per-edge FIFO delivery tasks). -/
noncomputable def tasks {n : Nat} (v0 : Val) (home : Fin n) :
    TaskPartition (network v0 home) :=
  PointToPoint.tasks (endpoints v0 home) (fun i => nodeTaskPartition v0 home i)

/-- Standard well-formed client assumption: each client invokes only when idle and unstopped. -/
def WellFormedClient {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) : Prop :=
  ∀ k i inp s', r.events.get? k = some (.invoke i inp, s') →
    (node (r.stateAt k) i).phase = .idle ∧ (node (r.stateAt k) i).stopped = false

/-- Reliable network assumption (no stopping failures). -/
def NoStops {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) : Prop :=
  ∀ k i s', r.events.get? k ≠ some (.stop i, s')

/-! ## Pipeline Stage Invariant (Single In-Flight Operation per Client) -/

/-- Exact pipeline stage of client `i`'s current operation (seq = `(node cfg i).opSeq`). -/
inductive ClientStage (Val : Type) where
  | idle
  | sending (inp : RegInput Val)
  | reqInFlight (inp : RegInput Val)
  | respQueued (out : RegOutput Val)
  | respInFlight (out : RegOutput Val)
  | ready (out : RegOutput Val)
  | dropped

/-- Predicate describing the exact pipeline state of client `i` across `node cfg i`,
`wire cfg (i, home)`, `(node cfg home).outbox i`, and `wire cfg (home, i)`. -/
def MatchesStage {n : Nat} {Val : Type} (home : Fin n) (cfg : HomeConfig n Val)
    (i : Fin n) : ClientStage Val → Prop
  | .idle =>
      (node cfg i).phase = .idle ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp, m ≠ .req s inp) ∧
      (node cfg home).outbox i = [] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out, m ≠ .resp s out)
  | .sending inp =>
      (node cfg i).phase = .sending inp ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp', m ≠ .req s inp') ∧
      (node cfg home).outbox i = [] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out, m ≠ .resp s out)
  | .reqInFlight inp =>
      (node cfg i).phase = .waiting ∧
      (wire cfg (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) =
        [.req (node cfg i).opSeq inp] ∧
      (node cfg home).outbox i = [] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out, m ≠ .resp s out)
  | .respQueued out =>
      (node cfg i).phase = .waiting ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp, m ≠ .req s inp) ∧
      (node cfg home).outbox i = [((node cfg i).opSeq, out)] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out', m ≠ .resp s out')
  | .respInFlight out =>
      (node cfg i).phase = .waiting ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp, m ≠ .req s inp) ∧
      (node cfg home).outbox i = [] ∧
      (wire cfg (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
        [.resp (node cfg i).opSeq out]
  | .ready out =>
      (node cfg i).phase = .ready out ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp, m ≠ .req s inp) ∧
      (node cfg home).outbox i = [] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out', m ≠ .resp s out')
  | .dropped =>
      (node cfg i).phase = .waiting ∧
      (∀ m ∈ wire cfg (i, home), ∀ s inp, m ≠ .req s inp) ∧
      (node cfg home).outbox i = [] ∧
      (∀ m ∈ wire cfg (home, i), ∀ s out, m ≠ .resp s out)

/-- Channel cleanliness: only `(i, home)` can ever carry `.req`, and only `(home, i)` can ever
carry `.resp` (in fact, non-star edges are always empty). -/
def CleanWires {n : Nat} {Val : Type} (home : Fin n) (cfg : HomeConfig n Val) : Prop :=
  (∀ e : Fin n × Fin n, ∀ s inp, .req s inp ∈ wire cfg e → e.2 = home) ∧
  (∀ e : Fin n × Fin n, ∀ s out, .resp s out ∈ wire cfg e → e.1 = home)

private lemma filter_req_eq_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : ∀ m ∈ l, ∀ s inp, m ≠ .req s inp) :
    l.filter (fun m => match m with | .req _ _ => true | _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    cases x with
    | req s inp => exact absurd rfl (h _ List.mem_cons_self s inp)
    | resp s out =>
      simp only [List.filter_cons]
      exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

private lemma filter_resp_eq_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : ∀ m ∈ l, ∀ s out, m ≠ .resp s out) :
    l.filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    cases x with
    | req s inp =>
      simp only [List.filter_cons]
      exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    | resp s out => exact absurd rfl (h _ List.mem_cons_self s out)

private lemma no_req_of_filter_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : l.filter (fun m => match m with | .req _ _ => true | _ => false) = []) :
    ∀ m ∈ l, ∀ s inp, m ≠ .req s inp := by
  intro m hm s inp hEq
  subst hEq
  have hMem : HomeMsg.req s inp ∈ l.filter (fun m => match m with | .req _ _ => true | _ => false) :=
    List.mem_filter.mpr ⟨hm, rfl⟩
  rw [h] at hMem; cases hMem

private lemma no_resp_of_filter_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : l.filter (fun m => match m with | .resp _ _ => true | _ => false) = []) :
    ∀ m ∈ l, ∀ s out, m ≠ .resp s out := by
  intro m hm s out hEq
  subst hEq
  have hMem : HomeMsg.resp s out ∈ l.filter (fun m => match m with | .resp _ _ => true | _ => false) :=
    List.mem_filter.mpr ⟨hm, rfl⟩
  rw [h] at hMem; cases hMem

/-- **Core Pipeline Invariant**: at every step `k` of any execution of `network v0 home`,
all wires are clean and every client `i` is in a unique well-defined `ClientStage`. -/
theorem homeNode_pipeline_invariant {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) :
    ∀ k, CleanWires home (r.stateAt k) ∧
      ∀ i : Fin n, ∃ st : ClientStage Val, MatchesStage home (r.stateAt k) i st := by
  intro k
  induction k with
  | zero =>
    have hInit := hExec.1
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => by
      have hE := hInit (.inr e)
      simpa [wire, Path.stateAt, family, fifo, LabeledFIFO.channel, SerialFIFO.channel] using hE
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hInit (.inl i)
    refine ⟨⟨fun e s inp hm => (by rw [hWire0 e] at hm; cases hm),
             fun e s out hm => (by rw [hWire0 e] at hm; cases hm)⟩, fun i => ⟨.idle, ?_⟩⟩
    refine ⟨by simp [hNode0, initState], fun m hm => ?_, by simp [hNode0, initState], fun m hm => ?_⟩
    · rw [hWire0] at hm; cases hm
    · rw [hWire0] at hm; cases hm
  | succ k ih =>
    obtain ⟨hClean, hStage⟩ := ih
    cases hEv : r.events.get? k with
    | none =>
      simp only [Path.stateAt, hEv]
      exact ⟨hClean, hStage⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      -- Helper: extract node step and wire step
      have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
          node cfg' j = node (r.stateAt k) j := fun j hAbs => by
        have hJ := hStep.2 (.inl j)
        simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        exact hJ
      have hWireSame : ∀ e, (family (endpoints v0 home) (.inr e)).role a = .absent →
          wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
        have hE := hStep.2 (.inr e)
        simp only [Participates, hAbs, ↓reduceIte] at hE
        exact hE
      cases a with
      | invoke j inp =>
        have hWireAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hJUpd⟩ := hJStep
        have hOutboxEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
          intro i
          by_cases hJH : j = home
          · subst hJH
            cases hStp : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
              simp [hStp, hPh] at hJUpd <;> simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        refine ⟨⟨fun e s inp' hm => hClean.1 e s inp' (by rwa [← hWireAll e]),
                 fun e s out' hm => hClean.2 e s out' (by rwa [← hWireAll e])⟩, fun i => ?_⟩
        obtain ⟨st, hSt⟩ := hStage i
        by_cases hIJ : i = j
        · subst hIJ
          cases hStp : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase
          · simp only [hStp, hPh] at hJUpd
            cases st with
            | idle =>
              refine ⟨.sending inp, ?_, ?_, ?_, ?_⟩
              · simp [hJUpd]
              · rw [hWireAll]; exact hSt.2.1
              · rw [hOutboxEq]; exact hSt.2.2.1
              · rw [hWireAll]; exact hSt.2.2.2
            | sending _ => rw [hSt.1] at hPh; cases hPh
            | reqInFlight _ => rw [hSt.1] at hPh; cases hPh
            | respQueued _ => rw [hSt.1] at hPh; cases hPh
            | respInFlight _ => rw [hSt.1] at hPh; cases hPh
            | ready _ => rw [hSt.1] at hPh; cases hPh
            | dropped => rw [hSt.1] at hPh; cases hPh
          all_goals
            simp only [hStp, hPh] at hJUpd
            refine ⟨st, ?_⟩
            cases st <;> simpa [MatchesStage, hJUpd, hWireAll, hOutboxEq] using hSt
        · have hSameI : node cfg' i = node (r.stateAt k) i :=
            hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
          refine ⟨st, ?_⟩
          cases st <;> simpa [MatchesStage, hSameI, hWireAll, hOutboxEq] using hSt
      | respond j out =>
        have hWireAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, hReady, hJUpd⟩ := hJStep
        have hOutboxEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
          intro i
          by_cases hJH : j = home
          · subst hJH; simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        refine ⟨⟨fun e s inp' hm => hClean.1 e s inp' (by rwa [← hWireAll e]),
                 fun e s out' hm => hClean.2 e s out' (by rwa [← hWireAll e])⟩, fun i => ?_⟩
        obtain ⟨st, hSt⟩ := hStage i
        by_cases hIJ : i = j
        · subst hIJ
          cases st with
          | ready out' =>
            refine ⟨.idle, ?_, ?_, ?_, ?_⟩
            · simp [hJUpd]
            · rw [hWireAll]; exact hSt.2.1
            · rw [hOutboxEq]; exact hSt.2.2.1
            · rw [hWireAll]; exact hSt.2.2.2
          | idle => rw [hSt.1] at hReady; cases hReady
          | sending _ => rw [hSt.1] at hReady; cases hReady
          | reqInFlight _ => rw [hSt.1] at hReady; cases hReady
          | respQueued _ => rw [hSt.1] at hReady; cases hReady
          | respInFlight _ => rw [hSt.1] at hReady; cases hReady
          | dropped => rw [hSt.1] at hReady; cases hReady
        · have hSameI : node cfg' i = node (r.stateAt k) i :=
            hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
          refine ⟨st, ?_⟩
          cases st <;> simpa [MatchesStage, hSameI, hWireAll, hOutboxEq] using hSt
      | stop j =>
        have hWireAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hJUpd⟩ := hJStep
        have hOutboxEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
          intro i
          by_cases hJH : j = home
          · subst hJH; simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        refine ⟨⟨fun e s inp' hm => hClean.1 e s inp' (by rwa [← hWireAll e]),
                 fun e s out' hm => hClean.2 e s out' (by rwa [← hWireAll e])⟩, fun i => ?_⟩
        obtain ⟨st, hSt⟩ := hStage i
        by_cases hIJ : i = j
        · subst hIJ
          refine ⟨st, ?_⟩
          cases st <;> simpa [MatchesStage, hJUpd, hWireAll, hOutboxEq] using hSt
        · have hSameI : node cfg' i = node (r.stateAt k) i :=
            hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
          refine ⟨st, ?_⟩
          cases st <;> simpa [MatchesStage, hSameI, hWireAll, hOutboxEq] using hSt
      | internal _ e => exact Empty.elim e
      | send e m =>
        have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩
          cases Option.some.inj hp
          simpa [wire] using hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hSrcStep : (nodeAutomaton v0 home e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
          have hJ := hStep.2 (.inl e.1)
          have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        cases m with
        | req seq inp =>
          obtain ⟨_, _, hE2, hPhaseS, hSeqEq, hSrcUpd⟩ := hSrcStep
          have hOutboxEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
            intro i
            by_cases hSH : e.1 = home
            · rw [← hSH]; simp [hSrcUpd]
            · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]
          refine ⟨⟨fun d s inp' hm => ?_, fun d s out' hm => ?_⟩, fun i => ?_⟩
          · by_cases hDE : d = e
            · subst hDE; rw [hWireE] at hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact hClean.1 d s inp' hm1
              · exact hE2
            · exact hClean.1 d s inp' (by rwa [← hWireNe d hDE])
          · by_cases hDE : d = e
            · subst hDE; rw [hWireE] at hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact hClean.2 d s out' hm1
              · simp at hm2
            · exact hClean.2 d s out' (by rwa [← hWireNe d hDE])
          · obtain ⟨st, hSt⟩ := hStage i
            by_cases hIS : i = e.1
            · subst hIS
              cases st with
              | sending inp' =>
                have hInpEq : inp' = inp := by
                  have := hSt.1.symm.trans hPhaseS
                  injection this
                subst hInpEq
                have hEEq : (e.1, home) = e := Prod.ext rfl hE2.symm
                refine ⟨.reqInFlight inp', ?_, ?_, ?_, ?_⟩
                · simp [hSrcUpd]
                · rw [hEEq, hWireE, List.filter_append, filter_req_eq_nil (by rw [← hEEq]; exact hSt.2.1)]
                  simp [hSrcUpd, hSeqEq]
                · rw [hOutboxEq]; exact hSt.2.2.1
                · intro m hm s out' hEq
                  by_cases hEH : (home, e.1) = e
                  · rw [hEH, hWireE] at hm
                    rcases List.mem_append.mp hm with hm1 | hm2
                    · exact hSt.2.2.2 m (by rwa [hEH]) s out' hEq
                    · simp [hEq] at hm2
                  · rw [hWireNe (home, e.1) hEH] at hm
                    exact hSt.2.2.2 m hm s out' hEq
              | idle => rw [hSt.1] at hPhaseS; cases hPhaseS
              | reqInFlight _ => rw [hSt.1] at hPhaseS; cases hPhaseS
              | respQueued _ => rw [hSt.1] at hPhaseS; cases hPhaseS
              | respInFlight _ => rw [hSt.1] at hPhaseS; cases hPhaseS
              | ready _ => rw [hSt.1] at hPhaseS; cases hPhaseS
              | dropped => rw [hSt.1] at hPhaseS; cases hPhaseS
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])
              have hNeReq : (i, home) ≠ e := fun h => hIS (congrArg Prod.fst h)
              have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) := hWireNe _ hNeReq
              have hRespFilter : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                  (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                by_cases hEH : (home, i) = e
                · rw [hEH, hWireE, List.filter_append]; simp
                · rw [hWireNe _ hEH]
              have hNoResp : (∀ m ∈ wire (r.stateAt k) (home, i), ∀ s out', m ≠ .resp s out') →
                  ∀ m ∈ wire cfg' (home, i), ∀ s out', m ≠ .resp s out' := by
                intro hOld
                exact no_resp_of_filter_nil (by rw [hRespFilter]; exact filter_resp_eq_nil hOld)
              refine ⟨st, ?_⟩
              cases st with
              | idle => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
              | sending _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
              | reqInFlight _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1, hSameI]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
              | respQueued _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq, hSameI]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
              | respInFlight _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hRespFilter, hSameI]; exact hSt.2.2.2⟩
              | ready _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
              | dropped => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp hSt.2.2.2⟩
        | resp seq out =>
          obtain ⟨_, _, hE1Home, rest, hOutboxE2, hSrcUpd⟩ := hSrcStep
          have hPhaseEq : ∀ i, (node cfg' i).phase = (node (r.stateAt k) i).phase ∧
              (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := by
            intro i
            by_cases hIS : i = e.1
            · subst hIS; simp [hSrcUpd]
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact ⟨rfl, rfl⟩
          refine ⟨⟨fun d s inp' hm => ?_, fun d s out' hm => ?_⟩, fun i => ?_⟩
          · by_cases hDE : d = e
            · subst hDE; rw [hWireE] at hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact hClean.1 d s inp' hm1
              · simp at hm2
            · exact hClean.1 d s inp' (by rwa [← hWireNe d hDE])
          · by_cases hDE : d = e
            · subst hDE; rw [hWireE] at hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact hClean.2 d s out' hm1
              · exact hE1Home
            · exact hClean.2 d s out' (by rwa [← hWireNe d hDE])
          · obtain ⟨st, hSt⟩ := hStage i
            have hReqFilter : (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) =
                (wire (r.stateAt k) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
              by_cases hEH : (i, home) = e
              · rw [hEH, hWireE, List.filter_append]; simp
              · rw [hWireNe _ hEH]
            have hNoReq : (∀ m ∈ wire (r.stateAt k) (i, home), ∀ s inp', m ≠ .req s inp') →
                ∀ m ∈ wire cfg' (i, home), ∀ s inp', m ≠ .req s inp' := fun hOld =>
              no_req_of_filter_nil (by rw [hReqFilter]; exact filter_req_eq_nil hOld)
            by_cases hID : i = e.2
            · subst hID
              cases st with
              | respQueued out' =>
                have hPairEq : (seq, out) = ((node (r.stateAt k) e.2).opSeq, out') ∧ rest = [] := by
                  have h1 := hOutboxE2.symm.trans (hE1Home ▸ hSt.2.2.1)
                  cases h1; exact ⟨rfl, rfl⟩
                obtain ⟨hP, rfl⟩ := hPairEq
                have hSeqEq : seq = (node (r.stateAt k) e.2).opSeq := congrArg Prod.fst hP
                have hOutEq : out = out' := congrArg Prod.snd hP
                subst hOutEq
                have hEEq : (home, e.2) = e := Prod.ext hE1Home.symm rfl
                refine ⟨.respInFlight out, ?_, hNoReq hSt.2.1, ?_, ?_⟩
                · rw [(hPhaseEq e.2).1]; exact hSt.1
                · rw [← hE1Home, hSrcUpd]; simp [Function.update_self]
                · rw [hEEq, hWireE, List.filter_append, filter_resp_eq_nil (by rw [← hEEq]; exact hSt.2.2.2)]
                  simp [(hPhaseEq e.2).2, hSeqEq]
              | idle => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              | sending _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              | reqInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              | respInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              | ready _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              | dropped => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
            · have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                rw [← hE1Home, hSrcUpd]; simp [Function.update_of_ne hID]
              have hNeResp : (home, i) ≠ e := fun h => hID (congrArg Prod.snd h)
              have hW2 : wire cfg' (home, i) = wire (r.stateAt k) (home, i) := hWireNe _ hNeResp
              refine ⟨st, ?_⟩
              cases st with
              | idle => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
              | sending _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
              | reqInFlight _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hReqFilter, (hPhaseEq i).2]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
              | respQueued _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI, (hPhaseEq i).2]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
              | respInFlight _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2, (hPhaseEq i).2]; exact hSt.2.2.2⟩
              | ready _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
              | dropped => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, hNoReq hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
      | receive e m =>
        have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩
          cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS
          exact hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hDstStep : (nodeAutomaton v0 home e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
          have hJ := hStep.2 (.inl e.2)
          have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        have hClean' : CleanWires home cfg' := by
          refine ⟨fun d s inp' hm => ?_, fun d s out' hm => ?_⟩
          · by_cases hDE : d = e
            · subst hDE; exact hClean.1 d s inp' (by rw [hWireE]; exact List.mem_cons_of_mem _ hm)
            · exact hClean.1 d s inp' (by rwa [← hWireNe d hDE])
          · by_cases hDE : d = e
            · subst hDE; exact hClean.2 d s out' (by rw [hWireE]; exact List.mem_cons_of_mem _ hm)
            · exact hClean.2 d s out' (by rwa [← hWireNe d hDE])
        refine ⟨hClean', fun i => ?_⟩
        obtain ⟨_, hDstUpd⟩ := hDstStep
        cases m with
        | req seq inp =>
          have hE2Home : e.2 = home := hClean.1 e seq inp (by rw [hWireE]; exact List.mem_cons_self)
          have hPhaseEq : ∀ j, (node cfg' j).phase = (node (r.stateAt k) j).phase ∧
              (node cfg' j).opSeq = (node (r.stateAt k) j).opSeq := by
            intro j
            by_cases hJD : j = e.2
            · subst hJD
              split_ifs at hDstUpd <;> simp [hDstUpd]
            · rw [hNodeSame j (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hJD])]; exact ⟨rfl, rfl⟩
          have hRespFilter : ∀ j, (wire cfg' (home, j)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
              (wire (r.stateAt k) (home, j)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
            intro j
            by_cases hEH : (home, j) = e
            · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE
              simpa using hF.symm
            · rw [hWireNe _ hEH]
          have hNoResp : ∀ j, (∀ m ∈ wire (r.stateAt k) (home, j), ∀ s out', m ≠ .resp s out') →
              ∀ m ∈ wire cfg' (home, j), ∀ s out', m ≠ .resp s out' := fun j hOld =>
            no_resp_of_filter_nil (by rw [hRespFilter j]; exact filter_resp_eq_nil hOld)
          obtain ⟨st, hSt⟩ := hStage i
          by_cases hIS : i = e.1
          · subst hIS
            have hEEq : (e.1, home) = e := Prod.ext rfl hE2Home.symm
            cases st with
            | reqInFlight inp' =>
              have hF := hSt.2.1
              rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq, HomeMsg.req.injEq] at hF
              obtain ⟨⟨hSeqEq, hInpEq⟩, hTailNil⟩ := hF
              have hNoReq' : ∀ m ∈ wire cfg' (e.1, home), ∀ s inp'', m ≠ .req s inp'' := by
                rw [hEEq]; exact no_req_of_filter_nil hTailNil
              by_cases hStop : (node (r.stateAt k) e.2).stopped = true
              · simp only [hStop, ↓reduceIte] at hDstUpd
                refine ⟨.dropped, ?_, hNoReq', ?_, hNoResp e.1 hSt.2.2.2⟩
                · rw [(hPhaseEq e.1).1]; exact hSt.1
                · rw [← hE2Home, hDstUpd, hE2Home]; exact hSt.2.2.1
              · have hStopH : ¬ (node (r.stateAt k) home).stopped = true := by rwa [← hE2Home]
                simp only [hE2Home, hStopH, ↓reduceIte] at hDstUpd
                refine ⟨.respQueued (transition (node (r.stateAt k) home).regVal inp).1, ?_, hNoReq', ?_, hNoResp e.1 hSt.2.2.2⟩
                · rw [(hPhaseEq e.1).1]; exact hSt.1
                · rw [hDstUpd]
                  simp [Function.update_self, hSt.2.2.1, hSeqEq, (hPhaseEq e.1).2]
            | idle => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | sending _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | respQueued _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | respInFlight _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | ready _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | dropped => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
          · have hNeReq : (i, home) ≠ e := fun h => hIS (congrArg Prod.fst h)
            have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) := hWireNe _ hNeReq
            have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
              rw [← hE2Home]
              split_ifs at hDstUpd
              · rw [hDstUpd]
              · rw [hDstUpd]; simp [Function.update_of_ne hIS]
            refine ⟨st, ?_⟩
            cases st with
            | idle => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
            | sending _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
            | reqInFlight _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1, (hPhaseEq i).2]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
            | respQueued _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI, (hPhaseEq i).2]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
            | respInFlight _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, by rw [hRespFilter i, (hPhaseEq i).2]; exact hSt.2.2.2⟩
            | ready _ => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
            | dropped => exact ⟨by rw [(hPhaseEq i).1]; exact hSt.1, by rw [hW1]; exact hSt.2.1, by rw [hOutI]; exact hSt.2.2.1, hNoResp i hSt.2.2.2⟩
        | resp seq out =>
          have hE1Home : e.1 = home := hClean.2 e seq out (by rw [hWireE]; exact List.mem_cons_self)
          have hOutboxEq : ∀ j, (node cfg' home).outbox j = (node (r.stateAt k) home).outbox j := by
            intro j
            by_cases hDH : e.2 = home
            · rw [← hDH]
              by_cases hStp : (node (r.stateAt k) e.2).stopped = true
              · simp [hStp] at hDstUpd; simp [hDstUpd]
              · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                  (try split_ifs at hDstUpd) <;> simp [hDstUpd]
            · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDH])]
          have hReqFilter : ∀ j, (wire cfg' (j, home)).filter (fun m => match m with | .req _ _ => true | _ => false) =
              (wire (r.stateAt k) (j, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
            intro j
            by_cases hEH : (j, home) = e
            · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .req _ _ => true | _ => false)) hWireE
              simpa using hF.symm
            · rw [hWireNe _ hEH]
          have hNoReq : ∀ j, (∀ m ∈ wire (r.stateAt k) (j, home), ∀ s inp', m ≠ .req s inp') →
              ∀ m ∈ wire cfg' (j, home), ∀ s inp', m ≠ .req s inp' := fun j hOld =>
            no_req_of_filter_nil (by rw [hReqFilter j]; exact filter_req_eq_nil hOld)
          obtain ⟨st, hSt⟩ := hStage i
          by_cases hID : i = e.2
          · subst hID
            have hEEq : (home, e.2) = e := Prod.ext hE1Home.symm rfl
            cases st with
            | respInFlight out' =>
              have hF := hSt.2.2.2
              rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq, HomeMsg.resp.injEq] at hF
              obtain ⟨⟨hSeqEq, hOutEq⟩, hTailNil⟩ := hF
              subst hOutEq
              have hNoResp' : ∀ m ∈ wire cfg' (home, e.2), ∀ s out'', m ≠ .resp s out'' := by
                rw [hEEq]; exact no_resp_of_filter_nil hTailNil
              by_cases hStop : (node (r.stateAt k) e.2).stopped = true
              · simp only [hStop, ↓reduceIte] at hDstUpd
                refine ⟨.dropped, by rw [hDstUpd]; exact hSt.1, hNoReq e.2 hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp'⟩
              · simp only [hStop, ↓reduceIte, hSt.1, hE1Home, hSeqEq, and_self] at hDstUpd
                refine ⟨.ready out, by rw [hDstUpd], hNoReq e.2 hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, hNoResp'⟩
            | idle => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | sending _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | reqInFlight _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | respQueued _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | ready _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | dropped => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
          · have hSameI : node cfg' i = node (r.stateAt k) i :=
              hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
            have hNeResp : (home, i) ≠ e := fun h => hID (congrArg Prod.snd h)
            have hW2 : wire cfg' (home, i) = wire (r.stateAt k) (home, i) := hWireNe _ hNeResp
            refine ⟨st, ?_⟩
            cases st with
            | idle => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
            | sending _ => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
            | reqInFlight _ => exact ⟨by rw [hSameI]; exact hSt.1, by rw [hReqFilter i, hSameI]; exact hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
            | respQueued _ => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq, hSameI]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
            | respInFlight _ => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2, hSameI]; exact hSt.2.2.2⟩
            | ready _ => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩
            | dropped => exact ⟨by rw [hSameI]; exact hSt.1, hNoReq i hSt.2.1, by rw [hOutboxEq]; exact hSt.2.2.1, by rw [hW2]; exact hSt.2.2.2⟩

/-! ## Corollary 1: Every FIFO Wire Has Queue Length `≤ 1` -/

private lemma length_eq_filter_req_add_resp {Val : Type} (l : List (HomeMsg Val)) :
    l.length =
      (l.filter (fun m => match m with | .req _ _ => true | _ => false)).length +
      (l.filter (fun m => match m with | .resp _ _ => true | _ => false)).length := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    cases x <;> simp [ih] <;> omega

/-- Every directed FIFO channel `(u, v)` in `HomeNode.network` holds at most `1` in-flight packet
at every reachable configuration (even on the self-edge `(home, home)`!). -/
theorem homeNode_wire_length_le_one {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) (k : Nat) (e : Fin n × Fin n) :
    (wire (r.stateAt k) e).length ≤ 1 := by
  obtain ⟨hClean, hStage⟩ := homeNode_pipeline_invariant hExec k
  rw [length_eq_filter_req_add_resp]
  have hReqLe : (wire (r.stateAt k) e |>.filter (fun m => match m with | .req _ _ => true | _ => false)).length ≤
      if e.2 = home then 1 else 0 := by
    by_cases h2 : e.2 = home
    · simp only [h2, ↓reduceIte]
      have hEEq : e = (e.1, home) := Prod.ext rfl h2
      rw [hEEq]
      obtain ⟨st, hSt⟩ := hStage e.1
      cases st with
      | reqInFlight _ => rw [hSt.2.1]; simp
      | idle => rw [filter_req_eq_nil hSt.2.1]; simp
      | sending _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | respQueued _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | respInFlight _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | ready _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | dropped => rw [filter_req_eq_nil hSt.2.1]; simp
    · simp only [h2, ↓reduceIte]
      rw [filter_req_eq_nil (fun m hm s inp hEq => h2 (hClean.1 e s inp (hEq ▸ hm)))]
      rfl
  have hRespLe : (wire (r.stateAt k) e |>.filter (fun m => match m with | .resp _ _ => true | _ => false)).length ≤
      if e.1 = home then 1 else 0 := by
    by_cases h1 : e.1 = home
    · simp only [h1, ↓reduceIte]
      have hEEq : e = (home, e.2) := Prod.ext h1 rfl
      rw [hEEq]
      obtain ⟨st, hSt⟩ := hStage e.2
      cases st with
      | respInFlight _ => rw [hSt.2.2.2]; simp
      | idle => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | sending _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | reqInFlight _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | respQueued _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | ready _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | dropped => rw [filter_resp_eq_nil hSt.2.2.2]; simp
    · simp only [h1, ↓reduceIte]
      rw [filter_resp_eq_nil (fun m hm s out hEq => h1 (hClean.2 e s out (hEq ▸ hm)))]
      rfl
  by_cases hBoth : e.1 = home ∧ e.2 = home
  · have hEEq : e = (home, home) := Prod.ext hBoth.1 hBoth.2
    rw [hEEq]
    obtain ⟨st, hSt⟩ := hStage home
    cases st with
    | reqInFlight _ => rw [hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | respInFlight _ => rw [filter_req_eq_nil hSt.2.1, hSt.2.2.2]; simp
    | idle => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | sending _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | respQueued _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | ready _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | dropped => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
  · split_ifs at hReqLe hRespLe <;> omega

/-! ## Corollary 2: Exact Message Complexity (`≤ 2` Messages per Invoked Operation) -/

/-- Number of `.invoke` events in prefix `0..N-1`. -/
def invokeCount {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => invokeCount r k + match r.events.get? k with | some (.invoke _ _, _) => 1 | _ => 0

/-- Number of `.send` events in prefix `0..N-1`. -/
def sendCount {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => sendCount r k + match r.events.get? k with | some (.send _ _, _) => 1 | _ => 0

/-- Remaining message-send credit for client `i` in `ClientStage`:
`sending` has 2 sends left (`req` + `resp`); `reqInFlight` and `respQueued` have 1 send left (`resp`);
`idle`, `respInFlight`, `ready`, `dropped` have 0 sends left. -/
def stageCredit {Val : Type} : ClientStage Val → Nat
  | .sending _ => 2
  | .reqInFlight _ => 1
  | .respQueued _ => 1
  | .idle | .respInFlight _ | .ready _ | .dropped => 0

/-- Unique stage credit of client `i` at configuration `cfg` (computed directly from observable fields). -/
def nodeCredit {n : Nat} {Val : Type} (home : Fin n) (cfg : HomeConfig n Val) (i : Fin n) : Nat :=
  match (node cfg i).phase with
  | .sending _ => 2
  | .waiting =>
    if (wire cfg (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) then 1
    else if !((node cfg home).outbox i).isEmpty then 1
    else 0
  | .idle | .ready _ => 0

private lemma nodeCredit_eq_stageCredit {n : Nat} {Val : Type} {home : Fin n}
    {cfg : HomeConfig n Val} {i : Fin n} {st : ClientStage Val}
    (hSt : MatchesStage home cfg i st) :
    nodeCredit home cfg i = stageCredit st := by
  unfold nodeCredit
  cases st with
  | idle => rw [hSt.1]; rfl
  | sending _ => rw [hSt.1]; rfl
  | ready _ => rw [hSt.1]; rfl
  | reqInFlight inp =>
    rw [hSt.1]
    have hAny : (wire cfg (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) = true := by
      rw [List.any_eq_true]
      have hMem : HomeMsg.req (node cfg i).opSeq inp ∈
          (wire cfg (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
        rw [hSt.2.1]; exact List.mem_cons_self
      obtain ⟨hm, _⟩ := List.mem_filter.mp hMem
      exact ⟨_, hm, rfl⟩
    simp [hAny, stageCredit]
  | respQueued _ =>
    rw [hSt.1]
    have hNoAny : (wire cfg (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) = false := by
      rw [Bool.eq_false_iff]; intro hT
      obtain ⟨m, hm, hmR⟩ := List.any_eq_true.mp hT
      cases m with
      | req s inp => exact hSt.2.1 _ hm s inp rfl
      | resp _ _ => cases hmR
    simp [hNoAny, hSt.2.2.1, stageCredit]
  | respInFlight _ =>
    rw [hSt.1]
    have hNoAny : (wire cfg (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) = false := by
      rw [Bool.eq_false_iff]; intro hT
      obtain ⟨m, hm, hmR⟩ := List.any_eq_true.mp hT
      cases m with
      | req s inp => exact hSt.2.1 _ hm s inp rfl
      | resp _ _ => cases hmR
    simp [hNoAny, hSt.2.2.1, stageCredit]
  | dropped =>
    rw [hSt.1]
    have hNoAny : (wire cfg (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) = false := by
      rw [Bool.eq_false_iff]; intro hT
      obtain ⟨m, hm, hmR⟩ := List.any_eq_true.mp hT
      cases m with
      | req s inp => exact hSt.2.1 _ hm s inp rfl
      | resp _ _ => cases hmR
    simp [hNoAny, hSt.2.2.1, stageCredit]

/-- **§17.1.2 Exact Message Complexity**:
in every prefix `N` of every execution of `HomeNode.network` (unconditionally, without fairness
or `NoStops`), total network sends are at most `2 * invokeCount r N`. -/
theorem homeNode_sends_le_two_mul_invokes {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) (N : Nat) :
    sendCount r N ≤ 2 * invokeCount r N := by
  -- Potential function: `sendCount r N + ∑ i, nodeCredit home (r.stateAt N) i ≤ 2 * invokeCount r N`!
  have hPot : ∀ k, sendCount r k + ∑ i : Fin n, nodeCredit home (r.stateAt k) i ≤ 2 * invokeCount r k := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ i : Fin n, nodeCredit home (r.stateAt 0) i = 0 := fun i => by
        have hI := hExec.1 (.inl i)
        change (node (r.stateAt 0) i) = initState v0 at hI
        simp [nodeCredit, hI, initState]
      simp [sendCount, invokeCount, h0]
    | succ k ih =>
      obtain ⟨hClean, hStage⟩ := homeNode_pipeline_invariant hExec k
      cases hEv : r.events.get? k with
      | none =>
        simp only [sendCount, invokeCount, Path.stateAt, hEv, add_zero]
        exact ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, invokeCount, Path.stateAt, hEv]
        have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
            node cfg' j = node (r.stateAt k) j := fun j hAbs => by
          have hJ := hStep.2 (.inl j)
          simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
          exact hJ
        have hWireSame : ∀ e, (family (endpoints v0 home) (.inr e)).role a = .absent →
            wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
          have hE := hStep.2 (.inr e)
          simp only [Participates, hAbs, ↓reduceIte] at hE
          exact hE
        cases a with
        | invoke j inp =>
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i + if i = j then 2 else 0 := by
            intro i
            by_cases hIJ : i = j
            · subst hIJ
              obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 i
              simp only [Path.stateAt, hEv] at hSt'
              rw [nodeCredit_eq_stageCredit hSt']
              cases st' <;> simp [stageCredit]
            · have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
                hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
              have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hJH : j = home
                · subst hJH
                  have hJ := hStep.2 (.inl j)
                  have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : HomeAct n Val) ≠ .absent := by
                    simp [PointToPoint.role, PointToPoint.control, listener]
                  have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
                    simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                  obtain ⟨_, hUpd⟩ := hJS
                  cases hS : (node (r.stateAt k) j).stopped <;> cases hP : (node (r.stateAt k) j).phase <;>
                    simp [hS, hP] at hUpd <;> simp [hUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
              simp [nodeCredit, hSameI, hWAll, hOutI, hIJ]
          have hSum : ∑ i : Fin n, nodeCredit home cfg' i ≤ (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + 2 := by
            calc ∑ i : Fin n, nodeCredit home cfg' i
                ≤ ∑ i : Fin n, (nodeCredit home (r.stateAt k) i + if i = j then 2 else 0) :=
                  Finset.sum_le_sum (fun i _ => hDelta i)
              _ = (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + ∑ i : Fin n, (if i = j then 2 else 0) :=
                  Finset.sum_add_distrib
              _ = (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + 2 := by
                  congr 1
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                  have hZero : ∑ i ∈ Finset.univ.erase j, (if i = j then 2 else 0) = 0 :=
                    Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
                  simp [hZero]
          dsimp only; omega
        | respond j out =>
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i := by
            intro i
            have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
              hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
            have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
              by_cases hJH : j = home
              · subst hJH
                have hJ := hStep.2 (.inl j)
                have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : HomeAct n Val) ≠ .absent := by
                  simp [PointToPoint.role, PointToPoint.control]
                have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
                  simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                obtain ⟨_, _, _, hUpd⟩ := hJS
                simp [hUpd]
              · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
            by_cases hIJ : i = j
            · subst hIJ
              have hJ := hStep.2 (.inl i)
              have hR : PointToPoint.role (completeTopo n) (.inl i) (.respond i out : HomeAct n Val) ≠ .absent := by
                simp [PointToPoint.role, PointToPoint.control]
              have hJS : (nodeAutomaton v0 home i).step (node (r.stateAt k) i) (.respond i out) (node cfg' i) := by
                simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
              obtain ⟨_, _, _, hUpd⟩ := hJS
              simp [nodeCredit, hUpd]
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              simp [nodeCredit, hSameI, hWAll, hOutI]
          have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDelta i)
          dsimp only; omega
        | stop j =>
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
            intro i
            have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
              hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
            have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
              by_cases hJH : j = home
              · subst hJH
                have hJ := hStep.2 (.inl j)
                have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : HomeAct n Val) ≠ .absent := by
                  simp [PointToPoint.role, PointToPoint.control, listener]
                have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
                  simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                obtain ⟨_, hUpd⟩ := hJS
                simp [hUpd]
              · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
            by_cases hIJ : i = j
            · subst hIJ
              have hJ := hStep.2 (.inl i)
              have hR : PointToPoint.role (completeTopo n) (.inl i) (.stop i : HomeAct n Val) ≠ .absent := by
                simp [PointToPoint.role, PointToPoint.control, listener]
              have hJS : (nodeAutomaton v0 home i).step (node (r.stateAt k) i) (.stop i) (node cfg' i) := by
                simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
              obtain ⟨_, hUpd⟩ := hJS
              simp [nodeCredit, hUpd, hWAll, hOutI]
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              simp [nodeCredit, hSameI, hWAll, hOutI]
          have hSum : ∑ i : Fin n, nodeCredit home cfg' i = ∑ i : Fin n, nodeCredit home (r.stateAt k) i :=
            Finset.sum_congr rfl (fun i _ => hDelta i)
          dsimp only; omega
        | internal _ e => exact Empty.elim e
        | send e m =>
          have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hSrcStep : (nodeAutomaton v0 home e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : HomeAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          cases m with
          | req seq inp =>
            obtain ⟨_, _, hE2, hPhaseS, _, hSrcUpd⟩ := hSrcStep
            have hSumDrop : (∑ i : Fin n, nodeCredit home cfg' i) + 1 ≤ ∑ i : Fin n, nodeCredit home (r.stateAt k) i := by
              have hEqOther : ∀ i : Fin n, i ≠ e.1 → nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
                intro i hne
                have hSameI : node cfg' i = node (r.stateAt k) i :=
                  hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])
                have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) :=
                  hWireNe _ (fun h => hne (congrArg Prod.fst h))
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  by_cases hSH : e.1 = home
                  · rw [← hSH, hSrcUpd]
                  · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]
                simp [nodeCredit, hSameI, hW1, hOutI]
              have hDropSrc : nodeCredit home cfg' e.1 + 1 = nodeCredit home (r.stateAt k) e.1 := by
                have hOld : nodeCredit home (r.stateAt k) e.1 = 2 := by simp [nodeCredit, hPhaseS]
                have hEEq : (e.1, home) = e := Prod.ext rfl hE2.symm
                have hNew : nodeCredit home cfg' e.1 = 1 := by
                  simp [nodeCredit, hSrcUpd, hEEq, hWireE]
                omega
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1),
                  ← Finset.add_sum_erase _ (fun i => nodeCredit home (r.stateAt k) i) (Finset.mem_univ e.1)]
              have hRest : ∑ i ∈ Finset.univ.erase e.1, nodeCredit home cfg' i =
                  ∑ i ∈ Finset.univ.erase e.1, nodeCredit home (r.stateAt k) i :=
                Finset.sum_congr rfl (fun i hi => hEqOther i (Finset.ne_of_mem_erase hi))
              omega
            dsimp only; omega
          | resp seq out =>
            obtain ⟨_, _, hE1Home, rest, hOutboxE2, hSrcUpd⟩ := hSrcStep
            have hSumDrop : (∑ i : Fin n, nodeCredit home cfg' i) + 1 ≤ ∑ i : Fin n, nodeCredit home (r.stateAt k) i := by
              have hEqOther : ∀ i : Fin n, i ≠ e.2 → nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
                intro i hne
                have hPhI : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
                  by_cases hIS : i = e.1
                  · subst hIS; simp [hSrcUpd]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  rw [← hE1Home, hSrcUpd]; simp [Function.update_of_ne hne]
                have hAnyW : (wire cfg' (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) =
                    (wire (r.stateAt k) (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) := by
                  by_cases hEH : (i, home) = e
                  · rw [hEH, hWireE]; simp
                  · rw [hWireNe _ hEH]
                simp [nodeCredit, hPhI, hOutI, hAnyW]
              have hDropDst : nodeCredit home cfg' e.2 + 1 = nodeCredit home (r.stateAt k) e.2 := by
                obtain ⟨st, hSt⟩ := hStage e.2
                cases st with
                | respQueued out' =>
                  have hOld := nodeCredit_eq_stageCredit hSt
                  obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 e.2
                  simp only [Path.stateAt, hEv] at hSt'
                  have hNew := nodeCredit_eq_stageCredit hSt'
                  have hEmptyOut : (node cfg' home).outbox e.2 = [] := by
                    have hPair : rest = [] := by
                      have h1 := hOutboxE2.symm.trans (hE1Home ▸ hSt.2.2.1)
                      cases h1; rfl
                    rw [← hE1Home, hSrcUpd]; simp [Function.update_self, hPair]
                  have hPhW : (node cfg' e.2).phase = .waiting := by
                    by_cases hD1 : e.2 = e.1
                    · rw [hD1, hSrcUpd]; exact hD1 ▸ hSt.1
                    · rw [hNodeSame e.2 (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hD1])]; exact hSt.1
                  have hNoReq : (wire cfg' (e.2, home)).any (fun m => match m with | .req _ _ => true | _ => false) = false := by
                    rw [Bool.eq_false_iff]; intro hT
                    obtain ⟨m, hm, hmR⟩ := List.any_eq_true.mp hT
                    cases m with
                    | req s inp =>
                      by_cases hEH : (e.2, home) = e
                      · rw [hEH, hWireE] at hm
                        rcases List.mem_append.mp hm with hm1 | hm2
                        · exact hSt.2.1 _ (by rwa [hEH]) s inp rfl
                        · simp at hm2
                      · exact hSt.2.1 _ (by rwa [← hWireNe _ hEH]) s inp rfl
                    | resp _ _ => cases hmR
                  have hNew0 : nodeCredit home cfg' e.2 = 0 := by simp [nodeCredit, hPhW, hNoReq, hEmptyOut]
                  rw [hOld, hNew0]; rfl
                | idle => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | sending _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | reqInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | respInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | ready _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | dropped => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.2),
                  ← Finset.add_sum_erase _ (fun i => nodeCredit home (r.stateAt k) i) (Finset.mem_univ e.2)]
              have hRest : ∑ i ∈ Finset.univ.erase e.2, nodeCredit home cfg' i =
                  ∑ i ∈ Finset.univ.erase e.2, nodeCredit home (r.stateAt k) i :=
                Finset.sum_congr rfl (fun i hi => hEqOther i (Finset.ne_of_mem_erase hi))
              omega
            dsimp only; omega
        | receive e m =>
          have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
            simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hDstStep : (nodeAutomaton v0 home e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
            have hJ := hStep.2 (.inl e.2)
            have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : HomeAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hDstUpd⟩ := hDstStep
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i := by
            intro i
            cases m with
            | req seq inp =>
              have hE2Home : e.2 = home := hClean.1 e seq inp (by rw [hWireE]; exact List.mem_cons_self)
              obtain ⟨st, hSt⟩ := hStage i
              obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 i
              simp only [Path.stateAt, hEv] at hSt'
              rw [nodeCredit_eq_stageCredit hSt, nodeCredit_eq_stageCredit hSt']
              by_cases hIS : i = e.1
              · subst hIS
                have hEEq : (e.1, home) = e := Prod.ext rfl hE2Home.symm
                cases st with
                | reqInFlight _ =>
                  have hPhW : (node cfg' e.1).phase = .waiting := by
                    by_cases h12 : e.1 = e.2
                    · rw [h12]
                      by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                      · simp only [hStp, ↓reduceIte] at hDstUpd; rw [hDstUpd, ← h12]; exact hSt.1
                      · have hStpH : ¬ (node (r.stateAt k) home).stopped = true := by rwa [← hE2Home]
                        simp only [hE2Home, hStpH, ↓reduceIte] at hDstUpd; rw [hE2Home, hDstUpd, ← hE2Home, ← h12]; exact hSt.1
                    · rw [hNodeSame e.1 (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm h12])]; exact hSt.1
                  cases st' with
                  | idle => rw [hSt'.1] at hPhW; cases hPhW
                  | sending _ => rw [hSt'.1] at hPhW; cases hPhW
                  | ready _ => rw [hSt'.1] at hPhW; cases hPhW
                  | reqInFlight _ => exact le_rfl
                  | respQueued _ => exact le_rfl
                  | respInFlight _ => exact Nat.zero_le _
                  | dropped => exact Nat.zero_le _
                | idle => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | sending _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | respQueued _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | respInFlight _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | ready _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | dropped => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
              · -- `i ≠ e.1`: `nodeCredit` unchanged
                rw [← nodeCredit_eq_stageCredit hSt, ← nodeCredit_eq_stageCredit hSt']
                have hPhI : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
                  by_cases hID : i = e.2
                  · subst hID; split_ifs at hDstUpd <;> simp [hDstUpd]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]
                have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) :=
                  hWireNe _ (fun h => hIS (congrArg Prod.fst h))
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  rw [← hE2Home]
                  split_ifs at hDstUpd
                  · rw [hDstUpd]
                  · rw [hDstUpd]; simp [Function.update_of_ne hIS]
                simp [nodeCredit, hPhI, hW1, hOutI]
            | resp seq out =>
              have hE1Home : e.1 = home := hClean.2 e seq out (by rw [hWireE]; exact List.mem_cons_self)
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hDH : e.2 = home
                · rw [← hDH]
                  by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                  · simp [hStp] at hDstUpd; simp [hDstUpd]
                  · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                      (try split_ifs at hDstUpd) <;> simp [hDstUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDH])]
              have hAnyW : (wire cfg' (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) =
                  (wire (r.stateAt k) (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) := by
                by_cases hEH : (i, home) = e
                · rw [hEH]
                  have hF := congrArg (fun l : List (HomeMsg Val) => l.any (fun m => match m with | .req _ _ => true | _ => false)) hWireE
                  simpa using hF.symm
                · rw [hWireNe _ hEH]
              by_cases hID : i = e.2
              · subst hID
                obtain ⟨st, hSt⟩ := hStage e.2
                have hEEq : (home, e.2) = e := Prod.ext hE1Home.symm rfl
                cases st with
                | respInFlight _ =>
                  have hOld := nodeCredit_eq_stageCredit hSt
                  rw [hOld]
                  by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                  · simp [hStp] at hDstUpd
                    simp [nodeCredit, hDstUpd, hAnyW, hOutI, ← hOld]
                  · simp [hStp, hSt.1] at hDstUpd
                    split_ifs at hDstUpd
                    · simp [nodeCredit, hDstUpd, stageCredit]
                    · simp [nodeCredit, hDstUpd, hAnyW, hOutI, ← hOld]
                | idle => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | sending _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | reqInFlight _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | respQueued _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | ready _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | dropped => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
              · have hSameI : node cfg' i = node (r.stateAt k) i :=
                  hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
                simp [nodeCredit, hSameI, hAnyW, hOutI]
          have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDelta i)
          dsimp only; omega
  have hN := hPot N
  omega

end DistributedAlgorithms.SharedMemoryVsNetworks.HomeNode
