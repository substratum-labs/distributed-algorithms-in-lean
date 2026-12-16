import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskPartition

/-!
# Chapter 18 — §18.3.3 Lamport Replicated State Machine (Totally Ordered Broadcast)

Formalizes Lamport's (1978) logical-clock Replicated State Machine (RSM) / totally ordered
broadcast over an asynchronous point-to-point FIFO network (`completeTopo n`):

1. **Executable IOA (`LamportRSM.endpoints`, `LamportRSM.network`, `LamportRSM.tasks`)**:
   - On client `.invoke i cmd`, process `i` increments its Lamport clock `c' = c + 1` and enqueues
     `.req ⟨c', i, cmd⟩` into `outbox dst` for every replica `dst : Fin n`.
   - On receiving `.req ent` from `src`, replica `i` advances `clock := max clock ent.ts + 1`,
     appends `ent` to `received`, updates `lastSeen src := max (lastSeen src) ent.ts`, and
     enqueues `.ack (max clock ent.ts + 1)` into `outbox dst` for every `dst : Fin n`.
   - On receiving `.ack t` from `src`, replica `i` advances `clock := max clock t + 1` and
     updates `lastSeen src := max (lastSeen src) t`.
   - Local `.internal i ()` applies the unique minimum unapplied entry `e ∈ received` under
     lexicographic `(ts, origin)` order once `e` is **stable**: `∀ p : Fin n, e.ts < lastSeen p`.
2. **Unconditional Safety**:
   - `rsm_fifo_monotone`: timestamps strictly increase along `wire (src, dst) ++ outbox_src dst`,
     stay strictly above `lastSeen_dst src`, and stay at most `clock_src`.
   - `rsm_entry_unique`: `(ts, origin)` globally determines `cmd` across the entire execution.
   - `rsm_stable_contains_all_earlier`: once `IsStable (node (r.stateAt k) i) e`, every entry `e'`
     minted at ANY step of `r` (past or future) with `e'.ts ≤ e.ts` is already in `received_i`.
   - `lamport_rsm_prefix_agreement`: at any steps `k1, k2` and any two replicas `i, j`, one
     applied log is a prefix of the other (`applied_i <+: applied_j ∨ applied_j <+: applied_i`),
     and every applied log is strictly sorted by `entryLt`.
   - `lamport_rsm_state_consistent`: `(node (r.stateAt k) i).smState = applyLog s0 (node (r.stateAt k) i).applied`.
3. **Weak-Fairness Liveness (`lamport_rsm_eventually_applies`)**:
   - Under `IsFairExecution (tasks s0 apply)`, every invoked command at any step `k0` is
     eventually applied by every replica `i : Fin n`.
-/

namespace DistributedAlgorithms.LogicalTime.LamportRSM

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint

/-- Complete directed topology on `Fin n` (including self-loops for uniform broadcast). -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source e := e.1
  target e := e.2

/-- A timestamped command entry `(ts, origin, cmd)`. -/
structure Entry (n : Nat) (Cmd : Type) where
  ts : Nat
  origin : Fin n
  cmd : Cmd
  deriving DecidableEq

/-- Strict lexicographic order on `(ts, origin)`. -/
def entryLt {n : Nat} {Cmd : Type} (a b : Entry n Cmd) : Prop :=
  a.ts < b.ts ∨ (a.ts = b.ts ∧ a.origin.1 < b.origin.1)

instance {n : Nat} {Cmd : Type} : DecidableRel (@entryLt n Cmd) :=
  fun a b => inferInstanceAs (Decidable (a.ts < b.ts ∨ (a.ts = b.ts ∧ a.origin.1 < b.origin.1)))

lemma entryLt_irrefl {n : Nat} {Cmd : Type} (a : Entry n Cmd) : ¬ entryLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

lemma entryLt_trans {n : Nat} {Cmd : Type} {a b c : Entry n Cmd}
    (h1 : entryLt a b) (h2 : entryLt b c) : entryLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

lemma entryLt_asymm {n : Nat} {Cmd : Type} {a b : Entry n Cmd}
    (h1 : entryLt a b) (h2 : entryLt b a) : False :=
  entryLt_irrefl a (entryLt_trans h1 h2)

lemma entryLt_trichotomy {n : Nat} {Cmd : Type} (a b : Entry n Cmd) :
    entryLt a b ∨ (a.ts = b.ts ∧ a.origin = b.origin) ∨ entryLt b a := by
  rcases Nat.lt_trichotomy a.ts b.ts with h1 | hEq | h2
  · exact Or.inl (Or.inl h1)
  · rcases Nat.lt_trichotomy a.origin.1 b.origin.1 with o1 | oEq | o2
    · exact Or.inl (Or.inr ⟨hEq, o1⟩)
    · exact Or.inr (Or.inl ⟨hEq, Fin.ext oEq⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hEq.symm, o2⟩))
  · exact Or.inr (Or.inr (Or.inl h2))

lemma entryLt_ts_le {n : Nat} {Cmd : Type} {a b : Entry n Cmd} (h : entryLt a b) : a.ts ≤ b.ts := by
  rcases h with h | ⟨h, _⟩ <;> omega

/-- Messages exchanged by Lamport RSM replicas. -/
inductive RSMMsg (n : Nat) (Cmd : Type) where
  | req (entry : Entry n Cmd)
  | ack (ts : Nat)
  deriving DecidableEq

instance {n : Nat} {Cmd : Type} : Nonempty (RSMMsg n Cmd) := ⟨.ack 0⟩

def RSMMsg.ts {n : Nat} {Cmd : Type} : RSMMsg n Cmd → Nat
  | .req e => e.ts
  | .ack t => t

abbrev RSMAct (n : Nat) (Cmd : Type) :=
  PointToPoint.Action (Fin n) (Fin n × Fin n) (RSMMsg n Cmd) Cmd Unit Unit

/-- Apply a log of entries sequentially starting from `s0`. -/
def applyLog {n : Nat} {SMState Cmd : Type} (s0 : SMState) (apply : SMState → Cmd → SMState) :
    List (Entry n Cmd) → SMState
  | [] => s0
  | e :: rest => applyLog (apply s0 e.cmd) apply rest

lemma applyLog_append {n : Nat} {SMState Cmd : Type} (s0 : SMState) (apply : SMState → Cmd → SMState)
    (l₁ l₂ : List (Entry n Cmd)) :
    applyLog s0 apply (l₁ ++ l₂) = applyLog (applyLog s0 apply l₁) apply l₂ := by
  induction l₁ generalizing s0 with
  | nil => rfl
  | cons a l ih => exact ih (apply s0 a.cmd)

/-- Per-replica state of the Lamport Replicated State Machine. -/
structure NodeState (n : Nat) (SMState Cmd : Type) where
  clock : Nat
  outbox : Fin n → List (RSMMsg n Cmd)
  received : List (Entry n Cmd)
  lastSeen : Fin n → Nat
  applied : List (Entry n Cmd)
  smState : SMState

def initState {n : Nat} {SMState Cmd : Type} (s0 : SMState) : NodeState n SMState Cmd where
  clock := 0
  outbox := fun _ => []
  received := []
  lastSeen := fun _ => 0
  applied := []
  smState := s0

/-- Stability predicate: `e` is stable at `s` when every peer `p` has already been heard from at
some timestamp strictly greater than `e.ts`. -/
def IsStable {n : Nat} {SMState Cmd : Type} (s : NodeState n SMState Cmd) (e : Entry n Cmd) : Prop :=
  ∀ p : Fin n, e.ts < s.lastSeen p

/-- Minimum unapplied predicate: `e` is in `s.received`, not yet in `s.applied`, and precedes every
other unapplied entry in `s.received`. -/
def IsMinUnapplied {n : Nat} {SMState Cmd : Type} (s : NodeState n SMState Cmd) (e : Entry n Cmd) : Prop :=
  e ∈ s.received ∧ e ∉ s.applied ∧
  ∀ e' ∈ s.received, e' ∉ s.applied → e' ≠ e → entryLt e e'

/-- Lamport RSM endpoint automaton at replica `i : Fin n`. -/
def nodeAutomaton {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    (s0 : SMState) (apply : SMState → Cmd → SMState) (i : Fin n) :
    Automaton (NodeState n SMState Cmd) (RSMAct n Cmd) where
  role a := PointToPoint.role (completeTopo n) (.inl i) a
  initial s := s = initState s0
  initialized := ⟨initState s0, rfl⟩
  step s a s' :=
    match a with
    | .invoke j cmd =>
      j = i ∧
      let c' := s.clock + 1
      let e : Entry n Cmd := ⟨c', i, cmd⟩
      s' = { s with
        clock := c'
        outbox := fun dst => s.outbox dst ++ [.req e] }
    | .respond _ _ => False
    | .stop j => j = i ∧ s' = s
    | .internal j () =>
      j = i ∧ ∃ e, IsStable s e ∧ IsMinUnapplied s e ∧
      s' = { s with
        applied := s.applied ++ [e]
        smState := apply s.smState e.cmd }
    | .send e m =>
      e.1 = i ∧ ∃ rest, s.outbox e.2 = m :: rest ∧
      s' = { s with outbox := Function.update s.outbox e.2 rest }
    | .receive e m =>
      e.2 = i ∧
      match m with
      | .req ent =>
        let c' := max s.clock ent.ts + 1
        s' = { s with
          clock := c'
          outbox := fun dst => s.outbox dst ++ [.ack c']
          received := s.received ++ [ent]
          lastSeen := Function.update s.lastSeen e.1 (max (s.lastSeen e.1) ent.ts) }
      | .ack t =>
        let c' := max s.clock t + 1
        s' = { s with
          clock := c'
          lastSeen := Function.update s.lastSeen e.1 (max (s.lastSeen e.1) t) }
  step_labeled := by
    intro s a s' hSt
    cases a with
    | invoke j cmd => simp [role, PointToPoint.control, listener, hSt.1]
    | respond _ _ => cases hSt
    | stop j => simp [role, PointToPoint.control, listener, hSt.1]
    | internal j d => cases d; simp [role, PointToPoint.control, hSt.1]
    | send e m => simp [role, PointToPoint.control, completeTopo, hSt.1]
    | receive e m => simp [role, PointToPoint.control, listener, completeTopo, hSt.1]
  input_enabled s a hRole := by
    cases a with
    | invoke j cmd =>
      have hj : j = i := by simp [role, PointToPoint.control, listener] at hRole; exact hRole
      exact ⟨_, hj, rfl⟩
    | stop j =>
      have hj : j = i := by simp [role, PointToPoint.control, listener] at hRole; exact hRole
      exact ⟨s, hj, rfl⟩
    | receive e m =>
      have hj : e.2 = i := by simp [role, PointToPoint.control, listener, completeTopo] at hRole; exact hRole
      cases m with
      | req ent => exact ⟨_, hj, rfl⟩
      | ack t => exact ⟨_, hj, rfl⟩
    | respond j y => by_cases h : j = i <;> simp [role, PointToPoint.control, listener, h] at hRole
    | internal j d => by_cases h : j = i <;> simp [role, PointToPoint.control, listener, h] at hRole
    | send e m => by_cases h : e.1 = i <;> simp [role, PointToPoint.control, listener, completeTopo, h] at hRole

def endpoints {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    (s0 : SMState) (apply : SMState → Cmd → SMState) :
    Endpoints (completeTopo n) (fun _ => NodeState n SMState Cmd) (RSMMsg n Cmd) Cmd Unit Unit where
  process := nodeAutomaton s0 apply
  interface _ _ := rfl

noncomputable def network {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    (s0 : SMState) (apply : SMState → Cmd → SMState) :=
  PointToPoint.network (endpoints (n := n) s0 apply)

abbrev RSMConfig (n : Nat) (SMState Cmd : Type) :=
  (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ : Fin n => NodeState n SMState Cmd) (RSMMsg n Cmd) c

def node {n : Nat} {SMState Cmd : Type} (cfg : RSMConfig n SMState Cmd) (i : Fin n) : NodeState n SMState Cmd :=
  cfg (.inl i)

def wire {n : Nat} {SMState Cmd : Type} (cfg : RSMConfig n SMState Cmd) (e : Fin n × Fin n) : List (RSMMsg n Cmd) :=
  cfg (.inr e)

/-! ## §1. Task Partition (`LamportRSM.tasks`) & Step Helpers -/

def nodeTaskPartition {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    (s0 : SMState) (apply : SMState → Cmd → SMState) (i : Fin n) :
    TaskPartition (nodeAutomaton (n := n) s0 apply i) where
  Task := Option (Fin n) ⊕ Unit
  member t a :=
    match t, a with
    | .inl (some dst), .send e _ => e.1 = i ∧ e.2 = dst
    | .inl none, .internal j () => j = i
    | .inr (), .respond j () => j = i
    | _, _ => False
  nonempty t := by
    cases t with
    | inl o =>
      cases o with
      | some dst => exact ⟨.send (i, dst) (.ack 0), rfl, rfl⟩
      | none => exact ⟨.internal i (), rfl⟩
    | inr u => cases u; exact ⟨.respond i (), rfl⟩
  covers a := by
    constructor
    · intro hLoc
      cases a with
      | send e _ =>
        have hSrc : e.1 = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, role, PointToPoint.control, listener, completeTopo] at h
          · exact h
          · split_ifs at h
        exact ⟨.inl (some e.2), hSrc, rfl⟩
      | internal j u =>
        cases u
        have hj : j = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, role, PointToPoint.control, listener] at h
          · split_ifs at h
          · exact h
        exact ⟨.inl none, hj⟩
      | respond j u =>
        cases u
        have hj : j = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, role, PointToPoint.control, listener] at h
          · exact h
          · split_ifs at h
        exact ⟨.inr (), hj⟩
      | invoke _ _ | stop _ | receive _ _ =>
        rcases hLoc with h | h <;>
          (simp [nodeAutomaton, role, PointToPoint.control, listener, completeTopo] at h; split_ifs at h)
    · rintro ⟨t, ht⟩
      cases t with
      | inl o =>
        cases o with
        | some dst =>
          cases a with
          | send e _ => simp [LocallyControlled, nodeAutomaton, role, PointToPoint.control, completeTopo, ht.1]
          | _ => cases ht
        | none =>
          cases a with
          | internal j u => cases u; simp [LocallyControlled, nodeAutomaton, role, PointToPoint.control, ht]
          | _ => cases ht
      | inr u =>
        cases u
        cases a with
        | respond j u => cases u; simp [LocallyControlled, nodeAutomaton, role, PointToPoint.control, ht]
        | _ => cases ht
  disjoint := by
    intro t1 t2 a h1 h2
    rcases t1 with (o1 | u1) <;> rcases t2 with (o2 | u2)
    · cases o1 with
      | some d1 =>
        cases o2 with
        | some d2 =>
          cases a with
          | send e _ =>
            simp only at h1 h2
            rw [← h1.2, h2.2]
          | _ => cases h1
        | none => cases a <;> first | exact False.elim h1 | exact False.elim h2
      | none =>
        cases o2 with
        | some d2 => cases a <;> first | exact False.elim h1 | exact False.elim h2
        | none => rfl
    · cases o1 with
      | some d1 => cases a <;> first | exact False.elim h1 | exact False.elim h2
      | none => cases a <;> first | exact False.elim h1 | exact False.elim h2
    · cases o2 with
      | some d2 => cases a <;> first | exact False.elim h1 | exact False.elim h2
      | none => cases a <;> first | exact False.elim h1 | exact False.elim h2
    · cases u1; cases u2; rfl

noncomputable def tasks {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    (s0 : SMState) (apply : SMState → Cmd → SMState) :=
  PointToPoint.tasks (endpoints (n := n) s0 apply) (nodeTaskPartition s0 apply)

private lemma node_step_of_exec {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k : Nat} {a : RSMAct n Cmd} {cfg' : RSMConfig n SMState Cmd}
    (hEv : r.events.get? k = some (a, cfg')) (i : Fin n) :
    (PointToPoint.role (completeTopo n) (.inl i) a = .absent ∧ node cfg' i = node (r.stateAt k) i) ∨
    (PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent ∧
      (nodeAutomaton s0 apply i).step (node (r.stateAt k) i) a (node cfg' i)) := by
  have hStep := (hExec.2 k a cfg' hEv).2 (.inl i)
  by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
  · left; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hStep
    exact hStep
  · right; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hStep
    exact hStep

private lemma wire_send_of_exec {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k : Nat} {e : Fin n × Fin n} {m : RSMMsg n Cmd} {cfg' : RSMConfig n SMState Cmd}
    (hEv : r.events.get? k = some (.send e m, cfg')) :
    wire cfg' e = wire (r.stateAt k) e ++ [m] := by
  have hStep := (hExec.2 k _ cfg' hEv).2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
  rcases hStep with ⟨⟨p, m'⟩, hEq, hSt⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  simpa [wire] using hSt

private lemma wire_recv_of_exec {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k : Nat} {e : Fin n × Fin n} {m : RSMMsg n Cmd} {cfg' : RSMConfig n SMState Cmd}
    (hEv : r.events.get? k = some (.receive e m, cfg')) :
    wire (r.stateAt k) e = m :: wire cfg' e := by
  have hStep := (hExec.2 k _ cfg' hEv).2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
  rcases hStep with ⟨⟨p, m'⟩, hEq, hSt⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  simpa [wire] using hSt

private lemma wire_unchanged_of_exec {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k : Nat} {a : RSMAct n Cmd} {cfg' : RSMConfig n SMState Cmd}
    (hEv : r.events.get? k = some (a, cfg')) {e : Fin n × Fin n}
    (hNotSend : ∀ m, a ≠ .send e m) (hNotRecv : ∀ m, a ≠ .receive e m) :
    wire cfg' e = wire (r.stateAt k) e := by
  have hStep := (hExec.2 k a cfg' hEv).2 (.inr e)
  have hAbs : (family (endpoints s0 apply) (.inr e)).role a = .absent := by
    cases a with
    | send d m =>
      have hne : d ≠ e := fun h => hNotSend m (by subst h; rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | receive d m =>
      have hne : d ≠ e := fun h => hNotRecv m (by subst h; rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | _ => simp [family, fifo, LabeledFIFO.channel, port]
  simp only [Participates, hAbs, ↓reduceIte] at hStep
  exact hStep

/-! ## §2. Safety Invariants & Total-Order Prefix Agreement -/

/-- Entry `e` is minted at step `k` of `r` via `.invoke e.origin e.cmd`. -/
def MintedAt {n : Nat} {SMState Cmd : Type}
    (r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)) (k : Nat) (e : Entry n Cmd) : Prop :=
  ∃ cfg', r.events.get? k = some (.invoke e.origin e.cmd, cfg') ∧
    e.ts = (node (r.stateAt k) e.origin).clock + 1

/-- Clock monotonicity: clocks never decrease, and strictly increase on `.invoke`. -/
lemma rsm_clock_monotone {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (i : Fin n) :
    ∀ k : Nat, (node (r.stateAt k) i).clock ≤ (node (r.stateAt (k + 1)) i).clock := by
  intro k
  cases hEv : r.events.get? k with
  | none => simp [Path.stateAt, hEv]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · rw [hEq]
    · cases a with
      | invoke _ _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact Nat.le_succ _
      | respond _ _ => cases hSt
      | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]
      | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]
      | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases m <;> (rw [hU]; dsimp only; exact Nat.le_succ_of_le (le_max_left _ _))

lemma rsm_clock_le_of_le {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (i : Fin n) {a b : Nat} (hab : a ≤ b) :
    (node (r.stateAt a) i).clock ≤ (node (r.stateAt b) i).clock := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (rsm_clock_monotone hExec i m)

/-- `lastSeen` monotonicity: `(node (r.stateAt k) i).lastSeen p` never decreases. -/
lemma rsm_lastSeen_monotone {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (i p : Fin n) {a b : Nat} (hab : a ≤ b) :
    (node (r.stateAt a) i).lastSeen p ≤ (node (r.stateAt b) i).lastSeen p := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine le_trans ih ?_
    cases hEv : r.events.get? m with
    | none => simp [Path.stateAt, hEv]
    | some pair =>
      rcases pair with ⟨act, cfg'⟩
      simp only [Path.stateAt, hEv]
      rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
      · rw [hEq]
      · cases act with
        | invoke _ _ => obtain ⟨_, hU⟩ := hSt; rw [hU]
        | respond _ _ => cases hSt
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]
        | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]
        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]
        | receive e m =>
          obtain ⟨_, hU⟩ := hSt
          cases m with
          | req ent =>
            rw [hU]; dsimp only
            by_cases hp : p = e.1
            · subst hp; rw [Function.update_self]; exact le_max_left _ _
            · rw [Function.update_of_ne hp]
          | ack t =>
            rw [hU]; dsimp only
            by_cases hp : p = e.1
            · subst hp; rw [Function.update_self]; exact le_max_left _ _
            · rw [Function.update_of_ne hp]

/-- `received` grows monotonically along any execution. -/
lemma rsm_received_monotone {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (i : Fin n) {a b : Nat} (hab : a ≤ b)
    {e : Entry n Cmd} (he : e ∈ (node (r.stateAt a) i).received) :
    e ∈ (node (r.stateAt b) i).received := by
  induction b, hab using Nat.le_induction with
  | base => exact he
  | succ m _ ih =>
    cases hEv : r.events.get? m with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨act, cfg'⟩
      simp only [Path.stateAt, hEv]
      rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
      · rw [hEq]; exact ih
      · cases act with
        | invoke _ _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
        | respond _ _ => cases hSt
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
        | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]; exact ih
        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ih
        | receive _ m =>
          obtain ⟨_, hU⟩ := hSt
          cases m
          · rw [hU]; exact List.mem_append_left _ ih
          · rw [hU]; exact ih

/-- **Global Entry Uniqueness**: `(ts, origin)` uniquely determines the minting step and command! -/
theorem rsm_entry_unique {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k1 k2 : Nat} {e1 e2 : Entry n Cmd}
    (h1 : MintedAt r k1 e1) (h2 : MintedAt r k2 e2)
    (hTs : e1.ts = e2.ts) (hOrg : e1.origin = e2.origin) :
    k1 = k2 ∧ e1 = e2 := by
  have hStepClk : ∀ k e, MintedAt r k e → (node (r.stateAt (k + 1)) e.origin).clock = e.ts := by
    intro k e ⟨cfg', hEv, hEts⟩
    rcases node_step_of_exec hExec hEv e.origin with ⟨hAbs, _⟩ | ⟨_, hSt⟩
    · simp [role, PointToPoint.control, listener] at hAbs
    · obtain ⟨_, hU⟩ := hSt
      simp only [Path.stateAt, hEv]; rw [hU]; exact hEts.symm
  have hkEq : k1 = k2 := by
    by_contra hNe
    rcases Nat.lt_or_gt_of_ne hNe with hlt | hgt
    · have hLe := rsm_clock_le_of_le hExec e1.origin (Nat.succ_le_of_lt hlt)
      rw [hStepClk k1 e1 h1, hOrg] at hLe
      obtain ⟨_, _, h2ts⟩ := h2
      omega
    · have hLe := rsm_clock_le_of_le hExec e2.origin (Nat.succ_le_of_lt hgt)
      rw [hStepClk k2 e2 h2, ← hOrg] at hLe
      obtain ⟨_, _, h1ts⟩ := h1
      omega
  subst hkEq
  rcases h1 with ⟨cfg1, hEv1, _⟩
  rcases h2 with ⟨cfg2, hEv2, _⟩
  rw [hEv1] at hEv2
  injection hEv2 with hPair
  have hActEq := congrArg Prod.fst hPair
  injection hActEq with _ hCmdEq
  cases e1; cases e2; simp_all

/-- **Core FIFO Timestamp Monotonicity & Channel Bound Invariant**:
At every step `k` and every directed channel `(src, dst)`:
1. `lastSeen_dst src ≤ clock_src`,
2. Every message `m ∈ wire (src, dst) ++ outbox_src dst` has `lastSeen_dst src < m.ts ∧ m.ts ≤ clock_src`,
3. `wire (src, dst) ++ outbox_src dst` has strictly increasing timestamps (`Pairwise (fun m1 m2 => m1.ts < m2.ts)`). -/
def FIFOMonotoneInv {n : Nat} {SMState Cmd : Type} (cfg : RSMConfig n SMState Cmd) : Prop :=
  ∀ src dst : Fin n,
    (node cfg dst).lastSeen src ≤ (node cfg src).clock ∧
    (∀ m ∈ wire cfg (src, dst) ++ (node cfg src).outbox dst,
      (node cfg dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg src).clock) ∧
    (wire cfg (src, dst) ++ (node cfg src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts)

theorem rsm_fifo_monotone {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (k : Nat) :
    FIFOMonotoneInv (r.stateAt k) := by
  induction k with
  | zero =>
    intro src dst
    have hS : node (r.stateAt 0) src = initState s0 := hExec.1 (.inl src)
    have hD : node (r.stateAt 0) dst = initState s0 := hExec.1 (.inl dst)
    have hW : wire (r.stateAt 0) (src, dst) = [] := hExec.1 (.inr (src, dst))
    simp [hS, hD, hW, initState]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      intro src dst
      obtain ⟨hLSLe, hMem, hPW⟩ := ih src dst
      have hAppendNew : ∀ (mNew : RSMMsg n Cmd),
          (node (r.stateAt k) src).clock < mNew.ts →
          (node cfg' src).clock = mNew.ts →
          (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src →
          wire cfg' (src, dst) ++ (node cfg' src).outbox dst =
            (wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst) ++ [mNew] →
          (node cfg' dst).lastSeen src ≤ (node cfg' src).clock ∧
          (∀ m ∈ wire cfg' (src, dst) ++ (node cfg' src).outbox dst,
            (node cfg' dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg' src).clock) ∧
          (wire cfg' (src, dst) ++ (node cfg' src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
        intro mNew hGt hClk hLS hEq
        refine ⟨by omega, ?_, ?_⟩
        · intro m hm
          rw [hEq, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hM := hMem m hm; omega
          · omega
        · rw [hEq, List.pairwise_append]
          refine ⟨hPW, List.pairwise_singleton _ _, ?_⟩
          intro m1 hm1 m2 hm2
          rw [List.mem_singleton.mp hm2]
          exact Nat.lt_of_le_of_lt (hMem m1 hm1).2 hGt
      have hSameQueue : (node (r.stateAt k) src).clock ≤ (node cfg' src).clock →
          (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src →
          wire cfg' (src, dst) ++ (node cfg' src).outbox dst =
            wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst →
          (node cfg' dst).lastSeen src ≤ (node cfg' src).clock ∧
          (∀ m ∈ wire cfg' (src, dst) ++ (node cfg' src).outbox dst,
            (node cfg' dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg' src).clock) ∧
          (wire cfg' (src, dst) ++ (node cfg' src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
        intro hClk hLS hEq
        refine ⟨by omega, ?_, by rw [hEq]; exact hPW⟩
        intro m hm; rw [hEq] at hm; have hM := hMem m hm; omega
      cases a with
      | invoke u cmd =>
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]
          · obtain ⟨_, hU⟩ := hSt; rw [hU]
        by_cases hu : u = src
        · subst hu
          rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [role, PointToPoint.control, listener] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            apply hAppendNew (.req ⟨(node (r.stateAt k) u).clock + 1, u, cmd⟩)
            · exact Nat.lt_succ_self _
            · rw [hU]; rfl
            · exact hLS
            · rw [hW, hU]; simp [List.append_assoc]
        · rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · exact hSameQueue (by rw [hEq]) hLS (by rw [hW, hEq])
          · obtain ⟨hEqU, _⟩ := hSt; exact absurd hEqU hu
      | respond u _ =>
        exfalso
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [role, PointToPoint.control] at hAbs
        · cases hSt
      | stop _ =>
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hEqS : node cfg' src = node (r.stateAt k) src := by
          rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        have hEqD : node cfg' dst = node (r.stateAt k) dst := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        exact hSameQueue (by rw [hEqS]) (by rw [hEqD]) (by rw [hW, hEqS])
      | internal _ u =>
        cases u
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hS : (node cfg' src).clock = (node (r.stateAt k) src).clock ∧
            (node cfg' src).outbox dst = (node (r.stateAt k) src).outbox dst := by
          rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl⟩
        have hD : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        exact hSameQueue (by rw [hS.1]) hD (by rw [hW, hS.2])
      | send e m =>
        have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        by_cases he : e = (src, dst)
        · subst he
          have hW := wire_send_of_exec hExec hEv
          rcases node_step_of_exec hExec hEv src with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
          · simp [role, PointToPoint.control, completeTopo] at hAbs
          · apply hSameQueue (by rw [hU]) hLS
            rw [hW, hU]; dsimp only; rw [Function.update_self, hOB]; simp [List.append_assoc]
        · have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => he (by injection h)) (fun _ h => by cases h)
          have hS : (node cfg' src).clock = (node (r.stateAt k) src).clock ∧
              (node cfg' src).outbox dst = (node (r.stateAt k) src).outbox dst := by
            rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hSrc, rest, _, hU⟩
            · rw [hEq]; exact ⟨rfl, rfl⟩
            · have hNeDst : e.2 ≠ dst := fun h2 => he (Prod.ext hSrc h2)
              rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hNeDst)]; exact ⟨rfl, rfl⟩
          exact hSameQueue (by rw [hS.1]) hLS (by rw [hW, hS.2])
      | receive e m =>
        by_cases he : e = (src, dst)
        · subst he
          -- `dst` receives `m` from `src`! Notice `src` might equal `dst` (self-loop)!
          have hW := wire_recv_of_exec hExec hEv
          rcases node_step_of_exec hExec hEv dst with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
          · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
          · -- `m` was at the head of `wire (src, dst) ++ outbox_src dst`!
            have hHeadMem : m ∈ wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst := by
              rw [hW]; exact List.mem_cons_self
            have hM := hMem m hHeadMem
            have hTailPW : (wire cfg' (src, dst) ++ (node (r.stateAt k) src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
              rw [hW, List.cons_append, List.pairwise_cons] at hPW; exact hPW.2
            have hTailGt : ∀ x ∈ wire cfg' (src, dst) ++ (node (r.stateAt k) src).outbox dst, m.ts < x.ts := by
              rw [hW, List.cons_append, List.pairwise_cons] at hPW; exact hPW.1
            have hNewLS : (node cfg' dst).lastSeen src = m.ts := by
              cases m <;> (rw [hU]; dsimp only; rw [Function.update_self]; exact max_eq_right (Nat.le_of_lt hM.1))
            by_cases hSD : src = dst
            · subst hSD
              cases m with
              | req ent =>
                dsimp only [RSMMsg.ts] at hM
                rw [hU]
                refine ⟨?_, ?_, ?_⟩
                · dsimp only; rw [Function.update_self, max_eq_right (Nat.le_of_lt hM.1)]; omega
                · intro x hx
                  dsimp only at hx ⊢
                  rw [Function.update_self, max_eq_right (Nat.le_of_lt hM.1)]
                  rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · have hGtM := hTailGt x hx
                    have hLeC := (hMem x (by rw [hW]; exact List.mem_cons_of_mem _ hx)).2
                    exact ⟨hGtM, Nat.le_succ_of_le (le_trans hLeC (le_max_left _ _))⟩
                  · exact ⟨Nat.lt_succ_of_le (le_max_right _ _), le_rfl⟩
                · dsimp only; rw [← List.append_assoc, List.pairwise_append]
                  refine ⟨hTailPW, List.pairwise_singleton _ _, ?_⟩
                  intro m1 hm1 m2 hm2
                  rw [List.mem_singleton.mp hm2]
                  have hLeC := (hMem m1 (by rw [hW]; exact List.mem_cons_of_mem _ hm1)).2
                  exact Nat.lt_succ_of_le (le_trans hLeC (le_max_left _ _))
              | ack t =>
                dsimp only [RSMMsg.ts] at hM
                rw [hU]
                refine ⟨?_, ?_, hTailPW⟩
                · dsimp only; rw [Function.update_self, max_eq_right (Nat.le_of_lt hM.1)]; omega
                · intro x hx
                  dsimp only
                  rw [Function.update_self, max_eq_right (Nat.le_of_lt hM.1)]
                  have hGtM := hTailGt x hx
                  have hLeC := (hMem x (by rw [hW]; exact List.mem_cons_of_mem _ hx)).2
                  exact ⟨hGtM, Nat.le_succ_of_le (le_trans hLeC (le_max_left _ _))⟩
            · -- `src ≠ dst`, so `node cfg' src = node (r.stateAt k) src`!
              have hEqS : node cfg' src = node (r.stateAt k) src := by
                rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hDstEq, _⟩
                · exact hEq
                · exact absurd hDstEq.symm hSD
              rw [hEqS, hNewLS]
              refine ⟨hM.2, ?_, hTailPW⟩
              intro x hx
              exact ⟨hTailGt x hx, (hMem x (by rw [hW]; exact List.mem_cons_of_mem _ hx)).2⟩
        · -- `e ≠ (src, dst)`: wire `(src, dst)` unchanged!
          have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => he (by injection h))
          have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
            rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, hDstEq, hU⟩
            · rw [hEq]
            · have hNeSrc : e.1 ≠ src := fun h1 => he (Prod.ext h1 hDstEq)
              cases m <;> (rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hNeSrc)])
          by_cases hE2 : e.2 = src
          · rcases node_step_of_exec hExec hEv src with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
            · simp [role, PointToPoint.control, listener, completeTopo, hE2] at hAbs
            · cases m with
              | req ent =>
                apply hAppendNew (.ack (max (node (r.stateAt k) src).clock ent.ts + 1))
                · exact Nat.lt_succ_of_le (le_max_left _ _)
                · rw [hU]; rfl
                · exact hLS
                · rw [hW, hU]; simp [List.append_assoc]
              | ack t =>
                exact hSameQueue (by rw [hU]; exact Nat.le_succ_of_le (le_max_left _ _)) hLS (by rw [hW, hU])
          · have hEqS : node cfg' src = node (r.stateAt k) src := by
              rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hDstEq, _⟩
              · exact hEq
              · exact absurd hDstEq hE2
            exact hSameQueue (by rw [hEqS]) hLS (by rw [hW, hEqS])

/-- **Broadcast Completeness & Origin Provenance Invariant**:
At every step `k`:
1. Every entry `e` minted at some `k0 < k` is either in `e.origin`'s `outbox dst`, on `wire (e.origin, dst)`,
   or already in `dst.received` (for EVERY `dst : Fin n`).
2. Every `.req e` in any `outbox_src dst` or `wire (src, dst)` has `e.origin = src` and was minted at some `k0 < k`.
3. Every `e ∈ dst.received` was minted at some `k0 < k`. -/
def BroadcastInv {n : Nat} {SMState Cmd : Type}
    (r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)) (k : Nat) : Prop :=
  (∀ k0 < k, ∀ e, MintedAt r k0 e → ∀ dst : Fin n,
    .req e ∈ (node (r.stateAt k) e.origin).outbox dst ∨
    .req e ∈ wire (r.stateAt k) (e.origin, dst) ∨
    e ∈ (node (r.stateAt k) dst).received) ∧
  (∀ src dst e, .req e ∈ (node (r.stateAt k) src).outbox dst ∨ .req e ∈ wire (r.stateAt k) (src, dst) →
    e.origin = src ∧ ∃ k0 < k, MintedAt r k0 e) ∧
  (∀ dst e, e ∈ (node (r.stateAt k) dst).received → ∃ k0 < k, MintedAt r k0 e)

theorem rsm_broadcast_invariant {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (k : Nat) :
    BroadcastInv r k := by
  induction k with
  | zero =>
    refine ⟨fun _ hk => by omega, ?_, ?_⟩
    · intro src dst e h
      have hS : node (r.stateAt 0) src = initState s0 := hExec.1 (.inl src)
      have hW : wire (r.stateAt 0) (src, dst) = [] := hExec.1 (.inr (src, dst))
      simp [hS, hW, initState] at h
    · intro dst e h
      have hD : node (r.stateAt 0) dst = initState s0 := hExec.1 (.inl dst)
      simp [hD, initState] at h
  | succ k ih =>
    obtain ⟨ihB, ihO, ihR⟩ := ih
    cases hEv : r.events.get? k with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro k0 hk0 e hM dst
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
        · simpa [Path.stateAt, hEv] using ihB k0 hlt e hM dst
        · rcases hM with ⟨_, hEv', _⟩; rw [hEv] at hEv'; cases hEv'
      · intro src dst e h
        simp only [Path.stateAt, hEv] at h
        obtain ⟨hOrg, k0, hk0, hM⟩ := ihO src dst e h
        exact ⟨hOrg, k0, Nat.lt_succ_of_lt hk0, hM⟩
      · intro dst e h
        simp only [Path.stateAt, hEv] at h
        obtain ⟨k0, hk0, hM⟩ := ihR dst e h
        exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      dsimp only [BroadcastInv]
      simp only [Path.stateAt, hEv]
      have hLiftOld : ∀ (src dst : Fin n) (e : Entry n Cmd),
          (.req e ∈ (node (r.stateAt k) src).outbox dst ∨ .req e ∈ wire (r.stateAt k) (src, dst)) →
          e.origin = src ∧ ∃ k0 < k + 1, MintedAt r k0 e := by
        intro src dst e h
        obtain ⟨hOrg, k0, hk0, hM⟩ := ihO src dst e h
        exact ⟨hOrg, k0, Nat.lt_succ_of_lt hk0, hM⟩
      cases a with
      | invoke u cmd =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := by
            intro v hv
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          refine ⟨?_, ?_, ?_⟩
          · intro k0 hk0 e hM dst
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
            · rcases ihB k0 hlt e hM dst with h1 | h2 | h3
              · left
                by_cases hEu : e.origin = u
                · rw [hEu, hU]; exact List.mem_append_left _ (hEu ▸ h1)
                · rw [hOther _ hEu]; exact h1
              · right; left; rw [hW]; exact h2
              · right; right
                by_cases hDu : dst = u
                · rw [hDu, hU]; exact hDu ▸ h3
                · rw [hOther _ hDu]; exact h3
            · rcases hM with ⟨cfg1, hEv1, hEts⟩
              rw [hEv] at hEv1; injection hEv1 with hP
              have hAct := congrArg Prod.fst hP; injection hAct with hOrigEq hCmdEq
              left
              have hEeq : e = ⟨(node (r.stateAt k0) u).clock + 1, u, cmd⟩ := by
                cases e; simp_all
              rw [hEeq, hU]; exact List.mem_append_right _ List.mem_cons_self
          · intro src dst e h
            rw [hW] at h
            rcases h with hOB | hWr
            · by_cases hSu : src = u
              · subst hSu; rw [hU] at hOB
                simp only [List.mem_append, List.mem_singleton] at hOB
                rcases hOB with hOld | hNew
                · exact hLiftOld src dst e (Or.inl hOld)
                · injection hNew with hEqE; subst hEqE
                  exact ⟨rfl, k, Nat.lt_succ_self k, cfg', hEv, rfl⟩
              · rw [hOther _ hSu] at hOB; exact hLiftOld src dst e (Or.inl hOB)
            · exact hLiftOld src dst e (Or.inr hWr)
          · intro dst e h
            have hOld : e ∈ (node (r.stateAt k) dst).received := by
              by_cases hDu : dst = u
              · subst hDu; rw [hU] at h; exact h
              · rw [hOther _ hDu] at h; exact h
            obtain ⟨k0, hk0, hM⟩ := ihR dst e hOld
            exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
      | respond u _ =>
        exfalso
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [role, PointToPoint.control] at hAbs
        · cases hSt
      | stop _ =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        refine ⟨fun k0 hk0 e hM dst => ?_, fun src dst e h => ?_, fun dst e h => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
          · simpa [hN, hW] using ihB k0 hlt e hM dst
          · rcases hM with ⟨_, hEv', _⟩; rw [hEv] at hEv'; cases hEv'
        · rw [hN, hW] at h; exact hLiftOld src dst e h
        · rw [hN] at h; obtain ⟨k0, hk0, hM⟩ := ihR dst e h; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
      | internal _ u =>
        cases u
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hOB : ∀ v dst, (node cfg' v).outbox dst = (node (r.stateAt k) v).outbox dst := fun v dst => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        have hRec : ∀ v, (node cfg' v).received = (node (r.stateAt k) v).received := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        refine ⟨fun k0 hk0 e hM dst => ?_, fun src dst e h => ?_, fun dst e h => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
          · simpa [hOB, hW, hRec] using ihB k0 hlt e hM dst
          · rcases hM with ⟨_, hEv', _⟩; rw [hEv] at hEv'; cases hEv'
        · rw [hOB, hW] at h; exact hLiftOld src dst e h
        · rw [hRec] at h; obtain ⟨k0, hk0, hM⟩ := ihR dst e h; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
      | send e m =>
        have hRec : ∀ v, (node cfg' v).received = (node (r.stateAt k) v).received := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        rcases node_step_of_exec hExec hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hW := wire_send_of_exec hExec hEv
          have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hSrc, _⟩
            · exact hEq
            · exact absurd hSrc.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          refine ⟨?_, ?_, ?_⟩
          · intro k0 hk0 ent hM dst
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
            · rcases ihB k0 hlt ent hM dst with h1 | h2 | h3
              · by_cases hEq : (ent.origin, dst) = e
                · have h1' : ent.origin = e.1 := congrArg Prod.fst hEq
                  have h2' : dst = e.2 := congrArg Prod.snd hEq
                  rw [h1', h2', hOB] at h1
                  rcases List.mem_cons.mp h1 with hEqM | hInRest
                  · right; left; rw [hEq, hW, ← hEqM]; exact List.mem_append_right _ List.mem_cons_self
                  · left; rw [h1', h2', hU]; dsimp only; rw [Function.update_self]; exact hInRest
                · left
                  by_cases h1' : ent.origin = e.1
                  · have h2' : dst ≠ e.2 := fun h => hEq (Prod.ext h1' h)
                    rw [h1', hU]; dsimp only; rw [Function.update_of_ne h2']; exact h1' ▸ h1
                  · rw [hOtherN _ h1']; exact h1
              · right; left
                by_cases hEq : (ent.origin, dst) = e
                · rw [hEq, hW]; exact List.mem_append_left _ (hEq ▸ h2)
                · rw [hOtherW _ hEq]; exact h2
              · right; right; rw [hRec]; exact h3
            · rcases hM with ⟨_, hEv', _⟩; rw [hEv] at hEv'; cases hEv'
          · intro src dst ent h
            rcases h with hO | hWr
            · by_cases h1' : src = e.1
              · subst h1'; rw [hU] at hO; dsimp only at hO
                by_cases h2' : dst = e.2
                · subst h2'; rw [Function.update_self] at hO
                  exact hLiftOld _ _ ent (Or.inl (by rw [hOB]; exact List.mem_cons_of_mem _ hO))
                · rw [Function.update_of_ne h2'] at hO; exact hLiftOld _ _ ent (Or.inl hO)
              · rw [hOtherN _ h1'] at hO; exact hLiftOld _ _ ent (Or.inl hO)
            · by_cases hEq : (src, dst) = e
              · rw [hEq, hW] at hWr
                rcases List.mem_append.mp hWr with hOld | hNew
                · exact hLiftOld src dst ent (Or.inr (hEq ▸ hOld))
                · have hMeq : RSMMsg.req ent = m := List.mem_singleton.mp hNew
                  have h1' : src = e.1 := congrArg Prod.fst hEq
                  have h2' : dst = e.2 := congrArg Prod.snd hEq
                  exact hLiftOld src dst ent (Or.inl (by rw [h1', h2', hOB, ← hMeq]; exact List.mem_cons_self))
              · rw [hOtherW _ hEq] at hWr; exact hLiftOld src dst ent (Or.inr hWr)
          · intro dst ent h
            rw [hRec] at h; obtain ⟨k0, hk0, hM⟩ := ihR dst ent h; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
      | receive e m =>
        rcases node_step_of_exec hExec hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hW := wire_recv_of_exec hExec hEv
          have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hDst, _⟩
            · exact hEq
            · exact absurd hDst.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          refine ⟨?_, ?_, ?_⟩
          · intro k0 hk0 ent hM dst
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk0 with hlt | rfl
            · rcases ihB k0 hlt ent hM dst with h1 | h2 | h3
              · left
                by_cases h1' : ent.origin = e.2
                · rw [h1']
                  cases m with
                  | req _ => rw [hU]; exact List.mem_append_left _ (h1' ▸ h1)
                  | ack _ => rw [hU]; exact h1' ▸ h1
                · rw [hOtherN _ h1']; exact h1
              · by_cases hEq : (ent.origin, dst) = e
                · rw [hEq, hW] at h2
                  rcases List.mem_cons.mp h2 with hEqM | hInTail
                  · right; right
                    have hDstEq : dst = e.2 := congrArg Prod.snd hEq
                    rw [hDstEq]; cases hEqM; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
                  · right; left; rw [hEq]; exact hInTail
                · right; left; rw [hOtherW _ hEq]; exact h2
              · right; right
                by_cases hDu : dst = e.2
                · rw [hDu]
                  cases m with
                  | req _ => rw [hU]; exact List.mem_append_left _ (hDu ▸ h3)
                  | ack _ => rw [hU]; exact hDu ▸ h3
                · rw [hOtherN _ hDu]; exact h3
            · rcases hM with ⟨_, hEv', _⟩; rw [hEv] at hEv'; cases hEv'
          · intro src dst ent h
            rcases h with hO | hWr
            · by_cases h1' : src = e.2
              · subst h1'
                cases m with
                | req _ =>
                  rw [hU] at hO
                  rcases List.mem_append.mp hO with hOld | hAck
                  · exact hLiftOld e.2 dst ent (Or.inl hOld)
                  · simp at hAck
                | ack _ => rw [hU] at hO; exact hLiftOld e.2 dst ent (Or.inl hO)
              · rw [hOtherN _ h1'] at hO; exact hLiftOld src dst ent (Or.inl hO)
            · by_cases hEq : (src, dst) = e
              · exact hLiftOld src dst ent (Or.inr (by rw [hEq, hW]; exact List.mem_cons_of_mem _ (hEq ▸ hWr)))
              · rw [hOtherW _ hEq] at hWr; exact hLiftOld src dst ent (Or.inr hWr)
          · intro dst ent h
            by_cases hDu : dst = e.2
            · subst hDu
              cases m with
              | req ent0 =>
                rw [hU] at h
                rcases List.mem_append.mp h with hOld | hNew
                · obtain ⟨k0, hk0, hM⟩ := ihR e.2 ent hOld; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
                · have hEqE : ent = ent0 := List.mem_singleton.mp hNew; subst hEqE
                  exact (hLiftOld e.1 e.2 ent (Or.inr (by rw [hW]; exact List.mem_cons_self))).2
              | ack _ =>
                rw [hU] at h
                obtain ⟨k0, hk0, hM⟩ := ihR e.2 ent h; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
            · rw [hOtherN _ hDu] at h
              obtain ⟨k0, hk0, hM⟩ := ihR dst ent h; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩

/-- **Stability Completeness Theorem**:
Once replica `i` sees `IsStable (node (r.stateAt k) i) e` (i.e. `∀ p, e.ts < lastSeen_i p`),
EVERY entry `e'` minted at ANY step `k'` of the entire execution (past OR future!) with
`e'.ts ≤ e.ts` is ALREADY in `(node (r.stateAt k) i).received`! -/
theorem rsm_stable_contains_all_earlier {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    {k : Nat} {i : Fin n} {e : Entry n Cmd}
    (hStab : IsStable (node (r.stateAt k) i) e)
    {k' : Nat} {e' : Entry n Cmd}
    (hMint : MintedAt r k' e') (hTsLe : e'.ts ≤ e.ts) :
    e' ∈ (node (r.stateAt k) i).received := by
  have hFIFO := rsm_fifo_monotone hExec k e'.origin i
  have hLtLS : e'.ts < (node (r.stateAt k) i).lastSeen e'.origin :=
    Nat.lt_of_le_of_lt hTsLe (hStab e'.origin)
  -- First show `k' < k`: otherwise `clock_k ≤ clock_k' < e'.ts < lastSeen_i ≤ clock_k`!
  have hk'Lt : k' < k := by
    by_contra hGe
    have hLe := rsm_clock_le_of_le hExec e'.origin (Nat.le_of_not_lt hGe)
    obtain ⟨_, _, hE'ts⟩ := hMint
    omega
  -- By broadcast completeness, `e'` is in `outbox`, `wire`, or `received` at step `k`
  rcases (rsm_broadcast_invariant hExec k).1 k' hk'Lt e' hMint i with hOB | hW | hRec
  · exfalso
    have hGt := (hFIFO.2.1 (.req e') (List.mem_append_right _ hOB)).1
    exact Nat.lt_asymm hLtLS hGt
  · exfalso
    have hGt := (hFIFO.2.1 (.req e') (List.mem_append_left _ hW)).1
    exact Nat.lt_asymm hLtLS hGt
  · exact hRec

/-- **Applied Log Invariant**:
At every step `k` and every replica `i`:
1. `applied` is strictly sorted by `entryLt`,
2. Every `e ∈ applied` was minted at some `k0 < k`,
3. `applied` is downward-closed among ALL minted entries of the entire execution `r`,
4. `smState = applyLog s0 apply applied`. -/
def AppliedInv {n : Nat} {SMState Cmd : Type} (s0 : SMState) (apply : SMState → Cmd → SMState)
    (r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)) (k : Nat) (i : Fin n) : Prop :=
  (node (r.stateAt k) i).applied.Pairwise entryLt ∧
  (∀ e ∈ (node (r.stateAt k) i).applied, ∃ k0 < k, MintedAt r k0 e) ∧
  (∀ e ∈ (node (r.stateAt k) i).applied, ∀ k' e', MintedAt r k' e' → entryLt e' e →
    e' ∈ (node (r.stateAt k) i).applied) ∧
  (node (r.stateAt k) i).smState = applyLog s0 apply (node (r.stateAt k) i).applied

theorem rsm_applied_invariant {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (k : Nat) (i : Fin n) :
    AppliedInv s0 apply r k i := by
  induction k with
  | zero =>
    have h0 : node (r.stateAt 0) i = initState s0 := hExec.1 (.inl i)
    simp [AppliedInv, h0, initState, applyLog]
  | succ k ih =>
    obtain ⟨ihPW, ihMint, ihDown, ihSM⟩ := ih
    cases hEv : r.events.get? k with
    | none =>
      refine ⟨by simpa [Path.stateAt, hEv] using ihPW, ?_, ?_, by simpa [Path.stateAt, hEv] using ihSM⟩
      · intro e he; simp only [Path.stateAt, hEv] at he
        obtain ⟨k0, hk0, hM⟩ := ihMint e he; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
      · intro e he k' e' hM hlt; simp only [Path.stateAt, hEv] at he ⊢
        exact ihDown e he k' e' hM hlt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      dsimp only [AppliedInv]
      simp only [Path.stateAt, hEv]
      have hSame : (node cfg' i).applied = (node (r.stateAt k) i).applied →
          (node cfg' i).smState = (node (r.stateAt k) i).smState →
          (node cfg' i).applied.Pairwise entryLt ∧
          (∀ e ∈ (node cfg' i).applied, ∃ k0 < k + 1, MintedAt r k0 e) ∧
          (∀ e ∈ (node cfg' i).applied, ∀ k' e', MintedAt r k' e' → entryLt e' e →
            e' ∈ (node cfg' i).applied) ∧
          (node cfg' i).smState = applyLog s0 apply (node cfg' i).applied := by
        intro hA hS
        rw [hA, hS]
        exact ⟨ihPW, fun e he => let ⟨k0, hk0, hM⟩ := ihMint e he; ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩,
          ihDown, ihSM⟩
      rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
      · exact hSame (by rw [hEq]) (by rw [hEq])
      · cases a with
        | invoke _ _ => obtain ⟨_, hU⟩ := hSt; exact hSame (by rw [hU]) (by rw [hU])
        | respond _ _ => cases hSt
        | stop _ => obtain ⟨_, hU⟩ := hSt; exact hSame (by rw [hU]) (by rw [hU])
        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; exact hSame (by rw [hU]) (by rw [hU])
        | receive _ m => obtain ⟨_, hU⟩ := hSt; cases m <;> exact hSame (by rw [hU]) (by rw [hU])
        | internal _ u =>
          cases u
          obtain ⟨_, eNew, hStab, ⟨hRecNew, hNotApp, hMin⟩, hU⟩ := hSt
          obtain ⟨kNew, hkNew, hMintNew⟩ := (rsm_broadcast_invariant hExec k).2.2 i eNew hRecNew
          rw [hU]; dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨ihPW, List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            obtain ⟨ka, _, hMa⟩ := ihMint a ha
            rcases entryLt_trichotomy a eNew with hlt | ⟨hTs, hOrg⟩ | hgt
            · exact hlt
            · have hEq := (rsm_entry_unique hExec hMa hMintNew hTs hOrg).2
              exact absurd (hEq ▸ ha) hNotApp
            · exact absurd (ihDown a ha kNew eNew hMintNew hgt) hNotApp
          · intro e he
            rcases List.mem_append.mp he with hOld | hNew
            · obtain ⟨k0, hk0, hM⟩ := ihMint e hOld; exact ⟨k0, Nat.lt_succ_of_lt hk0, hM⟩
            · rw [List.mem_singleton.mp hNew]; exact ⟨kNew, Nat.lt_succ_of_lt hkNew, hMintNew⟩
          · intro e he k' e' hM' hlt
            rcases List.mem_append.mp he with hOld | hNew
            · exact List.mem_append_left _ (ihDown e hOld k' e' hM' hlt)
            · rw [List.mem_singleton.mp hNew] at hlt
              have hInRec : e' ∈ (node (r.stateAt k) i).received :=
                rsm_stable_contains_all_earlier hExec hStab hM' (entryLt_ts_le hlt)
              by_cases hInApp : e' ∈ (node (r.stateAt k) i).applied
              · exact List.mem_append_left _ hInApp
              · exfalso
                have hNe : e' ≠ eNew := fun h => entryLt_irrefl eNew (h ▸ hlt)
                exact entryLt_asymm hlt (hMin e' hInRec hInApp hNe)
          · rw [applyLog_append, ← ihSM]; rfl

/-- Helper: two strictly `entryLt`-sorted lists over uniquely keyed minted entries that are both
downward-closed must be prefix-comparable (`l₁ <+: l₂ ∨ l₂ <+: l₁`). -/
private lemma sorted_downward_closed_prefix {n : Nat} {Cmd : Type}
    {Minted : Entry n Cmd → Prop}
    (hUniq : ∀ a b, Minted a → Minted b → a.ts = b.ts → a.origin = b.origin → a = b)
    {l₁ l₂ : List (Entry n Cmd)}
    (hPW1 : l₁.Pairwise entryLt) (hPW2 : l₂.Pairwise entryLt)
    (hM1 : ∀ e ∈ l₁, Minted e) (hM2 : ∀ e ∈ l₂, Minted e)
    (hD1 : ∀ e ∈ l₁, ∀ e', Minted e' → entryLt e' e → e' ∈ l₁)
    (hD2 : ∀ e ∈ l₂, ∀ e', Minted e' → entryLt e' e → e' ∈ l₂) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  have hGetEq : ∀ k, (hk1 : k < l₁.length) → (hk2 : k < l₂.length) → l₁[k] = l₂[k] := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk1 hk2
      set a := l₁[k]
      set b := l₂[k]
      have hMa : Minted a := hM1 a (List.getElem_mem hk1)
      have hMb : Minted b := hM2 b (List.getElem_mem hk2)
      rcases entryLt_trichotomy a b with hlt | ⟨hTs, hOrg⟩ | hgt
      · exfalso
        have haIn2 : a ∈ l₂ := hD2 b (List.getElem_mem hk2) a hMa hlt
        obtain ⟨m, hm, hmEq⟩ := List.mem_iff_getElem.mp haIn2
        rcases Nat.lt_trichotomy m k with hmk | rfl | hkm
        · have h12 := ih m hmk (Nat.lt_trans hmk hk1) hm
          have hLt1 : entryLt l₁[m] l₁[k] := (List.pairwise_iff_getElem.mp hPW1) m k (Nat.lt_trans hmk hk1) hk1 hmk
          rw [h12, hmEq] at hLt1
          exact entryLt_irrefl a hLt1
        · change entryLt a l₂[m] at hlt; rw [hmEq] at hlt; exact entryLt_irrefl a hlt
        · have hLt2 : entryLt l₂[k] l₂[m] := (List.pairwise_iff_getElem.mp hPW2) k m hk2 hm hkm
          rw [hmEq] at hLt2
          exact entryLt_asymm hlt hLt2
      · exact hUniq a b hMa hMb hTs hOrg
      · exfalso
        have hbIn1 : b ∈ l₁ := hD1 a (List.getElem_mem hk1) b hMb hgt
        obtain ⟨m, hm, hmEq⟩ := List.mem_iff_getElem.mp hbIn1
        rcases Nat.lt_trichotomy m k with hmk | rfl | hkm
        · have h12 := ih m hmk hm (Nat.lt_trans hmk hk2)
          have hLt2 : entryLt l₂[m] l₂[k] := (List.pairwise_iff_getElem.mp hPW2) m k (Nat.lt_trans hmk hk2) hk2 hmk
          rw [← h12, hmEq] at hLt2
          exact entryLt_irrefl b hLt2
        · change entryLt b l₁[m] at hgt; rw [hmEq] at hgt; exact entryLt_irrefl b hgt
        · have hLt1 : entryLt l₁[k] l₁[m] := (List.pairwise_iff_getElem.mp hPW1) k m hk1 hm hkm
          rw [hmEq] at hLt1
          exact entryLt_asymm hgt hLt1
  rcases Nat.le_total l₁.length l₂.length with hle | hle
  · left
    refine ⟨l₂.drop l₁.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hkl : k < l₁.length
      · rw [List.getElem_append_left hkl]; exact hGetEq k hkl (Nat.lt_of_lt_of_le hkl hle)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
        simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hkl)]
  · right
    refine ⟨l₁.drop l₂.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hkl : k < l₂.length
      · rw [List.getElem_append_left hkl]; exact (hGetEq k (Nat.lt_of_lt_of_le hkl hle) hkl).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
        simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hkl)]

/-- **Lamport RSM Total-Order Prefix Agreement (Safety)**:
At ANY two steps `k1, k2` and ANY two replicas `i, j : Fin n` of `LamportRSM.network s0 apply`:
one replica's applied log is an exact prefix of the other's, and both logs are strictly sorted
by lexicographic `(ts, origin)`. -/
theorem lamport_rsm_prefix_agreement {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    (k1 k2 : Nat) (i j : Fin n) :
    ((node (r.stateAt k1) i).applied <+: (node (r.stateAt k2) j).applied ∨
     (node (r.stateAt k2) j).applied <+: (node (r.stateAt k1) i).applied) ∧
    (node (r.stateAt k1) i).applied.Pairwise entryLt ∧
    (node (r.stateAt k2) j).applied.Pairwise entryLt := by
  obtain ⟨hPW1, hM1, hD1, _⟩ := rsm_applied_invariant hExec k1 i
  obtain ⟨hPW2, hM2, hD2, _⟩ := rsm_applied_invariant hExec k2 j
  refine ⟨?_, hPW1, hPW2⟩
  apply sorted_downward_closed_prefix (Minted := fun e => ∃ k, MintedAt r k e)
  · rintro a b ⟨ka, hMa⟩ ⟨kb, hMb⟩ hTs hOrg
    exact (rsm_entry_unique hExec hMa hMb hTs hOrg).2
  · exact hPW1
  · exact hPW2
  · intro e he; obtain ⟨k0, _, hM⟩ := hM1 e he; exact ⟨k0, hM⟩
  · intro e he; obtain ⟨k0, _, hM⟩ := hM2 e he; exact ⟨k0, hM⟩
  · rintro e he e' ⟨k', hM'⟩ hlt; exact hD1 e he k' e' hM' hlt
  · rintro e he e' ⟨k', hM'⟩ hlt; exact hD2 e he k' e' hM' hlt

/-- **Lamport RSM State-Machine Consistency**:
Every replica's local `smState` equals `applyLog s0 apply applied`. -/
theorem lamport_rsm_state_consistent {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (k : Nat) (i : Fin n) :
    (node (r.stateAt k) i).smState = applyLog s0 apply (node (r.stateAt k) i).applied :=
  (rsm_applied_invariant hExec k i).2.2.2

/-! ## §3. Weak-Fairness Liveness (`lamport_rsm_eventually_applies`) -/

private lemma fair_stage_advance {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    (c : (tasks s0 apply).Task)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks s0 apply).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks s0 apply).member c a → Pnext (m + 1)) :
    ∃ k ≥ k0, Pnext k := by
  by_contra hNone
  push Not at hNone
  have hAlways : ∀ m ≥ k0, Pcur m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m' hm' ih =>
      rcases hStep m' hm' ih with hPc | hPn
      · exact hPc
      · exact absurd hPn (hNone (m' + 1) (Nat.le_succ_of_le hm'))
  rcases fair.2 c with hOcc | hDis
  · obtain ⟨j, hkj, a, cfg', hEv, hMem⟩ := hOcc k0
    exact hNone (j + 1) (Nat.le_succ_of_le hkj) (hFire j hkj a cfg' (hAlways j hkj) hEv hMem)
  · obtain ⟨j, hkj, hNotEn⟩ := hDis k0
    exact hNotEn (hEn j hkj (hAlways j hkj))

private lemma rsm_role_ne_absent {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState} (a : RSMAct n Cmd) :
    familyRole (family (endpoints (n := n) s0 apply)) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family (endpoints s0 apply)) a).mp hAbs
  cases a with
  | invoke i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | respond i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control] at this
  | stop i => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | internal i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control] at this
  | send e _ => have := hAll (.inr e); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | receive e _ => have := hAll (.inr e); rw [family_role] at this; simp [role, PointToPoint.control] at this

private lemma send_enabled_of_outbox_head {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    (cfg : RSMConfig n SMState Cmd) (src dst : Fin n) (hd : RSMMsg n Cmd) (tl : List (RSMMsg n Cmd))
    (hOB : (node cfg src).outbox dst = hd :: tl) :
    (tasks s0 apply).Enabled ⟨.inl src, .inl (some dst)⟩ cfg := by
  classical
  let s' : NodeState n SMState Cmd := { node cfg src with outbox := Function.update (node cfg src).outbox dst tl }
  let cfg' : RSMConfig n SMState Cmd := fun c =>
    match c with
    | .inl u => if u = src then s' else node cfg u
    | .inr d => if d = (src, dst) then wire cfg d ++ [hd] else wire cfg d
  refine ⟨.send (src, dst) hd, cfg', ⟨rfl, rfl⟩, rsm_role_ne_absent (.send (src, dst) hd), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = src
    · subst hu
      have hPart : (family (endpoints s0 apply) (.inl u)).role (.send (u, dst) hd) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, completeTopo]
      simp only [Participates, hPart, cfg', ↓reduceIte]
      exact ⟨rfl, tl, hOB, rfl⟩
    · have hAbs : (family (endpoints s0 apply) (.inl u)).role (.send (src, dst) hd) = .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hAbs, cfg', hu, ↓reduceIte]; rfl
  | inr d =>
    by_cases hdEq : d = (src, dst)
    · subst hdEq
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, cfg', ↓reduceIte, reduceCtorEq]
      exact ⟨(.send, hd), rfl, rfl⟩
    · have hAbs : (family (endpoints s0 apply) (.inr d)).role (.send (src, dst) hd) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hdEq]
      simp only [Participates, hAbs, cfg', hdEq, ↓reduceIte]; rfl

private lemma recv_enabled_of_wire_head {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    (cfg : RSMConfig n SMState Cmd) (e : Fin n × Fin n) (hd : RSMMsg n Cmd) (tl : List (RSMMsg n Cmd))
    (hW : wire cfg e = hd :: tl) :
    (tasks s0 apply).Enabled ⟨.inr e, ()⟩ cfg := by
  classical
  have hInp : (nodeAutomaton s0 apply e.2).role (.receive e hd) = .input := by
    simp [nodeAutomaton, role, PointToPoint.control, listener, completeTopo]
  obtain ⟨s', hLocal⟩ := (nodeAutomaton s0 apply e.2).input_enabled (node cfg e.2) (.receive e hd) hInp
  let cfg' : RSMConfig n SMState Cmd := fun c =>
    match c with
    | .inl u => if u = e.2 then s' else node cfg u
    | .inr d => if d = e then tl else wire cfg d
  refine ⟨.receive e hd, cfg', ?_, rsm_role_ne_absent (.receive e hd), ?_⟩
  · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port]
  · intro c
    cases c with
    | inl u =>
      by_cases hu : u = e.2
      · subst hu
        have hPart : (family (endpoints s0 apply) (.inl e.2)).role (.receive e hd) ≠ .absent := by
          simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo]
        simp only [Participates, hPart, cfg', ↓reduceIte]
        exact hLocal
      · have hAbs : (family (endpoints s0 apply) (.inl u)).role (.receive e hd) = .absent := by
          simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
        simp only [Participates, hAbs, cfg', hu, ↓reduceIte]; rfl
    | inr d =>
      by_cases hdEq : d = e
      · subst hdEq
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, cfg', ↓reduceIte, reduceCtorEq]
        exact ⟨(.receive, hd), rfl, rfl, hW⟩
      · have hAbs : (family (endpoints s0 apply) (.inr d)).role (.receive e hd) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hdEq]
        simp only [Participates, hAbs, cfg', hdEq, ↓reduceIte]; rfl

private lemma apply_enabled_of_stable_min {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    (cfg : RSMConfig n SMState Cmd) (i : Fin n) (e : Entry n Cmd)
    (hStab : IsStable (node cfg i) e) (hMin : IsMinUnapplied (node cfg i) e) :
    (tasks s0 apply).Enabled ⟨.inl i, .inl none⟩ cfg := by
  classical
  let s' : NodeState n SMState Cmd :=
    { node cfg i with applied := (node cfg i).applied ++ [e], smState := apply (node cfg i).smState e.cmd }
  let cfg' : RSMConfig n SMState Cmd := fun c =>
    match c with
    | .inl u => if u = i then s' else node cfg u
    | .inr d => wire cfg d
  refine ⟨.internal i (), cfg', rfl, rsm_role_ne_absent (.internal i ()), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = i
    · rcases hu.symm with rfl
      have hPart : (family (endpoints s0 apply) (.inl i)).role (.internal i ()) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control]
      simp only [Participates, hPart, cfg', ↓reduceIte]
      exact ⟨rfl, e, hStab, hMin, rfl⟩
    · have hAbs : (family (endpoints s0 apply) (.inl u)).role (.internal i ()) = .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, Ne.symm hu]
      simp only [Participates, hAbs, cfg', hu, ↓reduceIte]; rfl
  | inr d =>
    have hAbs : (family (endpoints s0 apply) (.inr d)).role (.internal i ()) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simp only [Participates, hAbs, cfg', ↓reduceIte]; rfl

private lemma fair_wire_pops_head {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {e : Fin n × Fin n} {hd : RSMMsg n Cmd} {tl : List (RSMMsg n Cmd)}
    (hW0 : wire (r.stateAt k0) e = hd :: tl) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive e hd, cfg') ∧
      ∃ suf, wire (r.stateAt (k + 1)) e = tl ++ suf := by
  have hAdv := fair_stage_advance fair ⟨.inr e, ()⟩
    (fun k => ∃ suf, wire (r.stateAt k) e = hd :: (tl ++ suf))
    (fun k => ∃ k' < k, k0 ≤ k' ∧ ∃ cfg', r.events.get? k' = some (.receive e hd, cfg') ∧
      ∃ suf, wire (r.stateAt (k' + 1)) e = tl ++ suf)
    ⟨[], by simpa using hW0⟩
    (by
      intro k hk0 ⟨suf, hW⟩
      cases hEv : r.events.get? k with
      | none => left; exact ⟨suf, by simpa [Path.stateAt, hEv] using hW⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he; left; refine ⟨suf ++ [ms], ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_send_of_exec fair.1 hEv, hW]; simp [List.append_assoc]
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => he (by injection h)) (fun _ h => by cases h)]
            exact hW
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hWr := wire_recv_of_exec fair.1 hEv
            rw [hW] at hWr; injection hWr with hMeq hTlEq; subst hMeq
            right; refine ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, ?_⟩
            simp only [Path.stateAt, hEv]; exact hTlEq.symm
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => he (by injection h))]
            exact hW
        | _ =>
          left; refine ⟨suf, ?_⟩
          simp only [Path.stateAt, hEv]
          rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)]
          exact hW)
    (by intro k _ ⟨suf, hW⟩; exact recv_enabled_of_wire_head (r.stateAt k) e hd (tl ++ suf) hW)
    (by
      intro k hk0 a cfg' ⟨suf, hW⟩ hEv hMem
      simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port] at hMem
      obtain ⟨mr, hA⟩ := hMem
      cases a with
      | receive e' mr' =>
        simp only at hA; split_ifs at hA with he; subst he
        injection hA with hP; have hMrEq : mr' = mr := congrArg Prod.snd hP; subst hMrEq
        have hWr := wire_recv_of_exec fair.1 hEv
        rw [hW] at hWr; injection hWr with hMeq hTlEq; subst hMeq
        exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, by simp only [Path.stateAt, hEv]; exact hTlEq.symm⟩
      | send _ _ => simp only at hA; split_ifs at hA; simp at hA
      | _ => simp at hA)
  obtain ⟨_, _, k', _, hk0, cfg', hEv, suf, hW1⟩ := hAdv
  exact ⟨k', hk0, cfg', hEv, suf, hW1⟩

private lemma fair_wire_delivers {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {e : Fin n × Fin n} {m : RSMMsg n Cmd}
    (hm : m ∈ wire (r.stateAt k0) e) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive e m, cfg') := by
  obtain ⟨pos, hposLt, hposEq⟩ := List.mem_iff_getElem.mp hm
  clear hm
  induction pos generalizing k0 with
  | zero =>
    cases hW : wire (r.stateAt k0) e with
    | nil => rw [hW] at hposLt; cases hposLt
    | cons hd tl =>
      simp only [hW, List.getElem_cons_zero] at hposEq; subst hposEq
      obtain ⟨k, hge, cfg', hEv, _⟩ := fair_wire_pops_head fair hW
      exact ⟨k, hge, cfg', hEv⟩
  | succ p ih =>
    cases hW : wire (r.stateAt k0) e with
    | nil => rw [hW] at hposLt; cases hposLt
    | cons hd tl =>
      have hpLt : p < tl.length := by rw [hW] at hposLt; simpa using hposLt
      have hpEq : tl[p] = m := by simp only [hW, List.getElem_cons_succ] at hposEq; exact hposEq
      obtain ⟨k1, hge1, _, _, suf, hW1⟩ := fair_wire_pops_head fair hW
      have hpLt1 : p < (wire (r.stateAt (k1 + 1)) e).length := by rw [hW1, List.length_append]; omega
      have hpEq1 : (wire (r.stateAt (k1 + 1)) e)[p]'hpLt1 = m := by
        simp only [hW1, List.getElem_append_left hpLt]; exact hpEq
      obtain ⟨k2, hge2, cfg', hEv⟩ := ih hpLt1 hpEq1
      exact ⟨k2, le_trans hge1 (Nat.le_of_succ_le hge2), cfg', hEv⟩

private lemma fair_outbox_pops_head {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {src dst : Fin n} {hd : RSMMsg n Cmd} {tl : List (RSMMsg n Cmd)}
    (hOB0 : (node (r.stateAt k0) src).outbox dst = hd :: tl) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.send (src, dst) hd, cfg') ∧
      ∃ suf, (node (r.stateAt (k + 1)) src).outbox dst = tl ++ suf := by
  have hAdv := fair_stage_advance fair ⟨.inl src, .inl (some dst)⟩
    (fun k => ∃ suf, (node (r.stateAt k) src).outbox dst = hd :: (tl ++ suf))
    (fun k => ∃ k' < k, k0 ≤ k' ∧ ∃ cfg', r.events.get? k' = some (.send (src, dst) hd, cfg') ∧
      ∃ suf, (node (r.stateAt (k' + 1)) src).outbox dst = tl ++ suf)
    ⟨[], by simpa using hOB0⟩
    (by
      intro k hk0 ⟨suf, hOB⟩
      cases hEv : r.events.get? k with
      | none => left; exact ⟨suf, by simpa [Path.stateAt, hEv] using hOB⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        rcases node_step_of_exec fair.1 hEv src with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hEq]; exact hOB⟩
        · cases a with
          | invoke _ cmd =>
            obtain ⟨_, hU⟩ := hSt
            left; refine ⟨suf ++ [.req ⟨(node (r.stateAt k) src).clock + 1, src, cmd⟩], ?_⟩
            simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [hOB]; simp [List.append_assoc]
          | respond _ _ => cases hSt
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | send e ms =>
            obtain ⟨hSrc, rest, hOB', hU⟩ := hSt
            by_cases hdEq : e.2 = dst
            · have he : e = (src, dst) := Prod.ext hSrc hdEq
              rw [hdEq, hOB] at hOB'; injection hOB' with hMeq hTlEq
              right; refine ⟨k, Nat.lt_succ_self k, hk0, cfg', ?_, suf, ?_⟩
              · rw [← he, hMeq]; exact hEv
              · simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [← hdEq, Function.update_self]; exact hTlEq.symm
            · left; refine ⟨suf, ?_⟩
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
          | receive _ mr =>
            obtain ⟨_, hU⟩ := hSt
            cases mr with
            | req ent =>
              left; refine ⟨suf ++ [.ack (max (node (r.stateAt k) src).clock ent.ts + 1)], ?_⟩
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [hOB]; simp [List.append_assoc]
            | ack _ =>
              left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
    (by intro k _ ⟨suf, hOB⟩; exact send_enabled_of_outbox_head (r.stateAt k) src dst hd (tl ++ suf) hOB)
    (by
      intro k hk0 a cfg' ⟨suf, hOB⟩ hEv hMem
      cases a with
      | send e ms =>
        have hE : e = (src, dst) := Prod.ext hMem.1 hMem.2; subst hE
        rcases node_step_of_exec fair.1 hEv src with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB', hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · rw [hOB] at hOB'; injection hOB' with hMeq hTlEq; subst hMeq
          exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf,
            by simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_self]; exact hTlEq.symm⟩
      | _ => cases hMem)
  obtain ⟨_, _, k', _, hk0, cfg', hEv, suf, hOB1⟩ := hAdv
  exact ⟨k', hk0, cfg', hEv, suf, hOB1⟩

private lemma fair_outbox_sends {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {src dst : Fin n} {m : RSMMsg n Cmd}
    (hm : m ∈ (node (r.stateAt k0) src).outbox dst) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.send (src, dst) m, cfg') := by
  obtain ⟨pos, hposLt, hposEq⟩ := List.mem_iff_getElem.mp hm
  clear hm
  induction pos generalizing k0 with
  | zero =>
    cases hOB : (node (r.stateAt k0) src).outbox dst with
    | nil => rw [hOB] at hposLt; cases hposLt
    | cons hd tl =>
      simp only [hOB, List.getElem_cons_zero] at hposEq; subst hposEq
      obtain ⟨k, hge, cfg', hEv, _⟩ := fair_outbox_pops_head fair hOB
      exact ⟨k, hge, cfg', hEv⟩
  | succ p ih =>
    cases hOB : (node (r.stateAt k0) src).outbox dst with
    | nil => rw [hOB] at hposLt; cases hposLt
    | cons hd tl =>
      have hpLt : p < tl.length := by rw [hOB] at hposLt; simpa using hposLt
      have hpEq : tl[p] = m := by simp only [hOB, List.getElem_cons_succ] at hposEq; exact hposEq
      obtain ⟨k1, hge1, _, _, suf, hOB1⟩ := fair_outbox_pops_head fair hOB
      have hpLt1 : p < ((node (r.stateAt (k1 + 1)) src).outbox dst).length := by rw [hOB1, List.length_append]; omega
      have hpEq1 : ((node (r.stateAt (k1 + 1)) src).outbox dst)[p]'hpLt1 = m := by
        simp only [hOB1, List.getElem_append_left hpLt]; exact hpEq
      obtain ⟨k2, hge2, cfg', hEv⟩ := ih hpLt1 hpEq1
      exact ⟨k2, le_trans hge1 (Nat.le_of_succ_le hge2), cfg', hEv⟩

/-- **Lamport RSM Weak-Fairness Liveness (`lamport_rsm_eventually_applies`)**:
Under `IsFairExecution (tasks s0 apply)`, every entry `e` minted at any step `k0` is eventually
applied by EVERY replica `i : Fin n`! -/
theorem lamport_rsm_eventually_applies {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {e : Entry n Cmd} (hMint : MintedAt r k0 e) (i : Fin n) :
    ∃ k ≥ k0, e ∈ (node (r.stateAt k) i).applied := by
  classical
  -- Step 1: For EVERY peer `p : Fin n`, there exists `k_p ≥ k0 + 1` where `e.ts < lastSeen_i p`
  -- AND (when `p = i`) `e ∈ received_i`!
  have hEachPeer : ∀ p : Fin n, ∃ k ≥ k0 + 1,
      e.ts < (node (r.stateAt k) i).lastSeen p ∧ e ∈ (node (r.stateAt k) p).received := by
    intro p
    -- At `k0 + 1`, `.req e` is in `e.origin`'s outbox to `p` (or wire/received)
    have hAt1 : .req e ∈ (node (r.stateAt (k0 + 1)) e.origin).outbox p ∨
        .req e ∈ wire (r.stateAt (k0 + 1)) (e.origin, p) ∨
        e ∈ (node (r.stateAt (k0 + 1)) p).received :=
      (rsm_broadcast_invariant fair.1 (k0 + 1)).1 k0 (Nat.lt_succ_self k0) e hMint p
    -- First show `e` is received by `p` at some `kRec ≥ k0 + 1`, putting `.ack t` (`t > e.ts`) into `p.outbox i`!
    -- Wait: `e` is minted at `k0`, so at `k0 + 1` it is directly in `e.origin.outbox p`!
    have hInOB0 : .req e ∈ (node (r.stateAt (k0 + 1)) e.origin).outbox p := by
      rcases hMint with ⟨cfg0, hEv0, hEts⟩
      rcases node_step_of_exec fair.1 hEv0 e.origin with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener] at hAbs
      · simp only [Path.stateAt, hEv0]; rw [hU]; dsimp only
        have hEqE : (⟨(node (r.stateAt k0) e.origin).clock + 1, e.origin, e.cmd⟩ : Entry n Cmd) = e := by
          cases e; simp_all
        rw [hEqE]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kS1, hgeS1, cfgS1, hEvS1⟩ := fair_outbox_sends fair hInOB0
    have hInW1 : .req e ∈ wire (r.stateAt (kS1 + 1)) (e.origin, p) := by
      simp only [Path.stateAt, hEvS1]; rw [wire_send_of_exec fair.1 hEvS1]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kR1, hgeR1, cfgR1, hEvR1⟩ := fair_wire_delivers fair hInW1
    -- At `kR1 + 1`: `e ∈ received_p` AND `.ack t` (`e.ts < t`) is in `p.outbox i`!
    have hRecP : e ∈ (node (r.stateAt (kR1 + 1)) p).received ∧
        ∃ t, e.ts < t ∧ .ack t ∈ (node (r.stateAt (kR1 + 1)) p).outbox i := by
      rcases node_step_of_exec fair.1 hEvR1 p with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
      · refine ⟨?_, max (node (r.stateAt kR1) p).clock e.ts + 1, Nat.lt_succ_of_le (le_max_right _ _), ?_⟩
        · simp only [Path.stateAt, hEvR1]; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
        · simp only [Path.stateAt, hEvR1]; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨hRecP1, t, htGt, hAckOB⟩ := hRecP
    obtain ⟨kS2, hgeS2, cfgS2, hEvS2⟩ := fair_outbox_sends fair hAckOB
    have hAckW : .ack t ∈ wire (r.stateAt (kS2 + 1)) (p, i) := by
      simp only [Path.stateAt, hEvS2]; rw [wire_send_of_exec fair.1 hEvS2]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kR2, hgeR2, cfgR2, hEvR2⟩ := fair_wire_delivers fair hAckW
    have hLSAt : e.ts < (node (r.stateAt (kR2 + 1)) i).lastSeen p := by
      rcases node_step_of_exec fair.1 hEvR2 i with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
      · simp only [Path.stateAt, hEvR2]; rw [hU]; dsimp only; rw [Function.update_self]
        exact Nat.lt_of_lt_of_le htGt (le_max_right _ _)
    refine ⟨kR2 + 1, by omega, hLSAt, ?_⟩
    exact rsm_received_monotone fair.1 p (by omega) hRecP1
  -- Step 2: Take `kStab := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ kOf`
  let kOf : Fin n → Nat := fun p => Classical.choose (hEachPeer p)
  have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let kStab := Finset.univ.sup' hUnivNe kOf
  have hkStabGe : k0 + 1 ≤ kStab := by
    have hle : kOf i ≤ kStab := Finset.le_sup' kOf (Finset.mem_univ i)
    exact le_trans (Classical.choose_spec (hEachPeer i)).1 hle
  have hStabAt : ∀ k ≥ kStab, IsStable (node (r.stateAt k) i) e := by
    intro k hk p
    have hSpec := Classical.choose_spec (hEachPeer p)
    have hle : kOf p ≤ k := le_trans (Finset.le_sup' kOf (Finset.mem_univ p)) hk
    exact Nat.lt_of_lt_of_le hSpec.2.1 (rsm_lastSeen_monotone fair.1 i p hle)
  have hRecAt : ∀ k ≥ kStab, e ∈ (node (r.stateAt k) i).received := by
    intro k hk
    have hSpec := Classical.choose_spec (hEachPeer i)
    have hle : kOf i ≤ k := le_trans (Finset.le_sup' kOf (Finset.mem_univ i)) hk
    exact rsm_received_monotone fair.1 i hle hSpec.2.2
  -- Step 3: For any `k ≥ kStab`, define the finite set of unapplied entries at `i` with `ts ≤ e.ts`:
  -- By `rsm_stable_contains_all_earlier`, NO new entry with `ts ≤ e.ts` can ever enter `received_i`
  -- after `kStab`, so this finite set is bounded by `((node (r.stateAt kStab) i).received.toFinset.filter (fun x => x.ts ≤ e.ts))`!
  let remSet : Nat → Finset (Entry n Cmd) := fun k =>
    (node (r.stateAt k) i).received.toFinset.filter (fun x => x ∉ (node (r.stateAt k) i).applied ∧ x.ts ≤ e.ts)
  -- Show by induction on `d` that if `k ≥ kStab` and `(remSet k).card ≤ d`, then `∃ k' ≥ k, e ∈ applied_i`!
  have hDesc : ∀ d k, kStab ≤ k → (remSet k).card ≤ d → ∃ k' ≥ k, e ∈ (node (r.stateAt k') i).applied := by
    intro d
    induction d with
    | zero =>
      intro k hk hCard
      by_cases hIn : e ∈ (node (r.stateAt k) i).applied
      · exact ⟨k, le_rfl, hIn⟩
      · exfalso
        have hMem : e ∈ remSet k := by
          simp only [remSet, Finset.mem_filter, List.mem_toFinset]
          exact ⟨hRecAt k hk, hIn, le_rfl⟩
        have hPos := Finset.card_pos.mpr ⟨e, hMem⟩
        omega
    | succ d ih =>
      intro k hk hCard
      by_cases hIn : e ∈ (node (r.stateAt k) i).applied
      · exact ⟨k, le_rfl, hIn⟩
      · -- While `e ∉ applied_i`, `remSet m` is nonempty, so it has a unique `entryLt`-minimum `mMin`,
        -- which is BOTH `IsStable` (since `mMin.ts ≤ e.ts`) AND `IsMinUnapplied`!
        -- Therefore `.internal i ()` is enabled!
        have hAdv := fair_stage_advance fair ⟨.inl i, .inl none⟩
          (fun m => kStab ≤ m ∧ e ∉ (node (r.stateAt m) i).applied ∧ (remSet m).card = (remSet k).card)
          (fun m => kStab ≤ m ∧ (e ∈ (node (r.stateAt m) i).applied ∨ (remSet m).card < (remSet k).card))
          ⟨hk, hIn, rfl⟩
          (by
            intro m hm ⟨hmSt, hNotIn, hCardEq⟩
            have hRemSub : remSet (m + 1) ⊆ remSet m := by
              intro x hx
              simp only [remSet, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              obtain ⟨kX, _, hMX⟩ := (rsm_broadcast_invariant fair.1 (m + 1)).2.2 i x hx.1
              have hInM : x ∈ (node (r.stateAt m) i).received :=
                rsm_stable_contains_all_earlier fair.1 (hStabAt m hmSt) hMX hx.2.2
              have hNotAppM : x ∉ (node (r.stateAt m) i).applied := by
                intro hAppM
                apply hx.2.1
                cases hEv : r.events.get? m with
                | none => simpa [Path.stateAt, hEv] using hAppM
                | some pair =>
                  rcases pair with ⟨a, cfg'⟩
                  simp only [Path.stateAt, hEv]
                  rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
                  · rw [hEq]; exact hAppM
                  · cases a with
                    | invoke _ _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hAppM
                    | respond _ _ => cases hSt
                    | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hAppM
                    | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact hAppM
                    | receive _ mr => obtain ⟨_, hU⟩ := hSt; cases mr <;> (rw [hU]; exact hAppM)
                    | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]; exact List.mem_append_left _ hAppM
              exact ⟨hInM, hNotAppM, hx.2.2⟩
            have hLeCard : (remSet (m + 1)).card ≤ (remSet m).card := Finset.card_le_card hRemSub
            by_cases hIn1 : e ∈ (node (r.stateAt (m + 1)) i).applied
            · right; exact ⟨Nat.le_succ_of_le hmSt, Or.inl hIn1⟩
            · by_cases hLt1 : (remSet (m + 1)).card < (remSet k).card
              · right; exact ⟨Nat.le_succ_of_le hmSt, Or.inr hLt1⟩
              · left; exact ⟨Nat.le_succ_of_le hmSt, hIn1, by omega⟩)
          (by
            intro m _ ⟨hmSt, hNotIn, _⟩
            -- Pick the `entryLt`-minimum element of `remSet m` (using `Finset.exists_min_image` on `fun x => x.ts * n + x.origin.1`)!
            have hNonempty : (remSet m).Nonempty := by
              refine ⟨e, ?_⟩
              simp only [remSet, Finset.mem_filter, List.mem_toFinset]
              exact ⟨hRecAt m hmSt, hNotIn, le_rfl⟩
            let score : Entry n Cmd → Nat := fun x => x.ts * n + x.origin.1
            obtain ⟨eMin, hMinMem, hMinLe⟩ := Finset.exists_min_image (remSet m) score hNonempty
            simp only [remSet, Finset.mem_filter, List.mem_toFinset] at hMinMem
            have hStabMin : IsStable (node (r.stateAt m) i) eMin := fun p =>
              Nat.lt_of_le_of_lt hMinMem.2.2 (hStabAt m hmSt p)
            have hMinUnapp : IsMinUnapplied (node (r.stateAt m) i) eMin := by
              refine ⟨hMinMem.1, hMinMem.2.1, ?_⟩
              intro e' hRec' hNotApp' hNe'
              by_cases hTs' : e'.ts ≤ e.ts
              · have hMem' : e' ∈ remSet m := by
                  simp only [remSet, Finset.mem_filter, List.mem_toFinset]
                  exact ⟨hRec', hNotApp', hTs'⟩
                have hScLe := hMinLe e' hMem'
                rcases entryLt_trichotomy eMin e' with hlt | ⟨hTsEq, hOrgEq⟩ | hgt
                · exact hlt
                · exfalso
                  obtain ⟨k1, _, hM1⟩ := (rsm_broadcast_invariant fair.1 m).2.2 i eMin hMinMem.1
                  obtain ⟨k2, _, hM2⟩ := (rsm_broadcast_invariant fair.1 m).2.2 i e' hRec'
                  exact hNe' (rsm_entry_unique fair.1 hM1 hM2 hTsEq hOrgEq).2.symm
                · exfalso
                  rcases hgt with hlt | ⟨hEq, hOlt⟩
                  · have h1 : e'.ts * n + e'.origin.1 < (e'.ts + 1) * n := by
                      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left e'.origin.2 _
                    have h2 : (e'.ts + 1) * n ≤ eMin.ts * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
                    dsimp only [score] at hScLe; omega
                  · dsimp only [score] at hScLe; rw [hEq] at hScLe; omega
              · exact Or.inl (Nat.lt_of_le_of_lt hMinMem.2.2 (Nat.lt_of_not_ge hTs'))
            exact apply_enabled_of_stable_min (r.stateAt m) i eMin hStabMin hMinUnapp)
          (by
            intro m _ a cfg' ⟨hmSt, hNotIn, hCardEq⟩ hEv hMem
            cases a with
            | internal j u =>
              cases u
              have hj : j = i := hMem; rcases hj.symm with rfl
              rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, _, eApp, hStabA, ⟨hRecA, hNotAppA, hMinA⟩, hU⟩
              · simp [role, PointToPoint.control] at hAbs
              · refine ⟨Nat.le_succ_of_le hmSt, ?_⟩
                by_cases hEqE : eApp = e
                · left; simp only [Path.stateAt, hEv]; rw [hU, hEqE]; exact List.mem_append_right _ List.mem_cons_self
                · right
                  -- `eApp` was in `remSet m` (since `eApp ≤ e` by `IsMinUnapplied`!) and is NOT in `remSet (m + 1)`!
                  have hAppTs : eApp.ts ≤ e.ts := entryLt_ts_le (hMinA e (hRecAt m hmSt) hNotIn (Ne.symm hEqE))
                  have hAppInM : eApp ∈ remSet m := by
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset]
                    exact ⟨hRecA, hNotAppA, hAppTs⟩
                  have hAppNotM1 : eApp ∉ remSet (m + 1) := by
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset, Path.stateAt, hEv]
                    rw [hU]; intro h; exact h.2.1 (List.mem_append_right _ List.mem_cons_self)
                  have hSub : remSet (m + 1) ⊂ remSet m := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun x hx => ?_, fun hEq => hAppNotM1 (hEq ▸ hAppInM)⟩
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset, Path.stateAt, hEv] at hx ⊢
                    rw [hU] at hx
                    exact ⟨hx.1, fun h => hx.2.1 (List.mem_append_left _ h), hx.2.2⟩
                  have hLt := Finset.card_lt_card hSub
                  omega
            | _ => cases hMem)
        obtain ⟨m, hmGe, hmSt, hRes⟩ := hAdv
        rcases hRes with hInM | hLtM
        · exact ⟨m, hmGe, hInM⟩
        · obtain ⟨k', hk'Ge, hIn'⟩ := ih m hmSt (by omega)
          exact ⟨k', le_trans hmGe hk'Ge, hIn'⟩
  obtain ⟨k', hk'Ge, hIn'⟩ := hDesc (remSet kStab).card kStab le_rfl le_rfl
  exact ⟨k', by omega, hIn'⟩

end DistributedAlgorithms.LogicalTime.LamportRSM
