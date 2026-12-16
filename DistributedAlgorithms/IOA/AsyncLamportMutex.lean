import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskPartition

/-!
# Chapter 20 — §20.1.4 Lamport Distributed Mutual Exclusion

Formalizes Lamport's (1978) logical-clock distributed mutual exclusion algorithm on a complete
asynchronous point-to-point FIFO network (`completeTopo n`):

1. **Protocol (`LamportMutex.endpoints`, `LamportMutex.network`, `LamportMutex.tasks`)**:
   - Processes exchange `req (ts, origin)`, `ack ts`, and `rel ts (reqTs, origin)` messages over
     inter-process FIFO channels (`src ≠ dst`).
   - On `invoke i ()` (when `idle`): increments `clock`, enters `trying` with `myReq = some ⟨c', i⟩`,
     inserts `⟨c', i⟩` into local `pending`, and broadcasts `.req ⟨c', i⟩` to all `dst ≠ i`.
   - On `receive (src, i) (.req r)`: advances `clock := max clock r.ts + 1`, updates `lastSeen src`,
     inserts `r` into `pending`, and enqueues `.ack c'` back to `src`.
   - On `respond i ()` (enter critical section): enabled when `phase = .trying`, `myReq = some r`,
     `∀ p ≠ i, r.ts < lastSeen p`, and `r` is the `reqLt`-minimum of `pending`.
   - On `internal i ()` (exit critical section): increments `clock`, returns to `idle`, removes `r`
     from `pending`, and broadcasts `.rel c' r` to all `dst ≠ i`.
2. **Verified Theorems**:
   - `lamport_mutex_fifo_monotone`: strict FIFO timestamp monotonicity on every inter-process
     channel `(src, dst)` (`src ≠ dst`).
   - `lamport_mutex_safety`: **Mutual Exclusion** — at every step `k`, at most one process is in
     `.critical`.
   - `lamport_mutex_messages_bound`: **Message Complexity** — across any `k`-step prefix, the
     total number of `.send` events is at most `3 * (n - 1) * numEntries r k`, where `numEntries` counts attempts.
   - `lamport_mutex_eventually_enters`: **Lockout-Freedom (Liveness)** — in any weakly fair
     execution (`r.IsFairExecution (tasks n)`), every process in `.trying` eventually enters
     `.critical`.
-/

namespace DistributedAlgorithms.LogicalTime.LamportMutex

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint

/-- Complete directed topology on `Fin n`. -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source e := e.1
  target e := e.2

/-- A request identifier `(ts, origin)`. -/
structure ReqId (n : Nat) where
  ts : Nat
  origin : Fin n
  deriving DecidableEq

/-- Strict lexicographic order on `(ts, origin)`. -/
def reqLt {n : Nat} (a b : ReqId n) : Prop :=
  a.ts < b.ts ∨ (a.ts = b.ts ∧ a.origin.1 < b.origin.1)

instance {n : Nat} : DecidableRel (@reqLt n) :=
  fun a b => inferInstanceAs (Decidable (a.ts < b.ts ∨ (a.ts = b.ts ∧ a.origin.1 < b.origin.1)))

lemma reqLt_irrefl {n : Nat} (a : ReqId n) : ¬ reqLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

lemma reqLt_trans {n : Nat} {a b c : ReqId n} (h1 : reqLt a b) (h2 : reqLt b c) : reqLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

lemma reqLt_asymm {n : Nat} {a b : ReqId n} (h1 : reqLt a b) (h2 : reqLt b a) : False :=
  reqLt_irrefl a (reqLt_trans h1 h2)

lemma reqLt_trichotomy {n : Nat} (a b : ReqId n) : reqLt a b ∨ a = b ∨ reqLt b a := by
  rcases Nat.lt_trichotomy a.ts b.ts with h1 | hEq | h2
  · exact Or.inl (Or.inl h1)
  · rcases Nat.lt_trichotomy a.origin.1 b.origin.1 with o1 | oEq | o2
    · exact Or.inl (Or.inr ⟨hEq, o1⟩)
    · cases a; cases b; exact Or.inr (Or.inl (by congr; exact Fin.ext oEq))
    · exact Or.inr (Or.inr (Or.inr ⟨hEq.symm, o2⟩))
  · exact Or.inr (Or.inr (Or.inl h2))

lemma reqLt_ts_le {n : Nat} {a b : ReqId n} (h : reqLt a b) : a.ts ≤ b.ts := by
  rcases h with h | ⟨h, _⟩ <;> omega

/-- Messages exchanged by Lamport mutual exclusion nodes. -/
inductive MutexMsg (n : Nat) where
  | req (r : ReqId n)
  | ack (ts : Nat)
  | rel (ts : Nat) (r : ReqId n)
  deriving DecidableEq

instance {n : Nat} : Nonempty (MutexMsg n) := ⟨.ack 0⟩

def MutexMsg.ts {n : Nat} : MutexMsg n → Nat
  | .req r => r.ts
  | .ack t => t
  | .rel t _ => t

/-- Process phase in the mutual exclusion lifecycle. -/
inductive Phase where
  | idle
  | trying
  | critical
  deriving DecidableEq

/-- Local state of node `i : Fin n`. -/
structure NodeState (n : Nat) where
  clock : Nat
  phase : Phase
  myReq : Option (ReqId n)
  pending : List (ReqId n)
  lastSeen : Fin n → Nat
  outbox : Fin n → List (MutexMsg n)

def initState (n : Nat) : NodeState n where
  clock := 0
  phase := .idle
  myReq := none
  pending := []
  lastSeen := fun _ => 0
  outbox := fun _ => []

/-- Entry condition (L1): node `i` has received a timestamp strictly greater than `r.ts` from every peer `p ≠ i`. -/
def IsAcked {n : Nat} (i : Fin n) (s : NodeState n) (r : ReqId n) : Prop :=
  ∀ p : Fin n, p ≠ i → r.ts < s.lastSeen p

/-- Entry condition (L2): `r` is strictly the `reqLt`-minimum request in `s.pending`. -/
def IsMinPending {n : Nat} (s : NodeState n) (r : ReqId n) : Prop :=
  ∀ r' ∈ s.pending, r' ≠ r → reqLt r r'

abbrev MutexAct (n : Nat) := Action (Fin n) (Fin n × Fin n) (MutexMsg n) Unit Unit Unit

/-- Process automaton for node `i : Fin n`. -/
def nodeAutomaton (n : Nat) (i : Fin n) : Automaton (NodeState n) (MutexAct n) where
  role a := PointToPoint.role (completeTopo n) (.inl i) a
  initial s := s = initState n
  initialized := ⟨initState n, rfl⟩
  step s a s' :=
    match a with
    | .invoke u () =>
      u = i ∧
      if s.phase = .idle then
        let c' := s.clock + 1
        let r : ReqId n := ⟨c', i⟩
        s' = { s with
          clock := c'
          phase := .trying
          myReq := some r
          pending := s.pending ++ [r]
          outbox := fun dst => if dst = i then s.outbox dst else s.outbox dst ++ [.req r] }
      else s' = s
    | .send e m =>
      e.1 = i ∧ ∃ rest, s.outbox e.2 = m :: rest ∧
        s' = { s with outbox := Function.update s.outbox e.2 rest }
    | .receive e m =>
      e.2 = i ∧
      let c' := max s.clock m.ts + 1
      let ls' := Function.update s.lastSeen e.1 (max (s.lastSeen e.1) m.ts)
      match m with
      | .req r =>
        s' = { s with
          clock := c'
          pending := s.pending ++ [r]
          lastSeen := ls'
          outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [.ack c']) }
      | .ack _ =>
        s' = { s with clock := c', lastSeen := ls' }
      | .rel _ r =>
        s' = { s with clock := c', pending := s.pending.filter (fun x => decide (x ≠ r)), lastSeen := ls' }
    | .respond u () =>
      u = i ∧ s.phase = .trying ∧
      ∃ r, s.myReq = some r ∧ r.origin = i ∧ IsAcked i s r ∧ IsMinPending s r ∧
        s' = { s with phase := .critical }
    | .internal u () =>
      u = i ∧ s.phase = .critical ∧
      ∃ r, s.myReq = some r ∧ r.origin = i ∧
        let c' := s.clock + 1
        s' = { s with
          clock := c'
          phase := .idle
          myReq := none
          pending := s.pending.filter (fun x => decide (x ≠ r))
          outbox := fun dst => if dst = i then s.outbox dst else s.outbox dst ++ [.rel c' r] }
    | .stop u => u = i ∧ s' = s
  step_labeled := by
    intro s a s' hStep
    cases a with
    | invoke u x => cases x; rcases hStep with ⟨rfl, _⟩; simp [role, PointToPoint.control, listener]
    | respond u y => cases y; rcases hStep with ⟨rfl, _⟩; simp [role, PointToPoint.control]
    | stop u => rcases hStep with ⟨rfl, _⟩; simp [role, PointToPoint.control, listener]
    | internal u d => cases d; rcases hStep with ⟨rfl, _⟩; simp [role, PointToPoint.control]
    | send e m => rcases hStep with ⟨hSrc, _⟩; simp [role, PointToPoint.control, completeTopo, hSrc]
    | receive e m => rcases hStep with ⟨hTgt, _⟩; simp [role, PointToPoint.control, listener, completeTopo, hTgt]
  input_enabled := by
    intro s a hInp
    cases a with
    | invoke u x =>
      cases x
      have hu : u = i := by simpa [role, PointToPoint.control, listener] using hInp
      by_cases hId : s.phase = .idle
      · exact ⟨{ s with
          clock := s.clock + 1, phase := .trying, myReq := some ⟨s.clock + 1, i⟩,
          pending := s.pending ++ [⟨s.clock + 1, i⟩],
          outbox := fun dst => if dst = i then s.outbox dst else s.outbox dst ++ [.req ⟨s.clock + 1, i⟩] },
          hu, by simp [hId]⟩
      · exact ⟨s, hu, by simp [hId]⟩
    | stop u =>
      have hu : u = i := by simpa [role, PointToPoint.control, listener] using hInp
      exact ⟨s, hu, rfl⟩
    | receive e m =>
      have hTgt : e.2 = i := by simpa [role, PointToPoint.control, listener, completeTopo] using hInp
      cases m with
      | req r => exact ⟨_, hTgt, rfl⟩
      | ack t => exact ⟨_, hTgt, rfl⟩
      | rel t r => exact ⟨_, hTgt, rfl⟩
    | respond u y => simp [role, PointToPoint.control, listener] at hInp; split_ifs at hInp
    | internal u d => simp [role, PointToPoint.control, listener] at hInp; split_ifs at hInp
    | send e m => simp [role, PointToPoint.control, listener, completeTopo] at hInp; split_ifs at hInp

def endpoints (n : Nat) : Endpoints (completeTopo n) (fun _ => NodeState n) (MutexMsg n) Unit Unit Unit where
  process i := nodeAutomaton n i
  interface _ _ := rfl

noncomputable def network (n : Nat) := PointToPoint.network (endpoints n)

abbrev MutexConfig (n : Nat) := (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ => NodeState n) (MutexMsg n) c

def node {n : Nat} (cfg : MutexConfig n) (i : Fin n) : NodeState n := cfg (.inl i)
def wire {n : Nat} (cfg : MutexConfig n) (e : Fin n × Fin n) : List (MutexMsg n) := cfg (.inr e)

/-! ## §1. Task Partition & Step Helpers -/

def nodeTaskPartition (n : Nat) (i : Fin n) : TaskPartition (nodeAutomaton n i) where
  Task := Option (Fin n) ⊕ Unit
  member t a :=
    match t, a with
    | .inl (some dst), .send e _ => e.1 = i ∧ e.2 = dst
    | .inl none, .internal j () => j = i
    | .inr (), .respond j () => j = i
    | _, _ => False
  nonempty t := by
    rcases t with (o | u)
    · cases o with
      | some dst => exact ⟨.send (i, dst) (.ack 0), rfl, rfl⟩
      | none => exact ⟨.internal i (), rfl⟩
    · cases u; exact ⟨.respond i (), rfl⟩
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
      rcases t with (o | u)
      · cases o with
        | some dst =>
          cases a with
          | send e _ => simp [LocallyControlled, nodeAutomaton, role, PointToPoint.control, completeTopo, ht.1]
          | _ => cases ht
        | none =>
          cases a with
          | internal j u => cases u; simp [LocallyControlled, nodeAutomaton, role, PointToPoint.control, ht]
          | _ => cases ht
      · cases u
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
          | send e _ => simp only at h1 h2; rw [← h1.2, h2.2]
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

noncomputable def tasks (n : Nat) := PointToPoint.tasks (endpoints n) (nodeTaskPartition n)

private lemma node_step_of_exec {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} {a : MutexAct n} {cfg' : MutexConfig n}
    (hEv : r.events.get? k = some (a, cfg')) (i : Fin n) :
    (PointToPoint.role (completeTopo n) (.inl i) a = .absent ∧ node cfg' i = node (r.stateAt k) i) ∨
    (PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent ∧
      (nodeAutomaton n i).step (node (r.stateAt k) i) a (node cfg' i)) := by
  have hStep := (hExec.2 k a cfg' hEv).2 (.inl i)
  by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
  · left; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hStep; exact hStep
  · right; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hStep; exact hStep

private lemma wire_send_of_exec {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} {e : Fin n × Fin n} {m : MutexMsg n} {cfg' : MutexConfig n}
    (hEv : r.events.get? k = some (.send e m, cfg')) :
    wire cfg' e = wire (r.stateAt k) e ++ [m] := by
  have hStep := (hExec.2 k _ cfg' hEv).2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
  rcases hStep with ⟨⟨p, m'⟩, hEq, hSt⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact hSt

private lemma wire_recv_of_exec {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} {e : Fin n × Fin n} {m : MutexMsg n} {cfg' : MutexConfig n}
    (hEv : r.events.get? k = some (.receive e m, cfg')) :
    wire (r.stateAt k) e = m :: wire cfg' e := by
  have hStep := (hExec.2 k _ cfg' hEv).2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
  rcases hStep with ⟨⟨p, m'⟩, hEq, hSt⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact hSt.2

private lemma wire_unchanged_of_exec {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} {a : MutexAct n} {cfg' : MutexConfig n}
    (hEv : r.events.get? k = some (a, cfg')) {e : Fin n × Fin n}
    (hNotSend : ∀ m, a ≠ .send e m) (hNotRecv : ∀ m, a ≠ .receive e m) :
    wire cfg' e = wire (r.stateAt k) e := by
  have hStep := (hExec.2 k a cfg' hEv).2 (.inr e)
  have hAbs : (family (endpoints n) (.inr e)).role a = .absent := by
    cases a with
    | send d m =>
      have hne : d ≠ e := fun h => hNotSend m (by subst h; rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | receive d m =>
      have hne : d ≠ e := fun h => hNotRecv m (by subst h; rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | _ => simp [family, fifo, LabeledFIFO.channel, port]
  simp only [Participates, hAbs, ↓reduceIte] at hStep; exact hStep

/-! ## §2. Clock, `lastSeen`, FIFO Monotonicity & Safety (Mutual Exclusion) -/

lemma mutex_clock_monotone {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (i : Fin n) :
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
      | invoke _ u =>
        cases u; obtain ⟨_, hU⟩ := hSt
        split_ifs at hU with hId
        · rw [hU]; exact Nat.le_succ _
        · rw [hU]
      | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; rw [hU]
      | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]
      | internal _ u => cases u; obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; exact Nat.le_succ _
      | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases m <;> (rw [hU]; dsimp only; exact Nat.le_succ_of_le (le_max_left _ _))

lemma mutex_clock_le_of_le {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (i : Fin n) {a b : Nat} (hab : a ≤ b) :
    (node (r.stateAt a) i).clock ≤ (node (r.stateAt b) i).clock := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (mutex_clock_monotone hExec i m)

lemma mutex_lastSeen_monotone {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (i p : Fin n) {a b : Nat} (hab : a ≤ b) :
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
        | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; split_ifs at hU <;> rw [hU]
        | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; rw [hU]
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]
        | internal _ u => cases u; obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]
        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]
        | receive e m =>
          obtain ⟨_, hU⟩ := hSt
          cases m with
          | req _ =>
            rw [hU]; dsimp only
            by_cases hp : p = e.1
            · subst hp; rw [Function.update_self]; exact le_max_left _ _
            · rw [Function.update_of_ne hp]
          | ack _ =>
            rw [hU]; dsimp only
            by_cases hp : p = e.1
            · subst hp; rw [Function.update_self]; exact le_max_left _ _
            · rw [Function.update_of_ne hp]
          | rel _ _ =>
            rw [hU]; dsimp only
            by_cases hp : p = e.1
            · subst hp; rw [Function.update_self]; exact le_max_left _ _
            · rw [Function.update_of_ne hp]

/-- **FIFO Monotonicity Invariant on Inter-Process Channels** (`src ≠ dst`):
1. `lastSeen_dst src ≤ clock_src`,
2. Every message `m ∈ wire (src, dst) ++ outbox_src dst` satisfies `lastSeen_dst src < m.ts ≤ clock_src`,
3. `wire (src, dst) ++ outbox_src dst` is strictly timestamp-increasing. -/
def FIFOMonotoneInv {n : Nat} (cfg : MutexConfig n) : Prop :=
  ∀ src dst : Fin n, src ≠ dst →
    (node cfg dst).lastSeen src ≤ (node cfg src).clock ∧
    (∀ m ∈ wire cfg (src, dst) ++ (node cfg src).outbox dst,
      (node cfg dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg src).clock) ∧
    (wire cfg (src, dst) ++ (node cfg src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts)

theorem lamport_mutex_fifo_monotone {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    FIFOMonotoneInv (r.stateAt k) := by
  induction k with
  | zero =>
    intro src dst _
    have hS : node (r.stateAt 0) src = initState n := hExec.1 (.inl src)
    have hD : node (r.stateAt 0) dst = initState n := hExec.1 (.inl dst)
    have hW : wire (r.stateAt 0) (src, dst) = [] := hExec.1 (.inr (src, dst))
    simp [hS, hD, hW, initState]
  | succ k ih =>
    intro src dst hSD
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih src dst hSD
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      obtain ⟨hLSleC, hMem, hPW⟩ := ih src dst hSD
      have hSameQueue :
          (node (r.stateAt k) src).clock ≤ (node cfg' src).clock →
          (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src →
          wire cfg' (src, dst) ++ (node cfg' src).outbox dst =
            wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst →
          (node cfg' dst).lastSeen src ≤ (node cfg' src).clock ∧
          (∀ m ∈ wire cfg' (src, dst) ++ (node cfg' src).outbox dst,
            (node cfg' dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg' src).clock) ∧
          (wire cfg' (src, dst) ++ (node cfg' src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
        intro hClk hLS hQ
        rw [hLS, hQ]
        exact ⟨le_trans hLSleC hClk, fun m hm => ⟨(hMem m hm).1, le_trans (hMem m hm).2 hClk⟩, hPW⟩
      have hAppendNew : ∀ mNew : MutexMsg n,
          (node (r.stateAt k) src).clock < mNew.ts →
          mNew.ts = (node cfg' src).clock →
          (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src →
          wire cfg' (src, dst) ++ (node cfg' src).outbox dst =
            (wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst) ++ [mNew] →
          (node cfg' dst).lastSeen src ≤ (node cfg' src).clock ∧
          (∀ m ∈ wire cfg' (src, dst) ++ (node cfg' src).outbox dst,
            (node cfg' dst).lastSeen src < m.ts ∧ m.ts ≤ (node cfg' src).clock) ∧
          (wire cfg' (src, dst) ++ (node cfg' src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
        intro mNew hLt hEqClk hLS hQ
        rw [hLS, hQ, ← hEqClk]
        refine ⟨le_trans hLSleC (Nat.le_of_lt hLt), ?_, ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with hOld | hSingle
          · exact ⟨(hMem m hOld).1, le_trans (hMem m hOld).2 (Nat.le_of_lt hLt)⟩
          · rw [List.mem_singleton.mp hSingle]; exact ⟨Nat.lt_of_le_of_lt hLSleC hLt, le_rfl⟩
        · rw [List.pairwise_append]
          refine ⟨hPW, List.pairwise_singleton _ _, ?_⟩
          intro m1 hm1 m2 hm2
          rw [List.mem_singleton.mp hm2]
          exact Nat.lt_of_le_of_lt (hMem m1 hm1).2 hLt
      cases a with
      | invoke u x =>
        cases x
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, hU⟩
          · rw [hEq]
          · split_ifs at hU <;> rw [hU]
        by_cases hu : u = src
        · subst u
          rcases node_step_of_exec hExec hEv src with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
          · simp [role, PointToPoint.control, listener] at hAbs
          · split_ifs at hU with hId
            · apply hAppendNew (.req ⟨(node (r.stateAt k) src).clock + 1, src⟩)
              · exact Nat.lt_succ_self _
              · rw [hU]; rfl
              · exact hLS
              · rw [hW, hU]; simp [Ne.symm hSD, List.append_assoc]
            · exact hSameQueue (by rw [hU]) hLS (by rw [hW, hU])
        · rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hEqU, _⟩
          · exact hSameQueue (by rw [hEq]) hLS (by rw [hW, hEq])
          · exact absurd hEqU hu
      | respond u y =>
        cases y
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hS : (node cfg' src).clock = (node (r.stateAt k) src).clock ∧
            (node cfg' src).outbox dst = (node (r.stateAt k) src).outbox dst := by
          rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl⟩
        have hD : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        exact hSameQueue (by rw [hS.1]) hD (by rw [hW, hS.2])
      | stop _ =>
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hEqS : node cfg' src = node (r.stateAt k) src := by
          rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        have hEqD : node cfg' dst = node (r.stateAt k) dst := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        exact hSameQueue (by rw [hEqS]) (by rw [hEqD]) (by rw [hW, hEqS])
      | internal u d =>
        cases d
        have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
          rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, hU⟩
          · rw [hEq]
          · rw [hU]
        by_cases hu : u = src
        · subst u
          rcases node_step_of_exec hExec hEv src with ⟨hAbs, _⟩ | ⟨_, _, _, req, _, _, hU⟩
          · simp [role, PointToPoint.control] at hAbs
          · apply hAppendNew (.rel ((node (r.stateAt k) src).clock + 1) req)
            · exact Nat.lt_succ_self _
            · rw [hU]; rfl
            · exact hLS
            · rw [hW, hU]; simp [Ne.symm hSD, List.append_assoc]
        · rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hEqU, _⟩
          · exact hSameQueue (by rw [hEq]) hLS (by rw [hW, hEq])
          · exact absurd hEqU hu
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
            rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hSrc, _, _, hU⟩
            · rw [hEq]; exact ⟨rfl, rfl⟩
            · have hNeDst : e.2 ≠ dst := fun h2 => he (Prod.ext hSrc h2)
              rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hNeDst)]; exact ⟨rfl, rfl⟩
          exact hSameQueue (by rw [hS.1]) hLS (by rw [hW, hS.2])
      | receive e m =>
        by_cases he : e = (src, dst)
        · subst he
          have hW := wire_recv_of_exec hExec hEv
          rcases node_step_of_exec hExec hEv dst with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
          · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
          · have hEqS : node cfg' src = node (r.stateAt k) src := by
              rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hDstEq, _⟩
              · exact hEq
              · exact absurd hDstEq.symm hSD
            have hHeadMem : m ∈ wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst := by
              rw [hW]; exact List.mem_cons_self
            have hM := hMem m hHeadMem
            have hTailPW : (wire cfg' (src, dst) ++ (node (r.stateAt k) src).outbox dst).Pairwise (fun m1 m2 => m1.ts < m2.ts) := by
              rw [hW, List.cons_append, List.pairwise_cons] at hPW; exact hPW.2
            have hTailGt : ∀ x ∈ wire cfg' (src, dst) ++ (node (r.stateAt k) src).outbox dst, m.ts < x.ts := by
              rw [hW, List.cons_append, List.pairwise_cons] at hPW; exact hPW.1
            have hNewLS : (node cfg' dst).lastSeen src = m.ts := by
              cases m with
              | req r0 => rw [hU]; dsimp only [MutexMsg.ts] at hM ⊢; rw [Function.update_self]; exact max_eq_right (Nat.le_of_lt hM.1)
              | ack t0 => rw [hU]; dsimp only [MutexMsg.ts] at hM ⊢; rw [Function.update_self]; exact max_eq_right (Nat.le_of_lt hM.1)
              | rel t0 _ => rw [hU]; dsimp only [MutexMsg.ts] at hM ⊢; rw [Function.update_self]; exact max_eq_right (Nat.le_of_lt hM.1)
            rw [hEqS, hNewLS]
            refine ⟨hM.2, ?_, hTailPW⟩
            intro x hx
            exact ⟨hTailGt x hx, (hMem x (by rw [hW]; exact List.mem_cons_of_mem _ hx)).2⟩
        · have hW := wire_unchanged_of_exec hExec hEv (e := (src, dst)) (fun _ h => by cases h) (fun _ h => he (by injection h))
          have hLS : (node cfg' dst).lastSeen src = (node (r.stateAt k) dst).lastSeen src := by
            rcases node_step_of_exec hExec hEv dst with ⟨_, hEq⟩ | ⟨_, hDstEq, hU⟩
            · rw [hEq]
            · have hNeSrc : e.1 ≠ src := fun h1 => he (Prod.ext h1 hDstEq)
              cases m <;> (rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hNeSrc)])
          by_cases hE2 : e.2 = src
          · rcases node_step_of_exec hExec hEv src with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
            · simp [role, PointToPoint.control, listener, completeTopo, hE2] at hAbs
            · cases m with
              | req req0 =>
                by_cases hE1 : e.1 = dst
                · apply hAppendNew (.ack (max (node (r.stateAt k) src).clock req0.ts + 1))
                  · exact Nat.lt_succ_of_le (le_max_left _ _)
                  · rw [hU]; rfl
                  · exact hLS
                  · rw [hW, hU]; dsimp only; rw [hE1, Function.update_self, ← List.append_assoc]
                    congr 1
                · exact hSameQueue (by rw [hU]; exact Nat.le_succ_of_le (le_max_left _ _)) hLS
                    (by rw [hW, hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hE1)])
              | ack _ => exact hSameQueue (by rw [hU]; exact Nat.le_succ_of_le (le_max_left _ _)) hLS (by rw [hW, hU])
              | rel _ _ => exact hSameQueue (by rw [hU]; exact Nat.le_succ_of_le (le_max_left _ _)) hLS (by rw [hW, hU])
          · have hEqS : node cfg' src = node (r.stateAt k) src := by
              rcases node_step_of_exec hExec hEv src with ⟨_, hEq⟩ | ⟨_, hDstEq, _⟩
              · exact hEq
              · exact absurd hDstEq hE2
            exact hSameQueue (by rw [hEqS]) hLS (by rw [hW, hEqS])

/-! ### Active Request Invariant & Mutual Exclusion (`lamport_mutex_safety`) -/

/-- **Message Provenance & Clock Bound Invariant**:
Every message on any channel `(src, dst)` satisfies `src ≠ dst`, and every `.req req` or `.rel t req`
has `req.origin = src ∧ req.ts ≤ clock_src`. Also every `req ∈ pending_dst` has `req.ts ≤ clock_{req.origin}`. -/
def MsgBoundInv {n : Nat} (cfg : MutexConfig n) : Prop :=
  (∀ src dst : Fin n, ∀ m ∈ wire cfg (src, dst) ++ (node cfg src).outbox dst,
    src ≠ dst ∧
    (match m with
     | .req req => req.origin = src ∧ req.ts ≤ (node cfg src).clock
     | .ack _ => True
     | .rel t req => req.origin = src ∧ req.ts < t ∧ req.ts ≤ (node cfg src).clock)) ∧
  (∀ dst : Fin n, ∀ req ∈ (node cfg dst).pending, req.ts ≤ (node cfg req.origin).clock) ∧
  (∀ i : Fin n, ∀ req, (node cfg i).myReq = some req → req.origin = i ∧ req.ts ≤ (node cfg i).clock)

private lemma lamport_mutex_msg_bound {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    MsgBoundInv (r.stateAt k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro src dst m hm
      have hS : node (r.stateAt 0) src = initState n := hExec.1 (.inl src)
      have hW : wire (r.stateAt 0) (src, dst) = [] := hExec.1 (.inr (src, dst))
      simp [hS, hW, initState] at hm
    · intro dst req hr
      have hD : node (r.stateAt 0) dst = initState n := hExec.1 (.inl dst)
      simp [hD, initState] at hr
    · intro i req hr
      have hI : node (r.stateAt 0) i = initState n := hExec.1 (.inl i)
      simp [hI, initState] at hr
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      dsimp only [MsgBoundInv]
      simp only [Path.stateAt, hEv]
      obtain ⟨ihM, ihP, ihR⟩ := ih
      have hClkMono : ∀ p, (node (r.stateAt k) p).clock ≤ (node cfg' p).clock := fun p => by
        have h := mutex_clock_monotone hExec p k; simpa [Path.stateAt, hEv] using h
      have hLiftM : ∀ src dst m, m ∈ wire (r.stateAt k) (src, dst) ++ (node (r.stateAt k) src).outbox dst →
          src ≠ dst ∧
          (match m with
           | .req req => req.origin = src ∧ req.ts ≤ (node cfg' src).clock
           | .ack _ => True
           | .rel t req => req.origin = src ∧ req.ts < t ∧ req.ts ≤ (node cfg' src).clock) := by
        intro src dst m hm
        obtain ⟨hne, hB⟩ := ihM src dst m hm
        refine ⟨hne, ?_⟩
        cases m with
        | req req => exact ⟨hB.1, le_trans hB.2 (hClkMono src)⟩
        | ack _ => trivial
        | rel t req => exact ⟨hB.1, hB.2.1, le_trans hB.2.2 (hClkMono src)⟩
      cases a with
      | invoke u x =>
        cases x
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt k) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            refine ⟨?_, ?_, ?_⟩
            · intro src dst m hm
              rw [hW] at hm
              by_cases hs : src = u
              · subst hs; rw [hU] at hm; dsimp only at hm
                by_cases hd : dst = src
                · subst hd; simp only [↓reduceIte] at hm; exact hLiftM dst dst m hm
                · simp only [hd, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hOld | rfl
                  · exact hLiftM src dst m (List.mem_append.mpr hOld)
                  · exact ⟨Ne.symm hd, rfl, by rw [hU]⟩
              · rw [hOther _ hs] at hm; exact hLiftM src dst m hm
            · intro dst req hr
              by_cases hd : dst = u
              · subst hd; rw [hU] at hr; dsimp only at hr
                rcases List.mem_append.mp hr with hOld | hNew
                · exact le_trans (ihP dst req hOld) (hClkMono _)
                · rw [List.mem_singleton.mp hNew]; rw [hU]
              · rw [hOther _ hd] at hr; exact le_trans (ihP dst req hr) (hClkMono _)
            · intro i req hr
              by_cases hi : i = u
              · subst hi; rw [hU] at hr; injection hr with hEq; subst hEq; exact ⟨rfl, by rw [hU]⟩
              · rw [hOther _ hi] at hr; exact ⟨(ihR i req hr).1, le_trans (ihR i req hr).2 (hClkMono i)⟩
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            exact ⟨by simpa [hAll, hW] using ihM, by simpa [hAll] using ihP, by simpa [hAll] using ihR⟩
      | respond u y =>
        cases y
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hPres : ∀ v, (node cfg' v).outbox = (node (r.stateAt k) v).outbox ∧
            (node cfg' v).pending = (node (r.stateAt k) v).pending ∧
            (node cfg' v).myReq = (node (r.stateAt k) v).myReq := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl, rfl⟩
        exact ⟨fun s d m hm => hLiftM s d m (by rw [hW, (hPres s).1] at hm; exact hm),
               fun d req hr => le_trans (ihP d req (by rw [(hPres d).2.1] at hr; exact hr)) (hClkMono _),
               fun i req hr => ⟨(ihR i req (by rw [(hPres i).2.2] at hr; exact hr)).1,
                 le_trans (ihR i req (by rw [(hPres i).2.2] at hr; exact hr)).2 (hClkMono i)⟩⟩
      | stop _ =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        exact ⟨by simpa [hN, hW] using ihM, by simpa [hN] using ihP, by simpa [hN] using ihR⟩
      | internal u d =>
        cases d
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, req0, hMy0, hOrg0, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          refine ⟨?_, ?_, ?_⟩
          · intro src dst m hm
            rw [hW] at hm
            by_cases hs : src = u
            · subst hs; rw [hU] at hm; dsimp only at hm
              by_cases hd : dst = src
              · subst hd; simp only [↓reduceIte] at hm; exact hLiftM dst dst m hm
              · simp only [hd, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hm
                rcases hm with hOld | rfl
                · exact hLiftM src dst m (List.mem_append.mpr hOld)
                · exact ⟨Ne.symm hd, hOrg0, Nat.lt_succ_of_le (ihR src req0 hMy0).2, le_trans (ihR src req0 hMy0).2 (hClkMono src)⟩
            · rw [hOther _ hs] at hm; exact hLiftM src dst m hm
          · intro dst req hr
            by_cases hd : dst = u
            · subst hd; rw [hU] at hr; dsimp only at hr
              exact le_trans (ihP dst req (List.mem_filter.mp hr).1) (hClkMono _)
            · rw [hOther _ hd] at hr; exact le_trans (ihP dst req hr) (hClkMono _)
          · intro i req hr
            by_cases hi : i = u
            · subst hi; rw [hU] at hr; cases hr
            · rw [hOther _ hi] at hr; exact ⟨(ihR i req hr).1, le_trans (ihR i req hr).2 (hClkMono i)⟩
      | send e m =>
        have hW := wire_send_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          have hQEq : ∀ s d, wire cfg' (s, d) ++ (node cfg' s).outbox d =
              wire (r.stateAt k) (s, d) ++ (node (r.stateAt k) s).outbox d := by
            intro s d
            by_cases hsd : (s, d) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB, List.append_assoc]; rfl
            · rw [hOtherW _ hsd]
              by_cases hs : s = e.1
              · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          have hPres : ∀ v, (node cfg' v).pending = (node (r.stateAt k) v).pending ∧
              (node cfg' v).myReq = (node (r.stateAt k) v).myReq := fun v => by
            by_cases hv : v = e.1
            · subst hv; rw [hU]; exact ⟨rfl, rfl⟩
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl⟩
          exact ⟨fun s d m' hm => hLiftM s d m' (by rw [hQEq] at hm; exact hm),
                 fun d req hr => le_trans (ihP d req (by rw [(hPres d).1] at hr; exact hr)) (hClkMono _),
                 fun i req hr => ⟨(ihR i req (by rw [(hPres i).2] at hr; exact hr)).1,
                   le_trans (ihR i req (by rw [(hPres i).2] at hr; exact hr)).2 (hClkMono i)⟩⟩
      | receive e m =>
        have hW := wire_recv_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hInE : m ∈ wire (r.stateAt k) e ++ (node (r.stateAt k) e.1).outbox e.2 := by
            rw [hW]; exact List.mem_cons_self
          have hEM := ihM e.1 e.2 m hInE
          refine ⟨?_, ?_, ?_⟩
          · intro src dst m' hm
            have hWsub : ∀ x ∈ wire cfg' (src, dst), x ∈ wire (r.stateAt k) (src, dst) := by
              intro x hx
              by_cases hEq : (src, dst) = e
              · rw [hEq, hW]; exact List.mem_cons_of_mem _ (hEq ▸ hx)
              · rw [hOtherW _ hEq] at hx; exact hx
            rcases List.mem_append.mp hm with hInW | hInOB
            · exact hLiftM src dst m' (List.mem_append_left _ (hWsub m' hInW))
            · by_cases hs : src = e.2
              · subst hs
                cases m with
                | req req0 =>
                  rw [hU] at hInOB; dsimp only at hInOB
                  by_cases hd : dst = e.1
                  · subst hd; rw [Function.update_self, List.mem_append, List.mem_singleton] at hInOB
                    rcases hInOB with hOld | rfl
                    · exact hLiftM e.2 e.1 m' (List.mem_append_right _ hOld)
                    · exact ⟨hEM.1.symm, trivial⟩
                  · rw [Function.update_of_ne hd] at hInOB
                    exact hLiftM e.2 dst m' (List.mem_append_right _ hInOB)
                | ack _ => rw [hU] at hInOB; exact hLiftM e.2 dst m' (List.mem_append_right _ hInOB)
                | rel _ _ => rw [hU] at hInOB; exact hLiftM e.2 dst m' (List.mem_append_right _ hInOB)
              · rw [hOtherN _ hs] at hInOB; exact hLiftM src dst m' (List.mem_append_right _ hInOB)
          · intro dst req hr
            by_cases hd : dst = e.2
            · subst hd
              cases m with
              | req req0 =>
                rw [hU] at hr; dsimp only at hr
                rcases List.mem_append.mp hr with hOld | hNew
                · exact le_trans (ihP e.2 req hOld) (hClkMono _)
                · rw [List.mem_singleton.mp hNew]; rw [hEM.2.1]; exact le_trans hEM.2.2 (hClkMono _)
              | ack _ => rw [hU] at hr; exact le_trans (ihP e.2 req hr) (hClkMono _)
              | rel _ _ => rw [hU] at hr; exact le_trans (ihP e.2 req (List.mem_filter.mp hr).1) (hClkMono _)
            · rw [hOtherN _ hd] at hr; exact le_trans (ihP dst req hr) (hClkMono _)
          · intro i req hr
            have hMy : (node cfg' i).myReq = (node (r.stateAt k) i).myReq := by
              by_cases hi : i = e.2
              · subst hi; cases m <;> rw [hU]
              · rw [hOtherN _ hi]
            rw [hMy] at hr
            exact ⟨(ihR i req hr).1, le_trans (ihR i req hr).2 (hClkMono i)⟩

/-- **Active Request & Mutual Exclusion Invariant**:
At every step `k`:
1. `phase = .idle ↔ myReq = none`, and if `myReq = some req` then `req.origin = i`, `req ∈ pending_i`,
   and for every peer `j ≠ i`:
   - `.req req ∈ outbox_i j ∨ .req req ∈ wire (i, j) ∨ req ∈ pending_j`, AND
   - NO `.rel t req` is in `outbox_i j` or `wire (i, j)`.
2. If `phase_i = .critical` with `myReq_i = some ri`, then for all `p ≠ i`, `ri.ts < clock_p`,
   and for all `j ≠ i` with `myReq_j = some rj`, `reqLt ri rj`. -/
def ActiveInv {n : Nat} (cfg : MutexConfig n) : Prop :=
  (∀ i : Fin n,
    ((node cfg i).phase = .idle ↔ (node cfg i).myReq = none) ∧
    (∀ req, (node cfg i).myReq = some req →
      req.origin = i ∧ req ∈ (node cfg i).pending ∧
      ∀ j : Fin n, j ≠ i →
        (.req req ∈ (node cfg i).outbox j ∨ .req req ∈ wire cfg (i, j) ∨ req ∈ (node cfg j).pending) ∧
        (∀ t, .rel t req ∉ (node cfg i).outbox j ∧ .rel t req ∉ wire cfg (i, j)))) ∧
  (∀ i : Fin n, ∀ ri, (node cfg i).phase = .critical → (node cfg i).myReq = some ri →
    (∀ p : Fin n, p ≠ i → ri.ts < (node cfg p).clock) ∧
    (∀ j : Fin n, j ≠ i → ∀ rj, (node cfg j).myReq = some rj → reqLt ri rj))

theorem lamport_mutex_active_invariant {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    ActiveInv (r.stateAt k) := by
  induction k with
  | zero =>
    constructor
    · intro i
      have h0 : node (r.stateAt 0) i = initState n := hExec.1 (.inl i)
      simp [h0, initState]
    · intro i ri hC _
      have h0 : node (r.stateAt 0) i = initState n := hExec.1 (.inl i)
      simp [h0, initState] at hC
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      dsimp only [ActiveInv]
      simp only [Path.stateAt, hEv]
      obtain ⟨ih1, ih2⟩ := ih
      have hFIFO := lamport_mutex_fifo_monotone hExec k
      have hMB := lamport_mutex_msg_bound hExec k
      have hClkMono : ∀ p, (node (r.stateAt k) p).clock ≤ (node cfg' p).clock := fun p => by
        have h := mutex_clock_monotone hExec p k; simpa [Path.stateAt, hEv] using h
      cases a with
      | invoke u x =>
        cases x
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt k) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            constructor
            · intro i
              by_cases hi : i = u
              · subst hi
                rw [hU]; dsimp only
                refine ⟨by simp, ?_⟩
                intro req hReq; injection hReq with hEq; subst hEq
                refine ⟨rfl, List.mem_append_right _ List.mem_cons_self, ?_⟩
                intro j hji
                refine ⟨Or.inl (by simp [hji]), fun t => ⟨?_, ?_⟩⟩
                · intro hIn
                  simp only [hji, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn
                  rcases hIn with hOld | hEqM
                  · have hLe := (hMB.1 i j _ (List.mem_append_right _ hOld)).2.2.2
                    dsimp only at hLe; omega
                  · cases hEqM
                · rw [hW]; intro hIn
                  have hLe := (hMB.1 i j _ (List.mem_append_left _ hIn)).2.2.2
                  dsimp only at hLe; omega
              · rw [hOther _ hi]
                refine ⟨(ih1 i).1, ?_⟩
                intro req hReq
                obtain ⟨hOrg, hInSelf, hPeers⟩ := (ih1 i).2 req hReq
                refine ⟨hOrg, hInSelf, ?_⟩
                intro j hji
                obtain ⟨hPres, hNoRel⟩ := hPeers j hji
                refine ⟨?_, fun t => by rw [hW]; exact hNoRel t⟩
                rcases hPres with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl (by rw [hW]; exact h2))
                · right; right
                  by_cases hju : j = u
                  · subst hju; rw [hU]; exact List.mem_append_left _ h3
                  · rw [hOther _ hju]; exact h3
            · intro i ri hC hRi
              have hi : i ≠ u := by intro h; subst h; rw [hU] at hC; cases hC
              rw [hOther _ hi] at hC hRi
              obtain ⟨hCts, hOrd⟩ := ih2 i ri hC hRi
              refine ⟨fun p hpi => Nat.lt_of_lt_of_le (hCts p hpi) (hClkMono p), ?_⟩
              intro j hji rj hRj
              by_cases hju : j = u
              · subst hju
                rw [hU] at hRj; injection hRj with hEq; subst hEq
                exact Or.inl (Nat.lt_succ_of_le (Nat.le_of_lt (hCts j hji)))
              · rw [hOther _ hju] at hRj
                exact hOrd j hji rj hRj
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            simpa [hAll, hW] using ⟨ih1, ih2⟩
      | respond u y =>
        cases y
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hTryU, reqU, hMyU, hOrgU, hAckU, hMinU, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          have hPres : ∀ v, (node cfg' v).outbox = (node (r.stateAt k) v).outbox ∧
              (node cfg' v).pending = (node (r.stateAt k) v).pending ∧
              (node cfg' v).myReq = (node (r.stateAt k) v).myReq ∧
              (node cfg' v).clock = (node (r.stateAt k) v).clock := fun v => by
            by_cases hv : v = u
            · subst hv; rw [hU]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [hOther _ hv]; exact ⟨rfl, rfl, rfl, rfl⟩
          constructor
          · intro i
            constructor
            · by_cases hi : i = u
              · subst hi; rw [hU]; simp [hMyU]
              · rw [hOther _ hi]; exact (ih1 i).1
            · intro req hReq
              rw [(hPres i).2.2.1] at hReq
              obtain ⟨hOrg, hInS, hPeers⟩ := (ih1 i).2 req hReq
              refine ⟨hOrg, by rw [(hPres i).2.1]; exact hInS, ?_⟩
              intro j hji
              obtain ⟨hP, hNR⟩ := hPeers j hji
              rw [(hPres i).1, (hPres j).2.1, hW]
              exact ⟨hP, hNR⟩
          · intro i ri hC hRi
            by_cases hi : i = u
            · subst hi
              rw [hU] at hRi; dsimp only at hRi; rw [hMyU] at hRi; injection hRi with hEq; subst reqU
              refine ⟨?_, ?_⟩
              · intro p hpi
                rw [(hPres p).2.2.2]
                exact Nat.lt_of_lt_of_le (hAckU p hpi) (hFIFO p i hpi).1
              · intro j hji rj hRj
                rw [(hPres j).2.2.1] at hRj
                by_cases hTs : rj.ts ≤ ri.ts
                · -- Since `rj.ts ≤ ri.ts < lastSeen_i j`, `.req rj` cannot be in `outbox_j i` or `wire (j, i)`!
                  obtain ⟨hOrgJ, _, hPeersJ⟩ := (ih1 j).2 rj hRj
                  have hPresJ := (hPeersJ i hji.symm).1
                  have hLtLS : rj.ts < (node (r.stateAt k) i).lastSeen j :=
                    Nat.lt_of_le_of_lt hTs (hAckU j hji)
                  have hInPend : rj ∈ (node (r.stateAt k) i).pending := by
                    rcases hPresJ with hOB | hWr | hPend
                    · exfalso
                      have hGt := (hFIFO j i hji).2.1 (.req rj) (List.mem_append_right _ hOB)
                      exact Nat.lt_asymm hLtLS hGt.1
                    · exfalso
                      have hGt := (hFIFO j i hji).2.1 (.req rj) (List.mem_append_left _ hWr)
                      exact Nat.lt_asymm hLtLS hGt.1
                    · exact hPend
                  have hNe : rj ≠ ri := fun h => hji (by rw [← hOrgJ, h, hOrgU])
                  exact hMinU rj hInPend hNe
                · exact Or.inl (Nat.lt_of_not_ge hTs)
            · rw [hOther _ hi] at hC hRi
              obtain ⟨hCts, hOrd⟩ := ih2 i ri hC hRi
              exact ⟨fun p hpi => by rw [(hPres p).2.2.2]; exact hCts p hpi,
                     fun j hji rj hRj => hOrd j hji rj (by rw [(hPres j).2.2.1] at hRj; exact hRj)⟩
      | stop _ =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        simpa [hN, hW] using ⟨ih1, ih2⟩
      | internal u d =>
        cases d
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, req0, hMy0, hOrg0, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          constructor
          · intro i
            by_cases hi : i = u
            · subst hi; rw [hU]; simp
            · rw [hOther _ hi]
              refine ⟨(ih1 i).1, ?_⟩
              intro req hReq
              obtain ⟨hOrg, hInS, hPeers⟩ := (ih1 i).2 req hReq
              refine ⟨hOrg, hInS, ?_⟩
              intro j hji
              obtain ⟨hP, hNR⟩ := hPeers j hji
              refine ⟨?_, fun t => by rw [hW]; exact hNR t⟩
              rcases hP with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl (by rw [hW]; exact h2))
              · right; right
                by_cases hju : j = u
                · subst hju; rw [hU]; dsimp only; rw [List.mem_filter]
                  have hNeReq : req ≠ req0 := fun h => hi (by rw [← hOrg, h, hOrg0])
                  exact ⟨h3, by simp [hNeReq]⟩
                · rw [hOther _ hju]; exact h3
          · intro i ri hC hRi
            have hi : i ≠ u := by intro h; subst h; rw [hU] at hC; cases hC
            rw [hOther _ hi] at hC hRi
            obtain ⟨hCts, hOrd⟩ := ih2 i ri hC hRi
            refine ⟨fun p hpi => Nat.lt_of_lt_of_le (hCts p hpi) (hClkMono p), ?_⟩
            intro j hji rj hRj
            have hju : j ≠ u := by intro h; subst h; rw [hU] at hRj; cases hRj
            rw [hOther _ hju] at hRj
            exact hOrd j hji rj hRj
      | send e m =>
        have hW := wire_send_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          have hPres : ∀ v, (node cfg' v).phase = (node (r.stateAt k) v).phase ∧
              (node cfg' v).myReq = (node (r.stateAt k) v).myReq ∧
              (node cfg' v).pending = (node (r.stateAt k) v).pending ∧
              (node cfg' v).clock = (node (r.stateAt k) v).clock := fun v => by
            by_cases hv : v = e.1
            · subst hv; rw [hU]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl, rfl, rfl⟩
          have hUnion : ∀ s d m', (m' ∈ (node cfg' s).outbox d ∨ m' ∈ wire cfg' (s, d)) ↔
              (m' ∈ (node (r.stateAt k) s).outbox d ∨ m' ∈ wire (r.stateAt k) (s, d)) := by
            intro s d m'
            by_cases hsd : (s, d) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB]
              simp only [List.mem_cons, List.mem_append]
              tauto
            · rw [hOtherW _ hsd]
              by_cases hs : s = e.1
              · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          constructor
          · intro i
            rw [(hPres i).1, (hPres i).2.1]
            refine ⟨(ih1 i).1, ?_⟩
            intro req hReq
            obtain ⟨hOrg, hInS, hPeers⟩ := (ih1 i).2 req hReq
            refine ⟨hOrg, by rw [(hPres i).2.2.1]; exact hInS, ?_⟩
            intro j hji
            obtain ⟨hP, hNR⟩ := hPeers j hji
            refine ⟨?_, fun t => ?_⟩
            · rw [(hPres j).2.2.1]
              rcases hP with h1 | h2 | h3
              · rcases (hUnion i j (.req req)).mpr (Or.inl h1) with ha | hb
                · exact Or.inl ha
                · exact Or.inr (Or.inl hb)
              · rcases (hUnion i j (.req req)).mpr (Or.inr h2) with ha | hb
                · exact Or.inl ha
                · exact Or.inr (Or.inl hb)
              · exact Or.inr (Or.inr h3)
            · constructor
              · intro hIn; rcases (hUnion i j (.rel t req)).mp (Or.inl hIn) with ha | hb
                · exact (hNR t).1 ha
                · exact (hNR t).2 hb
              · intro hIn; rcases (hUnion i j (.rel t req)).mp (Or.inr hIn) with ha | hb
                · exact (hNR t).1 ha
                · exact (hNR t).2 hb
          · intro i ri hC hRi
            rw [(hPres i).1] at hC; rw [(hPres i).2.1] at hRi
            obtain ⟨hCts, hOrd⟩ := ih2 i ri hC hRi
            exact ⟨fun p hpi => by rw [(hPres p).2.2.2]; exact hCts p hpi,
                   fun j hji rj hRj => hOrd j hji rj (by rw [(hPres j).2.1] at hRj; exact hRj)⟩
      | receive e m =>
        have hW := wire_recv_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hPres : ∀ v, (node cfg' v).phase = (node (r.stateAt k) v).phase ∧
              (node cfg' v).myReq = (node (r.stateAt k) v).myReq := fun v => by
            by_cases hv : v = e.2
            · subst hv; cases m <;> (rw [hU]; exact ⟨rfl, rfl⟩)
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl⟩
          have hInE : m ∈ wire (r.stateAt k) e ++ (node (r.stateAt k) e.1).outbox e.2 := by
            rw [hW]; exact List.mem_cons_self
          have hEM := hMB.1 e.1 e.2 m hInE
          constructor
          · intro i
            rw [(hPres i).1, (hPres i).2]
            refine ⟨(ih1 i).1, ?_⟩
            intro req hReq
            obtain ⟨hOrg, hInS, hPeers⟩ := (ih1 i).2 req hReq
            refine ⟨hOrg, ?_, ?_⟩
            · by_cases hi : i = e.2
              · subst hi
                cases m with
                | req _ => rw [hU]; exact List.mem_append_left _ hInS
                | ack _ => rw [hU]; exact hInS
                | rel t reqRel =>
                  rw [hU]; dsimp only; rw [List.mem_filter]
                  have hNe : req ≠ reqRel := fun h => hEM.1 (by rw [← hEM.2.1, ← h, hOrg])
                  exact ⟨hInS, by simp [hNe]⟩
              · rw [hOtherN _ hi]; exact hInS
            · intro j hji
              obtain ⟨hP, hNR⟩ := hPeers j hji
              have hNoRelNew : ∀ t, .rel t req ∉ (node cfg' i).outbox j ∧ .rel t req ∉ wire cfg' (i, j) := by
                intro t
                constructor
                · by_cases hi : i = e.2
                  · subst hi
                    cases m with
                    | req _ =>
                      rw [hU]; dsimp only
                      by_cases hj : j = e.1
                      · subst hj; rw [Function.update_self, List.mem_append, List.mem_singleton]
                        rintro (hOld | hEq)
                        · exact (hNR t).1 hOld
                        · cases hEq
                      · rw [Function.update_of_ne hj]; exact (hNR t).1
                    | ack _ => rw [hU]; exact (hNR t).1
                    | rel _ _ => rw [hU]; exact (hNR t).1
                  · rw [hOtherN _ hi]; exact (hNR t).1
                · by_cases hij : (i, j) = e
                  · rw [hij]; intro hIn; exact (hNR t).2 (by rw [hij, hW]; exact List.mem_cons_of_mem _ hIn)
                  · rw [hOtherW _ hij]; exact (hNR t).2
              refine ⟨?_, hNoRelNew⟩
              rcases hP with hOB | hWr | hPend
              · left
                by_cases hi : i = e.2
                · subst hi
                  cases m with
                  | req _ =>
                    rw [hU]; dsimp only
                    by_cases hj : j = e.1
                    · subst hj; rw [Function.update_self]; exact List.mem_append_left _ hOB
                    · rw [Function.update_of_ne hj]; exact hOB
                  | ack _ => rw [hU]; exact hOB
                  | rel _ _ => rw [hU]; exact hOB
                · rw [hOtherN _ hi]; exact hOB
              · by_cases hij : (i, j) = e
                · rw [hij, hW] at hWr
                  rcases List.mem_cons.mp hWr with hEqM | hTail
                  · right; right
                    have hjEq : j = e.2 := congrArg Prod.snd hij
                    rw [hjEq]; cases hEqM; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
                  · right; left; rw [hij]; exact hTail
                · right; left; rw [hOtherW _ hij]; exact hWr
              · right; right
                by_cases hj : j = e.2
                · subst hj
                  cases m with
                  | req _ => rw [hU]; exact List.mem_append_left _ hPend
                  | ack _ => rw [hU]; exact hPend
                  | rel t reqRel =>
                    rw [hU]; dsimp only; rw [List.mem_filter]
                    have hNe : req ≠ reqRel := by
                      intro hEq; subst hEq
                      have hEi : e.1 = i := by rw [← hOrg]; exact hEM.2.1.symm
                      have hEeq : e = (i, e.2) := Prod.ext hEi rfl
                      exact (hNR t).2 (by rw [← hEeq, hW]; exact List.mem_cons_self)
                    exact ⟨hPend, by simp [hNe]⟩
                · rw [hOtherN _ hj]; exact hPend
          · intro i ri hC hRi
            rw [(hPres i).1] at hC; rw [(hPres i).2] at hRi
            obtain ⟨hCts, hOrd⟩ := ih2 i ri hC hRi
            exact ⟨fun p hpi => Nat.lt_of_lt_of_le (hCts p hpi) (hClkMono p),
                   fun j hji rj hRj => hOrd j hji rj (by rw [(hPres j).2] at hRj; exact hRj)⟩

/-- **Lamport Mutual Exclusion Safety Theorem (Lamport 1978; Lynch §20.1.4)**:
At every step `k` of any execution of `LamportMutex.network n`, at most one process is in `.critical`. -/
theorem lamport_mutex_safety {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) {i j : Fin n}
    (hi : (node (r.stateAt k) i).phase = .critical)
    (hj : (node (r.stateAt k) j).phase = .critical) :
    i = j := by
  by_contra hne
  obtain ⟨h1, h2⟩ := lamport_mutex_active_invariant hExec k
  have hMyI : ∃ ri, (node (r.stateAt k) i).myReq = some ri := by
    cases h : (node (r.stateAt k) i).myReq with
    | none => have := (h1 i).1.mpr h; rw [hi] at this; cases this
    | some ri => exact ⟨ri, rfl⟩
  have hMyJ : ∃ rj, (node (r.stateAt k) j).myReq = some rj := by
    cases h : (node (r.stateAt k) j).myReq with
    | none => have := (h1 j).1.mpr h; rw [hj] at this; cases this
    | some rj => exact ⟨rj, rfl⟩
  obtain ⟨ri, hRi⟩ := hMyI
  obtain ⟨rj, hRj⟩ := hMyJ
  exact reqLt_asymm ((h2 i ri hi hRi).2 j (Ne.symm hne) rj hRj)
    ((h2 j rj hj hRj).2 i hne ri hRi)

/-! ## §3. Message Accounting for Attempts and Completed Cycles -/

/-- Number of attempts started by an idle process invoking in steps `[0, k)`. -/
def numEntries {n : Nat} (r : Path (MutexConfig n) (MutexAct n)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    numEntries r k +
      match r.events.get? k with
      | some (.invoke u (), _) => if (node (r.stateAt k) u).phase = .idle then 1 else 0
      | _ => 0

/-- Number of critical-section exits (`internal u ()`) in steps `[0, k)`. -/
def numExits {n : Nat} (r : Path (MutexConfig n) (MutexAct n)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    numExits r k +
      match r.events.get? k with
      | some (.internal _ (), _) => 1
      | _ => 0

/-- Number of `.receive _ (.req _)` events in steps `[0, k)`. -/
def numRecvReqs {n : Nat} (r : Path (MutexConfig n) (MutexAct n)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    numRecvReqs r k +
      match r.events.get? k with
      | some (.receive _ (.req _), _) => 1
      | _ => 0

/-- Total number of `.send` events in steps `[0, k)`. -/
def sentMsgs {n : Nat} (r : Path (MutexConfig n) (MutexAct n)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    sentMsgs r k +
      match r.events.get? k with
      | some (.send _ _, _) => 1
      | _ => 0

private def isReqMsg {n : Nat} : MutexMsg n → Bool
  | .req _ => true
  | _ => false

private def activeCount {n : Nat} (cfg : MutexConfig n) : Nat :=
  Finset.univ.sum fun i : Fin n => if (node cfg i).phase = .idle then 0 else 1

/-- Number of protocol packets queued for sending in all process outboxes. -/
def outboxTotal {n : Nat} (cfg : MutexConfig n) : Nat :=
  Finset.univ.sum fun src : Fin n => Finset.univ.sum fun dst : Fin n => ((node cfg src).outbox dst).length

/-- Number of undelivered requests, including requests still in an outbox. -/
def reqInFlight {n : Nat} (cfg : MutexConfig n) : Nat :=
  Finset.univ.sum fun src : Fin n => Finset.univ.sum fun dst : Fin n =>
    ((node cfg src).outbox dst ++ wire cfg (src, dst)).countP isReqMsg

private lemma sum_other_ones {n : Nat} (u : Fin n) :
    (Finset.univ.sum fun dst : Fin n => if dst = u then 0 else 1) = n - 1 := by
  have h1 : (Finset.univ.sum fun dst : Fin n => if dst = u then 0 else 1) +
      (Finset.univ.sum fun dst : Fin n => if dst = u then 1 else 0) =
      Finset.univ.sum fun _ : Fin n => 1 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl
  have h2 : (Finset.univ.sum fun dst : Fin n => if dst = u then 1 else 0) = 1 := by simp
  have h3 : (Finset.univ.sum fun _ : Fin n => (1 : Nat)) = n := by simp
  omega

/-- Conservation of attempts, requests, and sends across every prefix. -/
private lemma mutex_message_conservation {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    numExits r k + activeCount (r.stateAt k) = numEntries r k ∧
    numRecvReqs r k + reqInFlight (r.stateAt k) = (n - 1) * numEntries r k ∧
    sentMsgs r k + outboxTotal (r.stateAt k) =
      (n - 1) * numEntries r k + numRecvReqs r k + (n - 1) * numExits r k := by
  induction k with
  | zero =>
    have hN : ∀ i, node (r.stateAt 0) i = initState n := fun i => hExec.1 (.inl i)
    have hW : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    simp [numEntries, numExits, numRecvReqs, sentMsgs, activeCount, outboxTotal, reqInFlight, hN, hW, initState]
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    cases hEv : r.events.get? k with
    | none =>
      simp only [numEntries, numExits, numRecvReqs, sentMsgs, Path.stateAt, hEv, Nat.add_zero]
      exact ⟨ih1, ih2, ih3⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [numEntries, numExits, numRecvReqs, sentMsgs, Path.stateAt, hEv]
      cases a with
      | invoke u x =>
        cases x
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt k) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            simp only [hId, ↓reduceIte, Nat.add_zero]
            have hAct : activeCount cfg' = activeCount (r.stateAt k) + 1 := by
              unfold activeCount
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              have hSumEq : (Finset.univ.erase u).sum (fun i => if (node cfg' i).phase = .idle then 0 else 1) =
                  (Finset.univ.erase u).sum (fun i => if (node (r.stateAt k) i).phase = .idle then 0 else 1) :=
                Finset.sum_congr rfl fun v hv => by rw [hOther v (Finset.ne_of_mem_erase hv)]
              rw [hSumEq, hU]; simp [hId]; omega
            have hReq : reqInFlight cfg' = reqInFlight (r.stateAt k) + (n - 1) := by
              have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst ++ wire cfg' (src, dst)).countP isReqMsg) (Finset.mem_univ u)).symm
              have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst ++ wire (r.stateAt k) (src, dst)).countP isReqMsg) (Finset.mem_univ u)).symm
              have hSumEq : (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst ++ wire cfg' (src, dst)).countP isReqMsg) =
                  (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst ++ wire (r.stateAt k) (src, dst)).countP isReqMsg) :=
                Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun dst _ => by rw [hOther v (Finset.ne_of_mem_erase hv), hW]
              have hUsum : (Finset.univ.sum fun dst => ((node cfg' u).outbox dst ++ wire cfg' (u, dst)).countP isReqMsg) =
                  (Finset.univ.sum fun dst => ((node (r.stateAt k) u).outbox dst ++ wire (r.stateAt k) (u, dst)).countP isReqMsg) + (n - 1) := by
                rw [← sum_other_ones u, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro dst _
                rw [hU, hW]; dsimp only
                by_cases hd : dst = u
                · simp [hd]
                · simp only [hd, ↓reduceIte, List.countP_append, List.countP_cons, List.countP_nil, isReqMsg]; omega
              unfold reqInFlight; omega
            have hOB : outboxTotal cfg' = outboxTotal (r.stateAt k) + (n - 1) := by
              have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) (Finset.mem_univ u)).symm
              have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) (Finset.mem_univ u)).symm
              have hSumEq : (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) =
                  (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) :=
                Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun dst _ => by rw [hOther v (Finset.ne_of_mem_erase hv)]
              have hUsum : (Finset.univ.sum fun dst => ((node cfg' u).outbox dst).length) =
                  (Finset.univ.sum fun dst => ((node (r.stateAt k) u).outbox dst).length) + (n - 1) := by
                rw [← sum_other_ones u, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro dst _
                rw [hU]; dsimp only; by_cases hd : dst = u <;> simp [hd]
              unfold outboxTotal; omega
            rw [hAct, hReq, hOB, Nat.mul_add, Nat.mul_one]
            omega
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            simp only [hId, ↓reduceIte, Nat.add_zero]
            have h1 : activeCount cfg' = activeCount (r.stateAt k) := by simp [activeCount, hAll]
            have h2 : reqInFlight cfg' = reqInFlight (r.stateAt k) := by simp [reqInFlight, hAll, hW]
            have h3 : outboxTotal cfg' = outboxTotal (r.stateAt k) := by simp [outboxTotal, hAll]
            rw [h1, h2, h3]; exact ⟨ih1, ih2, ih3⟩
      | respond u y =>
        cases y
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hTryU, _, _, _, _, _, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          have hAct : activeCount cfg' = activeCount (r.stateAt k) := by
            apply Finset.sum_congr rfl; intro v _
            by_cases hv : v = u
            · subst hv; rw [hU]; simp [hTryU]
            · rw [hOther v hv]
          have hOB : ∀ v, (node cfg' v).outbox = (node (r.stateAt k) v).outbox := fun v => by
            by_cases hv : v = u
            · subst hv; rw [hU]
            · rw [hOther v hv]
          have h2 : reqInFlight cfg' = reqInFlight (r.stateAt k) := by simp [reqInFlight, hOB, hW]
          have h3 : outboxTotal cfg' = outboxTotal (r.stateAt k) := by simp [outboxTotal, hOB]
          simp only [Nat.add_zero]; rw [hAct, h2, h3]; exact ⟨ih1, ih2, ih3⟩
      | stop _ =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        simp only [Nat.add_zero]
        have h1 : activeCount cfg' = activeCount (r.stateAt k) := by simp [activeCount, hN]
        have h2 : reqInFlight cfg' = reqInFlight (r.stateAt k) := by simp [reqInFlight, hN, hW]
        have h3 : outboxTotal cfg' = outboxTotal (r.stateAt k) := by simp [outboxTotal, hN]
        rw [h1, h2, h3]; exact ⟨ih1, ih2, ih3⟩
      | internal u d =>
        cases d
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hCritU, _, _, _, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          simp only [Nat.add_zero]
          have hAct : activeCount cfg' + 1 = activeCount (r.stateAt k) := by
            unfold activeCount
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            have hSumEq : (Finset.univ.erase u).sum (fun i => if (node cfg' i).phase = .idle then 0 else 1) =
                (Finset.univ.erase u).sum (fun i => if (node (r.stateAt k) i).phase = .idle then 0 else 1) :=
              Finset.sum_congr rfl fun v hv => by rw [hOther v (Finset.ne_of_mem_erase hv)]
            rw [hSumEq, hU]; simp [hCritU]; omega
          have hReq : reqInFlight cfg' = reqInFlight (r.stateAt k) := by
            apply Finset.sum_congr rfl; intro src _
            apply Finset.sum_congr rfl; intro dst _
            rw [hW]
            by_cases hs : src = u
            · subst hs; rw [hU]; dsimp only
              by_cases hd : dst = src <;> simp [hd, List.countP_append, isReqMsg]
            · rw [hOther _ hs]
          have hOB : outboxTotal cfg' = outboxTotal (r.stateAt k) + (n - 1) := by
            have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) (Finset.mem_univ u)).symm
            have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) (Finset.mem_univ u)).symm
            have hSumEq : (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) =
                (Finset.univ.erase u).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) :=
              Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun dst _ => by rw [hOther v (Finset.ne_of_mem_erase hv)]
            have hUsum : (Finset.univ.sum fun dst => ((node cfg' u).outbox dst).length) =
                (Finset.univ.sum fun dst => ((node (r.stateAt k) u).outbox dst).length) + (n - 1) := by
              rw [← sum_other_ones u, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro dst _
              rw [hU]; dsimp only; by_cases hd : dst = u <;> simp [hd]
            unfold outboxTotal; omega
          rw [hReq, hOB, Nat.mul_add, Nat.mul_one]
          omega
      | send e m =>
        have hW := wire_send_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          simp only [Nat.add_zero]
          have hAct : activeCount cfg' = activeCount (r.stateAt k) := by
            apply Finset.sum_congr rfl; intro v _
            by_cases hv : v = e.1
            · subst hv; rw [hU]
            · rw [hOtherN v hv]
          have hReq : reqInFlight cfg' = reqInFlight (r.stateAt k) := by
            apply Finset.sum_congr rfl; intro src _
            apply Finset.sum_congr rfl; intro dst _
            by_cases hsd : (src, dst) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB]
              simp only [List.countP_append, List.countP_cons, List.countP_nil]; omega
            · rw [hOtherW _ hsd]
              by_cases hs : src = e.1
              · subst hs; have hd : dst ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          have hOBtot : outboxTotal cfg' + 1 = outboxTotal (r.stateAt k) := by
            have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) (Finset.mem_univ e.1)).symm
            have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) (Finset.mem_univ e.1)).symm
            have hSum1 : (Finset.univ.erase e.1).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) =
                (Finset.univ.erase e.1).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) :=
              Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun dst _ => by rw [hOtherN v (Finset.ne_of_mem_erase hv)]
            have hSum2 : (Finset.univ.sum fun dst => ((node cfg' e.1).outbox dst).length) + 1 =
                Finset.univ.sum fun dst => ((node (r.stateAt k) e.1).outbox dst).length := by
              have hL2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node cfg' e.1).outbox dst).length) (Finset.mem_univ e.2)).symm
              have hR2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node (r.stateAt k) e.1).outbox dst).length) (Finset.mem_univ e.2)).symm
              have hIn : (Finset.univ.erase e.2).sum (fun dst => ((node cfg' e.1).outbox dst).length) =
                  (Finset.univ.erase e.2).sum (fun dst => ((node (r.stateAt k) e.1).outbox dst).length) :=
                Finset.sum_congr rfl fun dst hdst => by rw [hU]; dsimp only; rw [Function.update_of_ne (Finset.ne_of_mem_erase hdst)]
              have hAt : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
                rw [hU]; dsimp only; rw [Function.update_self, hOB, List.length_cons]
              omega
            unfold outboxTotal; omega
          rw [hAct, hReq]; omega
      | receive e m =>
        have hW := wire_recv_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hAct : activeCount cfg' = activeCount (r.stateAt k) := by
            apply Finset.sum_congr rfl; intro v _
            by_cases hv : v = e.2
            · subst hv; cases m <;> rw [hU]
            · rw [hOtherN v hv]
          cases m with
          | req req0 =>
            simp only [Nat.add_zero]
            have hReq : reqInFlight cfg' + 1 = reqInFlight (r.stateAt k) := by
              have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst ++ wire cfg' (src, dst)).countP isReqMsg) (Finset.mem_univ e.1)).symm
              have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst ++ wire (r.stateAt k) (src, dst)).countP isReqMsg) (Finset.mem_univ e.1)).symm
              have hOutOB : ∀ src dst, ((node cfg' src).outbox dst).countP isReqMsg =
                  ((node (r.stateAt k) src).outbox dst).countP isReqMsg := by
                intro src dst
                by_cases hs : src = e.2
                · subst hs; rw [hU]; dsimp only
                  by_cases hd : dst = e.1
                  · subst hd; rw [Function.update_self, List.countP_append]; simp [isReqMsg]
                  · rw [Function.update_of_ne hd]
                · rw [hOtherN _ hs]
              have hSum1 : (Finset.univ.erase e.1).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst ++ wire cfg' (src, dst)).countP isReqMsg) =
                  (Finset.univ.erase e.1).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst ++ wire (r.stateAt k) (src, dst)).countP isReqMsg) :=
                Finset.sum_congr rfl fun src hsrc => Finset.sum_congr rfl fun dst _ => by
                  have hne : (src, dst) ≠ e := fun h => Finset.ne_of_mem_erase hsrc (congrArg Prod.fst h)
                  simp only [List.countP_append, hOutOB, hOtherW _ hne]
              have hSum2 : (Finset.univ.sum fun dst => ((node cfg' e.1).outbox dst ++ wire cfg' (e.1, dst)).countP isReqMsg) + 1 =
                  Finset.univ.sum fun dst => ((node (r.stateAt k) e.1).outbox dst ++ wire (r.stateAt k) (e.1, dst)).countP isReqMsg := by
                have hL2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node cfg' e.1).outbox dst ++ wire cfg' (e.1, dst)).countP isReqMsg) (Finset.mem_univ e.2)).symm
                have hR2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node (r.stateAt k) e.1).outbox dst ++ wire (r.stateAt k) (e.1, dst)).countP isReqMsg) (Finset.mem_univ e.2)).symm
                have hIn : (Finset.univ.erase e.2).sum (fun dst => ((node cfg' e.1).outbox dst ++ wire cfg' (e.1, dst)).countP isReqMsg) =
                    (Finset.univ.erase e.2).sum (fun dst => ((node (r.stateAt k) e.1).outbox dst ++ wire (r.stateAt k) (e.1, dst)).countP isReqMsg) :=
                  Finset.sum_congr rfl fun dst hdst => by
                    have hne : (e.1, dst) ≠ e := fun h => Finset.ne_of_mem_erase hdst (congrArg Prod.snd h)
                    simp only [List.countP_append, hOutOB, hOtherW _ hne]
                have hE : ((node cfg' e.1).outbox e.2 ++ wire cfg' (e.1, e.2)).countP isReqMsg + 1 =
                    ((node (r.stateAt k) e.1).outbox e.2 ++ wire (r.stateAt k) (e.1, e.2)).countP isReqMsg := by
                  have hE' : (e.1, e.2) = e := Prod.eta e
                  rw [hE']; simp only [List.countP_append, hOutOB, hW, List.countP_cons, isReqMsg, ↓reduceIte]; omega
                omega
              unfold reqInFlight; omega
            have hOB : outboxTotal cfg' = outboxTotal (r.stateAt k) + 1 := by
              have hL := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) (Finset.mem_univ e.2)).symm
              have hR := (Finset.add_sum_erase Finset.univ (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) (Finset.mem_univ e.2)).symm
              have hSum1 : (Finset.univ.erase e.2).sum (fun src => Finset.univ.sum fun dst => ((node cfg' src).outbox dst).length) =
                  (Finset.univ.erase e.2).sum (fun src => Finset.univ.sum fun dst => ((node (r.stateAt k) src).outbox dst).length) :=
                Finset.sum_congr rfl fun src hsrc => Finset.sum_congr rfl fun dst _ => by rw [hOtherN src (Finset.ne_of_mem_erase hsrc)]
              have hSum2 : (Finset.univ.sum fun dst => ((node cfg' e.2).outbox dst).length) =
                  (Finset.univ.sum fun dst => ((node (r.stateAt k) e.2).outbox dst).length) + 1 := by
                have hL2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node cfg' e.2).outbox dst).length) (Finset.mem_univ e.1)).symm
                have hR2 := (Finset.add_sum_erase Finset.univ (fun dst => ((node (r.stateAt k) e.2).outbox dst).length) (Finset.mem_univ e.1)).symm
                have hIn : (Finset.univ.erase e.1).sum (fun dst => ((node cfg' e.2).outbox dst).length) =
                    (Finset.univ.erase e.1).sum (fun dst => ((node (r.stateAt k) e.2).outbox dst).length) :=
                  Finset.sum_congr rfl fun dst hdst => by rw [hU]; dsimp only; rw [Function.update_of_ne (Finset.ne_of_mem_erase hdst)]
                have hAt : ((node cfg' e.2).outbox e.1).length = ((node (r.stateAt k) e.2).outbox e.1).length + 1 := by
                  rw [hU]; dsimp only; rw [Function.update_self, List.length_append, List.length_singleton]
                omega
              unfold outboxTotal; omega
            rw [hAct, hOB]; omega
          | ack _ =>
            simp only [Nat.add_zero]
            have hOB : ∀ v, (node cfg' v).outbox = (node (r.stateAt k) v).outbox := fun v => by
              by_cases hv : v = e.2
              · subst hv; rw [hU]
              · rw [hOtherN v hv]
            have hReq : reqInFlight cfg' = reqInFlight (r.stateAt k) := by
              apply Finset.sum_congr rfl; intro src _
              apply Finset.sum_congr rfl; intro dst _
              simp only [List.countP_append, hOB]
              by_cases hsd : (src, dst) = e
              · rw [hsd, hW, List.countP_cons]; simp [isReqMsg]
              · rw [hOtherW _ hsd]
            have hOBtot : outboxTotal cfg' = outboxTotal (r.stateAt k) := by simp [outboxTotal, hOB]
            rw [hAct, hReq, hOBtot]; exact ⟨ih1, ih2, ih3⟩
          | rel _ _ =>
            simp only [Nat.add_zero]
            have hOB : ∀ v, (node cfg' v).outbox = (node (r.stateAt k) v).outbox := fun v => by
              by_cases hv : v = e.2
              · subst hv; rw [hU]
              · rw [hOtherN v hv]
            have hReq : reqInFlight cfg' = reqInFlight (r.stateAt k) := by
              apply Finset.sum_congr rfl; intro src _
              apply Finset.sum_congr rfl; intro dst _
              simp only [List.countP_append, hOB]
              by_cases hsd : (src, dst) = e
              · rw [hsd, hW, List.countP_cons]; simp [isReqMsg]
              · rw [hOtherW _ hsd]
            have hOBtot : outboxTotal cfg' = outboxTotal (r.stateAt k) := by simp [outboxTotal, hOB]
            rw [hAct, hReq, hOBtot]; exact ⟨ih1, ih2, ih3⟩

/-- **Lamport Mutual Exclusion Message Complexity Bound (Lamport 1978; Lynch §20.1.4)**:
Across any `k`-step prefix of any execution of `LamportMutex.network n`, the total number of
sent messages is at most `3 * (n - 1) * numEntries r k`, charged to effective attempts. -/
theorem lamport_mutex_messages_bound {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    sentMsgs r k ≤ 3 * (n - 1) * numEntries r k := by
  obtain ⟨h1, h2, h3⟩ := mutex_message_conservation hExec k
  have hExLe : numExits r k ≤ numEntries r k := by omega
  have hRecLe : numRecvReqs r k ≤ (n - 1) * numEntries r k := by omega
  have hMulLe : (n - 1) * numExits r k ≤ (n - 1) * numEntries r k := Nat.mul_le_mul_left (n - 1) hExLe
  have hSum : 3 * (n - 1) * numEntries r k =
      (n - 1) * numEntries r k + (n - 1) * numEntries r k + (n - 1) * numEntries r k := by ring
  omega

/-- Exact message conservation for Lamport mutual exclusion:
    `sentMsgs + outboxTotal + reqInFlight = (n - 1) * (2 * numEntries + numExits)`. -/
theorem lamport_mutex_message_accounting {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    sentMsgs r k + outboxTotal (r.stateAt k) + reqInFlight (r.stateAt k) =
      (n - 1) * (2 * numEntries r k + numExits r k) := by
  obtain ⟨_, h2, h3⟩ := mutex_message_conservation hExec k
  have hMul : (n - 1) * (2 * numEntries r k + numExits r k) =
      (n - 1) * numEntries r k + (n - 1) * numEntries r k + (n - 1) * numExits r k := by ring
  omega

/-- A configuration is drained when every process is `.idle` and all outboxes and wires are empty. -/
def IsDrained {n : Nat} (cfg : MutexConfig n) : Prop :=
  (∀ i : Fin n, (node cfg i).phase = .idle) ∧
  (∀ src dst : Fin n, (node cfg src).outbox dst = []) ∧
  (∀ src dst : Fin n, wire cfg (src, dst) = [])

private lemma activeCount_eq_zero_of_drained {n : Nat} {cfg : MutexConfig n} (hDr : IsDrained cfg) :
    activeCount cfg = 0 := by
  unfold activeCount
  apply Finset.sum_eq_zero
  intro i _
  simp [hDr.1 i]

private lemma outboxTotal_eq_zero_of_drained {n : Nat} {cfg : MutexConfig n} (hDr : IsDrained cfg) :
    outboxTotal cfg = 0 := by
  unfold outboxTotal
  apply Finset.sum_eq_zero
  intro src _
  apply Finset.sum_eq_zero
  intro dst _
  simp [hDr.2.1 src dst]

private lemma reqInFlight_eq_zero_of_drained {n : Nat} {cfg : MutexConfig n} (hDr : IsDrained cfg) :
    reqInFlight cfg = 0 := by
  unfold reqInFlight
  apply Finset.sum_eq_zero
  intro src _
  apply Finset.sum_eq_zero
  intro dst _
  simp [hDr.2.1 src dst, hDr.2.2 src dst]

/-- At any drained cut, every effective attempt has completed a critical-section exit. -/
theorem lamport_mutex_drained_entries_eq_exits {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} (hDr : IsDrained (r.stateAt k)) :
    numEntries r k = numExits r k := by
  obtain ⟨h1, _, _⟩ := mutex_message_conservation hExec k
  have hAct := activeCount_eq_zero_of_drained hDr
  omega

/-- Exact `3 * (n - 1)` sent-message cost per completed critical-section exit at a drained cut. -/
theorem lamport_mutex_messages_at_drained_cut {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} (hDr : IsDrained (r.stateAt k)) :
    sentMsgs r k = 3 * (n - 1) * numExits r k := by
  have hCons := lamport_mutex_message_accounting hExec k
  have hEq := lamport_mutex_drained_entries_eq_exits hExec hDr
  have hOut := outboxTotal_eq_zero_of_drained hDr
  have hReq := reqInFlight_eq_zero_of_drained hDr
  have hMul : 3 * (n - 1) * numExits r k = (n - 1) * (2 * numExits r k + numExits r k) := by ring
  rw [hEq] at hCons
  omega

/-! ## §4. Weak-Fairness Lockout-Freedom (`lamport_mutex_eventually_enters`) -/

private lemma fair_stage_advance {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) (c : (tasks n).Task)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks n).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks n).member c a → Pnext (m + 1)) :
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

private lemma mutex_role_ne_absent {n : Nat} (a : MutexAct n) :
    familyRole (family (endpoints n)) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family (endpoints n)) a).mp hAbs
  cases a with
  | invoke i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | respond i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control] at this
  | stop i => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | internal i _ => have := hAll (.inl i); rw [family_role] at this; simp [role, PointToPoint.control] at this
  | send e _ => have := hAll (.inr e); rw [family_role] at this; simp [role, PointToPoint.control, listener] at this
  | receive e _ => have := hAll (.inr e); rw [family_role] at this; simp [role, PointToPoint.control] at this

private lemma send_enabled {n : Nat} (cfg : MutexConfig n) (src dst : Fin n)
    (hd : MutexMsg n) (tl : List (MutexMsg n)) (hOB : (node cfg src).outbox dst = hd :: tl) :
    (tasks n).Enabled ⟨.inl src, .inl (some dst)⟩ cfg := by
  classical
  let s' : NodeState n := { node cfg src with outbox := Function.update (node cfg src).outbox dst tl }
  let cfg' : MutexConfig n := fun c => match c with
    | .inl u => if u = src then s' else node cfg u
    | .inr d => if d = (src, dst) then wire cfg d ++ [hd] else wire cfg d
  refine ⟨.send (src, dst) hd, cfg', ⟨rfl, rfl⟩, mutex_role_ne_absent _, ?_⟩
  intro c; cases c with
  | inl u =>
    by_cases hu : u = src
    · subst hu
      have hP : (family (endpoints n) (.inl u)).role (.send (u, dst) hd) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, completeTopo]
      simp only [Participates, hP, cfg', ↓reduceIte]; exact ⟨rfl, tl, hOB, rfl⟩
    · have hA : (family (endpoints n) (.inl u)).role (.send (src, dst) hd) = .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hA, cfg', hu, ↓reduceIte]; rfl
  | inr d =>
    by_cases hdEq : d = (src, dst)
    · subst hdEq
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, cfg', ↓reduceIte, reduceCtorEq]
      exact ⟨(.send, hd), rfl, rfl⟩
    · have hA : (family (endpoints n) (.inr d)).role (.send (src, dst) hd) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hdEq]
      simp only [Participates, hA, cfg', hdEq, ↓reduceIte]; rfl

private lemma recv_enabled {n : Nat} (cfg : MutexConfig n) (e : Fin n × Fin n)
    (hd : MutexMsg n) (tl : List (MutexMsg n)) (hW : wire cfg e = hd :: tl) :
    (tasks n).Enabled ⟨.inr e, ()⟩ cfg := by
  classical
  have hInp : (nodeAutomaton n e.2).role (.receive e hd) = .input := by
    simp [nodeAutomaton, role, PointToPoint.control, listener, completeTopo]
  obtain ⟨s', hLocal⟩ := (nodeAutomaton n e.2).input_enabled (node cfg e.2) (.receive e hd) hInp
  let cfg' : MutexConfig n := fun c => match c with
    | .inl u => if u = e.2 then s' else node cfg u
    | .inr d => if d = e then tl else wire cfg d
  refine ⟨.receive e hd, cfg', ?_, mutex_role_ne_absent _, ?_⟩
  · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port]
  · intro c; cases c with
    | inl u =>
      by_cases hu : u = e.2
      · subst hu
        have hP : (family (endpoints n) (.inl e.2)).role (.receive e hd) ≠ .absent := by
          simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo]
        simp only [Participates, hP, cfg', ↓reduceIte]; exact hLocal
      · have hA : (family (endpoints n) (.inl u)).role (.receive e hd) = .absent := by
          simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
        simp only [Participates, hA, cfg', hu, ↓reduceIte]; rfl
    | inr d =>
      by_cases hdEq : d = e
      · subst hdEq
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, cfg', ↓reduceIte, reduceCtorEq]
        exact ⟨(.receive, hd), rfl, rfl, hW⟩
      · have hA : (family (endpoints n) (.inr d)).role (.receive e hd) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hdEq]
        simp only [Participates, hA, cfg', hdEq, ↓reduceIte]; rfl

private lemma enter_enabled {n : Nat} (cfg : MutexConfig n) (i : Fin n) (req : ReqId n)
    (hTry : (node cfg i).phase = .trying) (hMy : (node cfg i).myReq = some req)
    (hOrg : req.origin = i) (hAck : IsAcked i (node cfg i) req) (hMin : IsMinPending (node cfg i) req) :
    (tasks n).Enabled ⟨.inl i, .inr ()⟩ cfg := by
  classical
  let s' : NodeState n := { node cfg i with phase := .critical }
  let cfg' : MutexConfig n := fun c => match c with | .inl u => if u = i then s' else node cfg u | .inr d => wire cfg d
  refine ⟨.respond i (), cfg', rfl, mutex_role_ne_absent _, ?_⟩
  intro c; cases c with
  | inl u =>
    by_cases hu : u = i
    · rcases hu.symm with rfl
      have hP : (family (endpoints n) (.inl i)).role (.respond i ()) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control]
      simp only [Participates, hP, cfg', ↓reduceIte]
      exact ⟨rfl, hTry, req, hMy, hOrg, hAck, hMin, rfl⟩
    · have hA : (family (endpoints n) (.inl u)).role (.respond i ()) = .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, Ne.symm hu]
      simp only [Participates, hA, cfg', hu, ↓reduceIte]; rfl
  | inr d =>
    have hA : (family (endpoints n) (.inr d)).role (.respond i ()) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simp only [Participates, hA, cfg', ↓reduceIte]; rfl

private lemma exit_enabled {n : Nat} (cfg : MutexConfig n) (i : Fin n) (req : ReqId n)
    (hCrit : (node cfg i).phase = .critical) (hMy : (node cfg i).myReq = some req) (hOrg : req.origin = i) :
    (tasks n).Enabled ⟨.inl i, .inl none⟩ cfg := by
  classical
  let c' := (node cfg i).clock + 1
  let s' : NodeState n :=
    { node cfg i with
      clock := c', phase := .idle, myReq := none,
      pending := (node cfg i).pending.filter (fun x => decide (x ≠ req)),
      outbox := fun dst => if dst = i then (node cfg i).outbox dst else (node cfg i).outbox dst ++ [.rel c' req] }
  let cfg' : MutexConfig n := fun c => match c with | .inl u => if u = i then s' else node cfg u | .inr d => wire cfg d
  refine ⟨.internal i (), cfg', rfl, mutex_role_ne_absent _, ?_⟩
  intro c; cases c with
  | inl u =>
    by_cases hu : u = i
    · rcases hu.symm with rfl
      have hP : (family (endpoints n) (.inl i)).role (.internal i ()) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control]
      simp only [Participates, hP, cfg', ↓reduceIte]
      exact ⟨rfl, hCrit, req, hMy, hOrg, rfl⟩
    · have hA : (family (endpoints n) (.inl u)).role (.internal i ()) = .absent := by
        simp [family, endpoints, nodeAutomaton, role, PointToPoint.control, listener, Ne.symm hu]
      simp only [Participates, hA, cfg', hu, ↓reduceIte]; rfl
  | inr d =>
    have hA : (family (endpoints n) (.inr d)).role (.internal i ()) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simp only [Participates, hA, cfg', ↓reduceIte]; rfl

/-- Under weak fairness, the head of `wire (r.stateAt k0) e` is eventually received. -/
private lemma fair_wire_pops_head {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {e : Fin n × Fin n}
    {hd : MutexMsg n} {tl : List (MutexMsg n)} (hW0 : wire (r.stateAt k0) e = hd :: tl) :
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
            simp only [Path.stateAt, hEv]; rw [wire_send_of_exec fair.1 hEv, hW]; simp [List.append_assoc]
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => he (by injection h)) (fun _ h => by cases h)]; exact hW
        | receive e' ms =>
          by_cases he : e' = e
          · subst he; right
            have hWR := wire_recv_of_exec fair.1 hEv
            rw [hW] at hWR; injection hWR with hEqM hEqT
            subst hEqM
            exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, by simp only [Path.stateAt, hEv]; exact hEqT.symm⟩
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => he (by injection h))]; exact hW
        | _ =>
          left; refine ⟨suf, ?_⟩
          simp only [Path.stateAt, hEv]
          rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)]; exact hW)
    (fun m _ ⟨suf, hW⟩ => recv_enabled (r.stateAt m) e hd (tl ++ suf) hW)
    (by
      intro m hm a cfg' ⟨suf, hW⟩ hEv hMem
      cases a with
      | receive e' ms =>
        have he : e' = e := by
          simp only [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port] at hMem
          split_ifs at hMem with h
          · exact h
          · rcases hMem with ⟨_, hF⟩; exact False.elim hF
        subst he
        have hWR := wire_recv_of_exec fair.1 hEv
        rw [hW] at hWR; injection hWR with hEqM hEqT; subst hEqM
        exact ⟨m, Nat.lt_succ_self m, hm, cfg', hEv, suf, by simp only [Path.stateAt, hEv]; exact hEqT.symm⟩
      | _ =>
        simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port] at hMem)
  obtain ⟨_, _, k', _, hk0', cfg', hEv', suf, hW'⟩ := hAdv
  exact ⟨k', hk0', cfg', hEv', suf, hW'⟩

private lemma fair_wire_delivers_mem {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {e : Fin n × Fin n} {m : MutexMsg n}
    (hMem : m ∈ wire (r.stateAt k0) e) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive e m, cfg') := by
  obtain ⟨pre, suf, hEq⟩ := List.append_of_mem hMem
  have hGo : ∀ (l : List (MutexMsg n)) (k : Nat), k0 ≤ k →
      (∃ suf', wire (r.stateAt k) e = l ++ m :: suf') →
      ∃ k' ≥ k0, ∃ cfg', r.events.get? k' = some (.receive e m, cfg') := by
    intro l
    induction l with
    | nil =>
      intro k hk0 ⟨suf', hW⟩
      obtain ⟨k', hk', cfg', hEv', _⟩ := fair_wire_pops_head fair hW
      exact ⟨k', le_trans hk0 hk', cfg', hEv'⟩
    | cons hd tl ih =>
      intro k hk0 ⟨suf', hW⟩
      obtain ⟨k', hk', _, _, suf2, hW'⟩ := fair_wire_pops_head fair hW
      exact ih (k' + 1) (le_trans hk0 (Nat.le_succ_of_le hk')) ⟨suf' ++ suf2, by rw [hW']; simp [List.append_assoc]⟩
  exact hGo pre k0 le_rfl ⟨suf, by simpa [List.append_assoc] using hEq⟩

private lemma fair_outbox_sends_head {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {src dst : Fin n}
    {hd : MutexMsg n} {tl : List (MutexMsg n)} (hOB0 : (node (r.stateAt k0) src).outbox dst = hd :: tl) :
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
          | invoke _ u =>
            cases u; obtain ⟨_, hU⟩ := hSt
            left; simp only [Path.stateAt, hEv]
            split_ifs at hU with hId
            · by_cases hds : dst = src
              · refine ⟨suf, ?_⟩; subst hds; rw [hU]; dsimp only; simp only [↓reduceIte]; exact hOB
              · refine ⟨suf ++ [.req ⟨(node (r.stateAt k) src).clock + 1, src⟩], ?_⟩
                rw [hU]; dsimp only; simp only [hds, ↓reduceIte]; rw [hOB, List.cons_append, List.append_assoc]
            · exact ⟨suf, by rw [hU]; exact hOB⟩
          | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | internal _ u =>
            cases u; obtain ⟨_, _, req, _, _, hU⟩ := hSt
            left; simp only [Path.stateAt, hEv]
            by_cases hds : dst = src
            · refine ⟨suf, ?_⟩; subst hds; rw [hU]; dsimp only; simp only [↓reduceIte]; exact hOB
            · refine ⟨suf ++ [.rel ((node (r.stateAt k) src).clock + 1) req], ?_⟩
              rw [hU]; dsimp only; simp only [hds, ↓reduceIte]; rw [hOB, List.cons_append, List.append_assoc]
          | send e ms =>
            obtain ⟨hSrc, rest, hOBs, hU⟩ := hSt
            by_cases hds : e.2 = dst
            · right
              have he : e = (src, dst) := Prod.ext hSrc hds
              subst he
              rw [hOB] at hOBs; injection hOBs with hEqM hEqR; subst hEqM
              refine ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, ?_⟩
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_self, ← hEqR]
            · left; refine ⟨suf, ?_⟩
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hds)]; exact hOB
          | receive e ms =>
            obtain ⟨_, hU⟩ := hSt
            left; simp only [Path.stateAt, hEv]
            cases ms with
            | req req0 =>
              by_cases hds : dst = e.1
              · refine ⟨suf ++ [.ack (max (node (r.stateAt k) src).clock req0.ts + 1)], ?_⟩
                rw [hU]; dsimp only; rw [hds, Function.update_self, ← hds, hOB, List.cons_append, List.append_assoc]; rfl
              · refine ⟨suf, ?_⟩; rw [hU]; dsimp only; rw [Function.update_of_ne hds]; exact hOB
            | ack _ => exact ⟨suf, by rw [hU]; exact hOB⟩
            | rel _ _ => exact ⟨suf, by rw [hU]; exact hOB⟩)
    (fun m _ ⟨suf, hOB⟩ => send_enabled (r.stateAt m) src dst hd (tl ++ suf) hOB)
    (by
      intro m hm a cfg' ⟨suf, hOB⟩ hEv hMem
      cases a with
      | send e ms =>
        have he : e = (src, dst) := Prod.ext hMem.1 hMem.2
        subst he
        rcases node_step_of_exec fair.1 hEv src with ⟨hAbs, _⟩ | ⟨_, _, rest, hOBs, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · rw [hOB] at hOBs; injection hOBs with hEqM hEqR; subst hEqM
          exact ⟨m, Nat.lt_succ_self m, hm, cfg', hEv, suf,
            by simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_self, ← hEqR]⟩
      | _ => cases hMem)
  obtain ⟨_, _, k', _, hk0', cfg', hEv', suf, hOB'⟩ := hAdv
  exact ⟨k', hk0', cfg', hEv', suf, hOB'⟩

private lemma fair_outbox_delivers_mem {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {src dst : Fin n} {m : MutexMsg n}
    (hMem : m ∈ (node (r.stateAt k0) src).outbox dst) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive (src, dst) m, cfg') := by
  obtain ⟨pre, suf, hEq⟩ := List.append_of_mem hMem
  have hGo : ∀ (l : List (MutexMsg n)) (k : Nat), k0 ≤ k →
      (∃ suf', (node (r.stateAt k) src).outbox dst = l ++ m :: suf') →
      ∃ k' ≥ k0, ∃ cfg', r.events.get? k' = some (.send (src, dst) m, cfg') := by
    intro l
    induction l with
    | nil =>
      intro k hk0 ⟨suf', hOB⟩
      obtain ⟨k', hk', cfg', hEv', _⟩ := fair_outbox_sends_head fair hOB
      exact ⟨k', le_trans hk0 hk', cfg', hEv'⟩
    | cons hd tl ih =>
      intro k hk0 ⟨suf', hOB⟩
      obtain ⟨k', hk', _, _, suf2, hOB'⟩ := fair_outbox_sends_head fair hOB
      exact ih (k' + 1) (le_trans hk0 (Nat.le_succ_of_le hk')) ⟨suf' ++ suf2, by rw [hOB']; simp [List.append_assoc]⟩
  obtain ⟨kS, hkS, cfgS, hEvS⟩ := hGo pre k0 le_rfl ⟨suf, by simpa [List.append_assoc] using hEq⟩
  have hOnWire : m ∈ wire (r.stateAt (kS + 1)) (src, dst) := by
    simp only [Path.stateAt, hEvS]; rw [wire_send_of_exec fair.1 hEvS]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨kR, hkR, cfgR, hEvR⟩ := fair_wire_delivers_mem fair hOnWire
  exact ⟨kR, le_trans hkS (le_trans (Nat.le_succ _) hkR), cfgR, hEvR⟩

/-- Once node `i` is in `.trying` with `myReq = some req`, weak fairness ensures either `i` enters
`.critical` or `req.ts < lastSeen_i p` for every `p ≠ i` (i.e., `IsAcked i ... req`). -/
private lemma fair_eventually_acked {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {i : Fin n} {req : ReqId n}
    (hTry0 : (node (r.stateAt k0) i).phase = .trying)
    (hMy0 : (node (r.stateAt k0) i).myReq = some req) :
    ∃ k ≥ k0, (node (r.stateAt k) i).phase = .critical ∨
      ((node (r.stateAt k) i).phase = .trying ∧ (node (r.stateAt k) i).myReq = some req ∧
        IsAcked i (node (r.stateAt k) i) req) := by
  -- Helper: for each peer `p ≠ i`, eventually either `i` entered `.critical` (or exited) or `req.ts < lastSeen_i p`!
  have hPeer : ∀ p : Fin n, p ≠ i → ∃ kp ≥ k0,
      (∃ kc ≥ k0, (node (r.stateAt kc) i).phase = .critical) ∨
      req.ts < (node (r.stateAt kp) i).lastSeen p := by
    intro p hpi
    by_cases hCrit : ∃ kc ≥ k0, (node (r.stateAt kc) i).phase = .critical
    · exact ⟨k0, le_rfl, Or.inl hCrit⟩
    · -- Since `i` never enters `.critical` at `≥ k0`, `i` stays in `.trying` with `myReq = some req` forever!
      have hStay : ∀ m ≥ k0, (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some req := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact ⟨hTry0, hMy0⟩
        | succ m' hm' ih =>
          cases hEv : r.events.get? m' with
          | none => simpa [Path.stateAt, hEv] using ih
          | some pair =>
            rcases pair with ⟨a, cfg'⟩
            simp only [Path.stateAt, hEv]
            rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
            · rw [hEq]; exact ih
            · cases a with
              | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m') i).phase ≠ .idle := (by rw [ih.1]; decide); simp only [hNeIdle, ↓reduceIte] at hU; rw [hU]; exact ih
              | respond _ u =>
                cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt
                exfalso; exact hCrit ⟨m' + 1, Nat.le_succ_of_le hm', by simp only [Path.stateAt, hEv]; rw [hU]⟩
              | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
              | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [ih.1] at hC; cases hC
              | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ih
              | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ih)
      -- At `k0`, by `ActiveInv`, either `.req req ∈ outbox_i p ∪ wire (i, p)` or `req ∈ pending_p`.
      -- In fact, if `req.ts < lastSeen_i p` already at `k0`, done; else check `outbox_i p ∪ wire (i, p)`!
      -- Wait: if `req ∈ pending_p` already at `k0`, `.ack` might ALREADY have been sent by `p` (in `outbox_p i` or `wire (p, i)` or already received by `i`)!
      -- Let's check: if `req.ts < lastSeen_i p` already holds, done!
      -- Otherwise, could `req ∈ pending_p` without `.ack`? Since `p` enqueued `.ack c'` (`c' > req.ts`) when receiving `.req req`,
      -- either `req.ts < lastSeen_i p` OR `∃ t > req.ts, .ack t ∈ outbox_p i ∪ wire (p, i)`!
      -- Let's prove that simple 1-step invariant directly!
      have hAckInv : ∀ m, ∀ q : Fin n, q ≠ i →
          ∀ req', (node (r.stateAt m) i).myReq = some req' →
            .req req' ∈ (node (r.stateAt m) i).outbox q ∨
            .req req' ∈ wire (r.stateAt m) (i, q) ∨
            (∃ t > req'.ts, .ack t ∈ (node (r.stateAt m) q).outbox i ∨ .ack t ∈ wire (r.stateAt m) (q, i)) ∨
            req'.ts < (node (r.stateAt m) i).lastSeen q := by
        intro m
        induction m with
        | zero =>
          intro q _ req' hMy
          have h0 : node (r.stateAt 0) i = initState n := fair.1.1 (.inl i)
          simp [h0, initState] at hMy
        | succ m ihm =>
          intro q hqi req' hMy
          cases hEv : r.events.get? m with
          | none =>
            simp only [Path.stateAt, hEv] at hMy ⊢
            exact ihm q hqi req' hMy
          | some pair =>
            rcases pair with ⟨a, cfg'⟩
            simp only [Path.stateAt, hEv] at hMy ⊢
            have hLSmono := mutex_lastSeen_monotone fair.1 i q (Nat.le_succ m)
            simp only [Path.stateAt, hEv] at hLSmono
            cases a with
            | invoke u x =>
              cases x
              have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
              rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
              · simp [role, PointToPoint.control, listener] at hAbs
              · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
                  rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                  · exact hEq
                  · exact absurd hV.symm hv
                by_cases hId : (node (r.stateAt m) u).phase = .idle
                · simp only [hId, ↓reduceIte] at hU
                  by_cases hu : u = i
                  · subst hu; rw [hU] at hMy; injection hMy with hEq; subst hEq
                    left; rw [hU]; dsimp only; simp [hqi]
                  · rw [hOther i (Ne.symm hu)] at hMy
                    rcases ihm q hqi req' hMy with h1 | h2 | ⟨t, ht, h3 | h4⟩ | h5
                    · left; rw [hOther i (Ne.symm hu)]; exact h1
                    · right; left; rw [hW]; exact h2
                    · right; right; left; refine ⟨t, ht, Or.inl ?_⟩
                      by_cases hqu : q = u
                      · subst hqu; rw [hU]; dsimp only; simp [Ne.symm hu, h3]
                      · rw [hOther q hqu]; exact h3
                    · right; right; left; exact ⟨t, ht, Or.inr (by rw [hW]; exact h4)⟩
                    · right; right; right; exact Nat.lt_of_lt_of_le h5 hLSmono
                · simp only [hId, ↓reduceIte] at hU
                  have hAll : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
                    by_cases hv : v = u
                    · subst hv; exact hU
                    · exact hOther v hv
                  simpa [hAll, hW] using ihm q hqi req' (by rw [hAll] at hMy; exact hMy)
            | respond u y =>
              cases y
              have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
              have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt m) v).myReq ∧
                  (node cfg' v).outbox = (node (r.stateAt m) v).outbox := fun v => by
                rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
                · rw [hEq]; exact ⟨rfl, rfl⟩
                · rw [hU]; exact ⟨rfl, rfl⟩
              rw [(hPres i).1] at hMy
              rcases ihm q hqi req' hMy with h1 | h2 | ⟨t, ht, h3 | h4⟩ | h5
              · left; rw [(hPres i).2]; exact h1
              · right; left; rw [hW]; exact h2
              · right; right; left; exact ⟨t, ht, Or.inl (by rw [(hPres q).2]; exact h3)⟩
              · right; right; left; exact ⟨t, ht, Or.inr (by rw [hW]; exact h4)⟩
              · right; right; right; exact Nat.lt_of_lt_of_le h5 hLSmono
            | stop _ =>
              have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
              have hN : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
                rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
              simpa [hN, hW] using ihm q hqi req' (by rw [hN] at hMy; exact hMy)
            | internal u d =>
              cases d
              have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
              rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
              · simp [role, PointToPoint.control] at hAbs
              · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
                  rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                  · exact hEq
                  · exact absurd hV.symm hv
                have hui : u ≠ i := by intro h; subst h; rw [hU] at hMy; cases hMy
                rw [hOther i (Ne.symm hui)] at hMy
                rcases ihm q hqi req' hMy with h1 | h2 | ⟨t, ht, h3 | h4⟩ | h5
                · left; rw [hOther i (Ne.symm hui)]; exact h1
                · right; left; rw [hW]; exact h2
                · right; right; left; refine ⟨t, ht, Or.inl ?_⟩
                  by_cases hqu : q = u
                  · subst hqu; rw [hU]; dsimp only; simp [Ne.symm hui, h3]
                  · rw [hOther q hqu]; exact h3
                · right; right; left; exact ⟨t, ht, Or.inr (by rw [hW]; exact h4)⟩
                · right; right; right; exact Nat.lt_of_lt_of_le h5 hLSmono
            | send e ms =>
              have hW := wire_send_of_exec fair.1 hEv
              rcases node_step_of_exec fair.1 hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
              · simp [role, PointToPoint.control, completeTopo] at hAbs
              · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt m) v := fun v hv => by
                  rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
                  · exact hEq
                  · exact absurd hS.symm hv
                have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
                  wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
                have hMyM : (node (r.stateAt m) i).myReq = some req' := by
                  by_cases hi : i = e.1
                  · subst hi; rw [hU] at hMy; exact hMy
                  · rw [hOtherN i hi] at hMy; exact hMy
                have hUnion : ∀ s d msg, (msg ∈ (node (r.stateAt m) s).outbox d ∨ msg ∈ wire (r.stateAt m) (s, d)) →
                    (msg ∈ (node cfg' s).outbox d ∨ msg ∈ wire cfg' (s, d)) := by
                  intro s d msg hIn
                  by_cases hsd : (s, d) = e
                  · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
                    rw [hW, hU]; dsimp only; rw [Function.update_self]; rw [hOB] at hIn
                    simp only [List.mem_cons, List.mem_append] at hIn ⊢; tauto
                  · rw [hOtherW _ hsd]
                    by_cases hs : s = e.1
                    · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                      rw [hU]; dsimp only; rw [Function.update_of_ne hd]; exact hIn
                    · rw [hOtherN _ hs]; exact hIn
                rcases ihm q hqi req' hMyM with h1 | h2 | ⟨t, ht, h3 | h4⟩ | h5
                · rcases hUnion i q (.req req') (Or.inl h1) with ha | hb
                  · exact Or.inl ha
                  · exact Or.inr (Or.inl hb)
                · rcases hUnion i q (.req req') (Or.inr h2) with ha | hb
                  · exact Or.inl ha
                  · exact Or.inr (Or.inl hb)
                · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hUnion q i (.ack t) (Or.inl h3)⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hUnion q i (.ack t) (Or.inr h4)⟩))
                · exact Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le h5 hLSmono)))
            | receive e ms =>
              have hW := wire_recv_of_exec fair.1 hEv
              rcases node_step_of_exec fair.1 hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
              · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
              · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt m) v := fun v hv => by
                  rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
                  · exact hEq
                  · exact absurd hD.symm hv
                have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
                  wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
                have hMyM : (node (r.stateAt m) i).myReq = some req' := by
                  by_cases hi : i = e.2
                  · subst hi; cases ms <;> (rw [hU] at hMy; exact hMy)
                  · rw [hOtherN i hi] at hMy; exact hMy
                have hOBsub : ∀ s d msg, msg ∈ (node (r.stateAt m) s).outbox d → msg ∈ (node cfg' s).outbox d := by
                  intro s d msg hIn
                  by_cases hs : s = e.2
                  · subst hs; cases ms with
                    | req _ =>
                      rw [hU]; dsimp only
                      by_cases hd : d = e.1
                      · subst hd; rw [Function.update_self]; exact List.mem_append_left _ hIn
                      · rw [Function.update_of_ne hd]; exact hIn
                    | ack _ => rw [hU]; exact hIn
                    | rel _ _ => rw [hU]; exact hIn
                  · rw [hOtherN _ hs]; exact hIn
                rcases ihm q hqi req' hMyM with h1 | h2 | ⟨t, ht, h3 | h4⟩ | h5
                · exact Or.inl (hOBsub i q _ h1)
                · by_cases heq : (i, q) = e
                  · rw [heq, hW] at h2
                    rcases List.mem_cons.mp h2 with hEqM | hTail
                    · right; right; left
                      have hqE : q = e.2 := congrArg Prod.snd heq
                      have hiE : i = e.1 := congrArg Prod.fst heq
                      refine ⟨max (node (r.stateAt m) e.2).clock req'.ts + 1, Nat.lt_succ_of_le (le_max_right _ _), Or.inl ?_⟩
                      rw [hqE, hiE]; cases hEqM; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
                    · exact Or.inr (Or.inl (by rw [heq]; exact hTail))
                  · exact Or.inr (Or.inl (by rw [hOtherW _ heq]; exact h2))
                · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (hOBsub q i _ h3)⟩))
                · by_cases heq : (q, i) = e
                  · rw [heq, hW] at h4
                    rcases List.mem_cons.mp h4 with hEqM | hTail
                    · right; right; right
                      have hiE : i = e.2 := congrArg Prod.snd heq
                      have hqE : q = e.1 := congrArg Prod.fst heq
                      rw [hiE, hqE]; cases hEqM; rw [hU]; dsimp only; rw [Function.update_self]
                      exact Nat.lt_of_lt_of_le ht (le_max_right _ _)
                    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr (by rw [heq]; exact hTail)⟩))
                  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr (by rw [hOtherW _ heq]; exact h4)⟩))
                · exact Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le h5 hLSmono)))
      -- Now use `hAckInv k0 p hpi req hMy0` + weak-fairness delivery!
      rcases hAckInv k0 p hpi req hMy0 with hOB | hWr | ⟨t, ht, hAob | hAwr⟩ | hDone
      · obtain ⟨kR, hkR, cfgR, hEvR⟩ := fair_outbox_delivers_mem fair hOB
        rcases node_step_of_exec fair.1 hEvR p with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hAckIn : .ack (max (node (r.stateAt kR) p).clock req.ts + 1) ∈ (node (r.stateAt (kR + 1)) p).outbox i := by
            simp only [Path.stateAt, hEvR]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
          obtain ⟨kA, hkA, cfgA, hEvA⟩ := fair_outbox_delivers_mem fair hAckIn
          rcases node_step_of_exec fair.1 hEvA i with ⟨hAbs, _⟩ | ⟨_, _, hUA⟩
          · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
          · refine ⟨kA + 1, by omega, Or.inr ?_⟩
            simp only [Path.stateAt, hEvA]; rw [hUA]; dsimp only; rw [Function.update_self]
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (le_max_right _ _)
      · obtain ⟨kR, hkR, cfgR, hEvR⟩ := fair_wire_delivers_mem fair hWr
        rcases node_step_of_exec fair.1 hEvR p with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hAckIn : .ack (max (node (r.stateAt kR) p).clock req.ts + 1) ∈ (node (r.stateAt (kR + 1)) p).outbox i := by
            simp only [Path.stateAt, hEvR]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
          obtain ⟨kA, hkA, cfgA, hEvA⟩ := fair_outbox_delivers_mem fair hAckIn
          rcases node_step_of_exec fair.1 hEvA i with ⟨hAbs, _⟩ | ⟨_, _, hUA⟩
          · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
          · refine ⟨kA + 1, by omega, Or.inr ?_⟩
            simp only [Path.stateAt, hEvA]; rw [hUA]; dsimp only; rw [Function.update_self]
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (le_max_right _ _)
      · obtain ⟨kA, hkA, cfgA, hEvA⟩ := fair_outbox_delivers_mem fair hAob
        rcases node_step_of_exec fair.1 hEvA i with ⟨hAbs, _⟩ | ⟨_, _, hUA⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · refine ⟨kA + 1, by omega, Or.inr ?_⟩
          simp only [Path.stateAt, hEvA]; rw [hUA]; dsimp only; rw [Function.update_self]
          exact Nat.lt_of_lt_of_le ht (le_max_right _ _)
      · obtain ⟨kA, hkA, cfgA, hEvA⟩ := fair_wire_delivers_mem fair hAwr
        rcases node_step_of_exec fair.1 hEvA i with ⟨hAbs, _⟩ | ⟨_, _, hUA⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · refine ⟨kA + 1, by omega, Or.inr ?_⟩
          simp only [Path.stateAt, hEvA]; rw [hUA]; dsimp only; rw [Function.update_self]
          exact Nat.lt_of_lt_of_le ht (le_max_right _ _)
      · exact ⟨k0, le_rfl, Or.inr hDone⟩
  -- Take max of `kp` over all `p ≠ i`!
  by_cases hCrit : ∃ kc ≥ k0, (node (r.stateAt kc) i).phase = .critical
  · obtain ⟨kc, hkc, hC⟩ := hCrit; exact ⟨kc, hkc, Or.inl hC⟩
  · have hPeerLS : ∀ p : Fin n, p ≠ i → ∃ kp ≥ k0, req.ts < (node (r.stateAt kp) i).lastSeen p := by
      intro p hpi
      rcases hPeer p hpi with ⟨kp, hkp, hC | hLS⟩
      · exact absurd hC hCrit
      · exact ⟨kp, hkp, hLS⟩
    have hKall : ∃ kStab ≥ k0, ∀ p : Fin n, p ≠ i → req.ts < (node (r.stateAt kStab) i).lastSeen p := by
      classical
      let f : Fin n → Nat := fun p => if h : p ≠ i then (hPeerLS p h).choose else k0
      refine ⟨Finset.univ.sup f ⊔ k0, le_sup_right, ?_⟩
      intro p hpi
      have hLe : f p ≤ Finset.univ.sup f ⊔ k0 := le_trans (Finset.le_sup (Finset.mem_univ p)) le_sup_left
      have hSpec := (hPeerLS p hpi).choose_spec
      have hfp : f p = (hPeerLS p hpi).choose := by simp [f, hpi]
      rw [hfp] at hLe
      exact Nat.lt_of_lt_of_le hSpec.2 (mutex_lastSeen_monotone fair.1 i p hLe)
    obtain ⟨kStab, hkStab, hAck⟩ := hKall
    -- Since `¬ ∃ kc ≥ k0, phase = .critical`, `i` is still in `.trying` with `myReq = some req` at `kStab`!
    have hStay : ∀ m ≥ k0, (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some req := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨hTry0, hMy0⟩
      | succ m' hm' ih =>
        cases hEv : r.events.get? m' with
        | none => simpa [Path.stateAt, hEv] using ih
        | some pair =>
          rcases pair with ⟨a, cfg'⟩
          simp only [Path.stateAt, hEv]
          rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]; exact ih
          · cases a with
            | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m') i).phase ≠ .idle := (by rw [ih.1]; decide); simp only [hNeIdle, ↓reduceIte] at hU; rw [hU]; exact ih
            | respond _ u =>
              cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt
              exfalso; exact hCrit ⟨m' + 1, Nat.le_succ_of_le hm', by simp only [Path.stateAt, hEv]; rw [hU]⟩
            | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
            | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [ih.1] at hC; cases hC
            | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ih
            | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ih)
    exact ⟨kStab, hkStab, Or.inr ⟨(hStay kStab hkStab).1, (hStay kStab hkStab).2, hAck⟩⟩

/-- **Released-Request Cleanup Invariant**:
For any request `req` with `req.origin = p`: once `myReq_p ≠ some req` and `req.ts ≤ clock_p`,
if `req ∈ pending_q` (`q ≠ p`) then `.rel _ req ∈ outbox_p q ∨ .rel _ req ∈ wire (p, q)`,
AND `.req req` is NOT in `outbox_p q ∪ wire (p, q)` unless a `.rel _ req` appears AFTER it in `wire (p, q) ++ outbox_p q`! -/
private def RelCleanInv {n : Nat} (cfg : MutexConfig n) : Prop :=
  ∀ p : Fin n, ∀ req : ReqId n,
    req.origin = p → (node cfg p).myReq ≠ some req →
    req ∉ (node cfg p).pending ∧
    (∀ q : Fin n, q ≠ p →
      (.req req ∈ wire cfg (p, q) ++ (node cfg p).outbox q ∨ req ∈ (node cfg q).pending) →
      ∃ t, .rel t req ∈ wire cfg (p, q) ++ (node cfg p).outbox q)

private lemma lamport_mutex_rel_clean_invariant {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    RelCleanInv (r.stateAt k) := by
  induction k with
  | zero =>
    intro p req _ _
    have h0 : ∀ v, node (r.stateAt 0) v = initState n := fun v => hExec.1 (.inl v)
    have hW : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    simp [h0, hW, initState]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      dsimp only [RelCleanInv]
      simp only [Path.stateAt, hEv]
      have hMB := lamport_mutex_msg_bound hExec k
      have hFIFO := lamport_mutex_fifo_monotone hExec k
      cases a with
      | invoke u x =>
        cases x
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt k) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            intro p req hOrg hNeMy
            by_cases hp : p = u
            · subst hp
              rw [hU] at hNeMy; dsimp only at hNeMy
              have hNeNew : req ≠ ⟨(node (r.stateAt k) p).clock + 1, p⟩ := fun h => hNeMy (by rw [h])
              have hNeOld : (node (r.stateAt k) p).myReq ≠ some req := by
                have := (lamport_mutex_active_invariant hExec k).1 p
                rw [this.1.mp hId]; simp
              obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeOld
              refine ⟨?_, ?_⟩
              · rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                rintro (h | h)
                · exact hNotP h
                · exact hNeNew h
              · intro q hqp hIn
                have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                    req ∈ (node (r.stateAt k) q).pending := by
                  rcases hIn with hQ' | hPq
                  · left; rw [hW, hU] at hQ'; dsimp only at hQ'
                    simp only [hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ'
                    rcases hQ' with hOld | hEqM
                    · exact List.mem_append.mpr hOld
                    · injection hEqM with hEq; exact absurd hEq hNeNew
                  · right; rw [hOther q hqp] at hPq; exact hPq
                obtain ⟨t, ht⟩ := hQ q hqp hInOld
                exact ⟨t, by rw [hW, hU]; dsimp only; simp [hqp, ← List.append_assoc, ht]⟩
            · rw [hOther p hp] at hNeMy ⊢
              obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeMy
              refine ⟨hNotP, ?_⟩
              intro q hqp hIn
              have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                  req ∈ (node (r.stateAt k) q).pending := by
                rcases hIn with hQ' | hPq
                · left; rw [hW] at hQ'; exact hQ'
                · right
                  by_cases hqu : q = u
                  · subst hqu; rw [hU] at hPq; dsimp only at hPq
                    rcases List.mem_append.mp hPq with hOld | hNew
                    · exact hOld
                    · rw [List.mem_singleton.mp hNew] at hOrg; exact absurd hOrg.symm hp
                  · rw [hOther q hqu] at hPq; exact hPq
              obtain ⟨t, ht⟩ := hQ q hqp hInOld
              exact ⟨t, by rw [hW]; exact ht⟩
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            intro p req hOrg hNe
            rw [hAll] at hNe
            simpa [hAll, hW] using ih p req hOrg hNe
      | respond u y =>
        cases y
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt k) v).myReq ∧
            (node cfg' v).pending = (node (r.stateAt k) v).pending ∧
            (node cfg' v).outbox = (node (r.stateAt k) v).outbox := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl, rfl⟩
        intro p req hOrg hNeMy
        rw [(hPres p).1] at hNeMy
        obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeMy
        exact ⟨by rw [(hPres p).2.1]; exact hNotP,
               fun q hqp hIn => by
                 rw [hW, (hPres p).2.2, (hPres q).2.1] at hIn
                 obtain ⟨t, ht⟩ := hQ q hqp hIn
                 exact ⟨t, by rw [hW, (hPres p).2.2]; exact ht⟩⟩
      | stop _ =>
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt k) v := fun v => by
          rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        intro p req hOrg hNe
        rw [hN] at hNe
        simpa [hN, hW] using ih p req hOrg hNe
      | internal u d =>
        cases d
        have hW : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec hExec hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, req0, hMy0, hOrg0, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          intro p req hOrg hNeMy
          by_cases hp : p = u
          · subst hp
            by_cases hEqR : req = req0
            · subst hEqR
              refine ⟨?_, ?_⟩
              · rw [hU]; dsimp only; rw [List.mem_filter]; simp
              · intro q hqp _
                exact ⟨(node (r.stateAt k) p).clock + 1, by rw [hW, hU]; dsimp only; simp [hqp]⟩
            · have hNeOld : (node (r.stateAt k) p).myReq ≠ some req := by rw [hMy0]; simp [Ne.symm hEqR]
              obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeOld
              refine ⟨?_, ?_⟩
              · rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact hNotP h.1
              · intro q hqp hIn
                have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                    req ∈ (node (r.stateAt k) q).pending := by
                  rcases hIn with hQ' | hPq
                  · left; rw [hW, hU] at hQ'; dsimp only at hQ'
                    simp only [hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ'
                    rcases hQ' with hOld | hEqM
                    · exact List.mem_append.mpr hOld
                    · cases hEqM
                  · right; rw [hOther q hqp] at hPq; exact hPq
                obtain ⟨t, ht⟩ := hQ q hqp hInOld
                exact ⟨t, by rw [hW, hU]; dsimp only; simp [hqp, ← List.append_assoc, ht]⟩
          · rw [hOther p hp] at hNeMy ⊢
            obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeMy
            refine ⟨hNotP, ?_⟩
            intro q hqp hIn
            have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                req ∈ (node (r.stateAt k) q).pending := by
              rcases hIn with hQ' | hPq
              · left; rw [hW] at hQ'; exact hQ'
              · right
                by_cases hqu : q = u
                · subst hqu; rw [hU] at hPq; exact (List.mem_filter.mp hPq).1
                · rw [hOther q hqu] at hPq; exact hPq
            obtain ⟨t, ht⟩ := hQ q hqp hInOld
            exact ⟨t, by rw [hW]; exact ht⟩
      | send e m =>
        have hW := wire_send_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          have hQEq : ∀ s d, wire cfg' (s, d) ++ (node cfg' s).outbox d =
              wire (r.stateAt k) (s, d) ++ (node (r.stateAt k) s).outbox d := by
            intro s d
            by_cases hsd : (s, d) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB, List.append_assoc]; rfl
            · rw [hOtherW _ hsd]
              by_cases hs : s = e.1
              · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt k) v).myReq ∧
              (node cfg' v).pending = (node (r.stateAt k) v).pending := fun v => by
            by_cases hv : v = e.1
            · subst hv; rw [hU]; exact ⟨rfl, rfl⟩
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl⟩
          intro p req hOrg hNeMy
          rw [(hPres p).1] at hNeMy
          obtain ⟨hNotP, hQ⟩ := ih p req hOrg hNeMy
          exact ⟨by rw [(hPres p).2]; exact hNotP,
                 fun q hqp hIn => by
                   rw [hQEq, (hPres q).2] at hIn
                   obtain ⟨t, ht⟩ := hQ q hqp hIn
                   exact ⟨t, by rw [hQEq]; exact ht⟩⟩
      | receive e m =>
        have hW := wire_recv_of_exec hExec hEv
        rcases node_step_of_exec hExec hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt k) v := fun v hv => by
            rcases node_step_of_exec hExec hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hd =>
            wire_unchanged_of_exec hExec hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hInE : m ∈ wire (r.stateAt k) e ++ (node (r.stateAt k) e.1).outbox e.2 := by
            rw [hW]; exact List.mem_cons_self
          have hEM := hMB.1 e.1 e.2 m hInE
          intro p req hOrg hNeMy
          have hMyOld : (node (r.stateAt k) p).myReq ≠ some req := by
            by_cases hp : p = e.2
            · subst hp; cases m <;> (rw [hU] at hNeMy; exact hNeMy)
            · rw [hOtherN p hp] at hNeMy; exact hNeMy
          obtain ⟨hNotP, hQ⟩ := ih p req hOrg hMyOld
          refine ⟨?_, ?_⟩
          · by_cases hp : p = e.2
            · subst hp
              cases m with
              | req req0 =>
                rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                rintro (hOld | rfl)
                · exact hNotP hOld
                · exact hEM.1 (by rw [← hEM.2.1, hOrg])
              | ack _ => rw [hU]; exact hNotP
              | rel _ _ => rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact hNotP h.1
            · rw [hOtherN p hp]; exact hNotP
          · intro q hqp hIn
            -- Check whether `(p, q) = e` and `m = .rel _ req`!
            by_cases hpq : (p, q) = e
            · have hEqS : node cfg' p = node (r.stateAt k) p := hOtherN p (by rw [← hpq]; exact hqp.symm)
              have hqE : q = e.2 := congrArg Prod.snd hpq
              cases m with
              | req req0 =>
                have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                    req ∈ (node (r.stateAt k) q).pending := by
                  rcases hIn with hQ' | hPq
                  · left; rw [hEqS] at hQ'; rw [hpq] at hQ' ⊢; rw [hW, List.cons_append]; exact List.mem_cons_of_mem _ hQ'
                  · rw [hqE, hU] at hPq; dsimp only at hPq
                    rcases List.mem_append.mp hPq with hOld | hNew
                    · exact Or.inr (hqE.symm ▸ hOld)
                    · left; rw [List.mem_singleton.mp hNew, hpq, hW, List.cons_append]; exact List.mem_cons_self
                obtain ⟨t, ht⟩ := hQ q hqp hInOld
                rw [hpq, hW, List.cons_append] at ht
                rcases List.mem_cons.mp ht with hEq | hTail
                · cases hEq
                · exact ⟨t, by rw [hpq, hEqS]; exact hTail⟩
              | ack _ =>
                have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                    req ∈ (node (r.stateAt k) q).pending := by
                  rcases hIn with hQ' | hPq
                  · left; rw [hEqS] at hQ'; rw [hpq] at hQ' ⊢; rw [hW, List.cons_append]; exact List.mem_cons_of_mem _ hQ'
                  · right; rw [hqE, hU] at hPq; exact hqE.symm ▸ hPq
                obtain ⟨t, ht⟩ := hQ q hqp hInOld
                rw [hpq, hW, List.cons_append] at ht
                rcases List.mem_cons.mp ht with hEq | hTail
                · cases hEq
                · exact ⟨t, by rw [hpq, hEqS]; exact hTail⟩
              | rel t0 reqRel =>
                by_cases hEqR : req = reqRel
                · subst hEqR
                  exfalso
                  rcases hIn with hQ' | hPq
                  · have hPW := (hFIFO p q hqp.symm).2.2
                    rw [hpq, hW, List.cons_append, List.pairwise_cons] at hPW
                    rw [hpq, hEqS] at hQ'
                    have hGt : t0 < req.ts := hPW.1 (.req req) hQ'
                    have hLt : req.ts < t0 := hEM.2.2.1
                    omega
                  · rw [hqE, hU] at hPq; dsimp only at hPq; rw [List.mem_filter] at hPq; simp at hPq
                · have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                      req ∈ (node (r.stateAt k) q).pending := by
                    rcases hIn with hQ' | hPq
                    · left; rw [hEqS] at hQ'; rw [hpq] at hQ' ⊢; rw [hW, List.cons_append]; exact List.mem_cons_of_mem _ hQ'
                    · right; rw [hqE, hU] at hPq; exact hqE.symm ▸ (List.mem_filter.mp hPq).1
                  obtain ⟨t, ht⟩ := hQ q hqp hInOld
                  rw [hpq, hW, List.cons_append] at ht
                  rcases List.mem_cons.mp ht with hEq | hTail
                  · injection hEq with _ hReqEq; exact absurd hReqEq hEqR
                  · exact ⟨t, by rw [hpq, hEqS]; exact hTail⟩
            · -- `(p, q) ≠ e`
              have hInOld : .req req ∈ wire (r.stateAt k) (p, q) ++ (node (r.stateAt k) p).outbox q ∨
                  req ∈ (node (r.stateAt k) q).pending := by
                rcases hIn with hQ' | hPq
                · left
                  rw [hOtherW _ hpq] at hQ'
                  rcases List.mem_append.mp hQ' with h1 | h2
                  · exact List.mem_append_left _ h1
                  · apply List.mem_append_right
                    by_cases hp2 : p = e.2
                    · subst hp2
                      cases m with
                      | req _ =>
                        rw [hU] at h2; dsimp only at h2
                        by_cases hq1 : q = e.1
                        · subst hq1; rw [Function.update_self, List.mem_append, List.mem_singleton] at h2
                          rcases h2 with hOld | hEqM
                          · exact hOld
                          · cases hEqM
                        · rw [Function.update_of_ne hq1] at h2; exact h2
                      | ack _ => rw [hU] at h2; exact h2
                      | rel _ _ => rw [hU] at h2; exact h2
                    · rw [hOtherN _ hp2] at h2; exact h2
                · right
                  by_cases hq2 : q = e.2
                  · subst hq2
                    cases m with
                    | req req0 =>
                      rw [hU] at hPq; dsimp only at hPq
                      rcases List.mem_append.mp hPq with hOld | hNew
                      · exact hOld
                      · rw [List.mem_singleton.mp hNew] at hOrg
                        have : e = (p, e.2) := Prod.ext (hEM.2.1.symm.trans hOrg) rfl
                        exact absurd this.symm hpq
                    | ack _ => rw [hU] at hPq; exact hPq
                    | rel _ _ => rw [hU] at hPq; exact (List.mem_filter.mp hPq).1
                  · rw [hOtherN _ hq2] at hPq; exact hPq
              obtain ⟨t, ht⟩ := hQ q hqp hInOld
              refine ⟨t, ?_⟩
              rw [hOtherW _ hpq]
              rcases List.mem_append.mp ht with h1 | h2
              · exact List.mem_append_left _ h1
              · apply List.mem_append_right
                by_cases hp2 : p = e.2
                · subst hp2
                  cases m with
                  | req _ =>
                    rw [hU]; dsimp only
                    by_cases hq1 : q = e.1
                    · subst hq1; rw [Function.update_self]; exact List.mem_append_left _ h2
                    · rw [Function.update_of_ne hq1]; exact h2
                  | ack _ => rw [hU]; exact h2
                  | rel _ _ => rw [hU]; exact h2
                · rw [hOtherN _ hp2]; exact h2

/-- Helper: under weak fairness, if `phase_p = .critical` with `myReq_p = some req` at step `k0`,
then `p` eventually exits `.critical` (setting `myReq_p = none` and broadcasting `.rel`). -/
private lemma fair_critical_eventually_exits {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {p : Fin n} {req : ReqId n}
    (hCrit0 : (node (r.stateAt k0) p).phase = .critical)
    (hMy0 : (node (r.stateAt k0) p).myReq = some req) :
    ∃ k ≥ k0, (node (r.stateAt k) p).myReq ≠ some req := by
  have hOrg : req.origin = p := ((lamport_mutex_active_invariant fair.1 k0).1 p).2 req hMy0 |>.1
  have hAdv := fair_stage_advance fair ⟨.inl p, .inl none⟩
    (fun m => (node (r.stateAt m) p).phase = .critical ∧ (node (r.stateAt m) p).myReq = some req)
    (fun m => (node (r.stateAt m) p).myReq ≠ some req)
    ⟨hCrit0, hMy0⟩
    (by
      intro m _ ⟨hC, hMy⟩
      cases hEv : r.events.get? m with
      | none => left; simpa [Path.stateAt, hEv] using ⟨hC, hMy⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        simp only [Path.stateAt, hEv]
        rcases node_step_of_exec fair.1 hEv p with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · left; rw [hEq]; exact ⟨hC, hMy⟩
        · cases a with
          | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m) p).phase ≠ .idle := (by rw [hC]; decide); simp only [hNeIdle, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hC, hMy⟩
          | respond _ u => cases u; obtain ⟨_, hT, _⟩ := hSt; rw [hC] at hT; cases hT
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]; exact ⟨hC, hMy⟩
          | internal _ u => cases u; obtain ⟨_, _, _, _, _, hU⟩ := hSt; right; rw [hU]; simp
          | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; left; rw [hU]; exact ⟨hC, hMy⟩
          | receive _ ms => obtain ⟨_, hU⟩ := hSt; left; cases ms <;> (rw [hU]; exact ⟨hC, hMy⟩))
    (fun m _ ⟨hC, hMy⟩ => exit_enabled (r.stateAt m) p req hC hMy hOrg)
    (by
      intro m _ a cfg' _ hEv hMem
      cases a with
      | internal u d =>
        cases d
        have hu : u = p := hMem; rcases hu.symm with rfl
        rcases node_step_of_exec fair.1 hEv p with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · simp only [Path.stateAt, hEv]; rw [hU]; simp
      | _ => cases hMem)
  exact hAdv

/-- Predicate: request `req` is still present anywhere in the network at configuration `cfg`
(as an active `myReq`, in any `pending`, or as an in-flight `.req req` message). -/
private def ReqPresent {n : Nat} (cfg : MutexConfig n) (req : ReqId n) : Prop :=
  (node cfg req.origin).myReq = some req ∨
  (∃ q : Fin n, req ∈ (node cfg q).pending) ∨
  (∃ q : Fin n, .req req ∈ wire cfg (req.origin, q) ++ (node cfg req.origin).outbox q)

/-- **Lamport Mutual Exclusion Lockout-Freedom (Liveness, Lamport 1978; Lynch §20.1.4)**:
In any weakly fair execution `fair : r.IsFairExecution (tasks n)`, whenever process `i` is in
`.trying` at step `k0`, there exists `k ≥ k0` at which process `i` is in `.critical`. -/
theorem lamport_mutex_eventually_enters {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {i : Fin n}
    (hTry0 : (node (r.stateAt k0) i).phase = .trying) :
    ∃ k ≥ k0, (node (r.stateAt k) i).phase = .critical := by
  classical
  have hMy0Ex : ∃ ri, (node (r.stateAt k0) i).myReq = some ri := by
    cases h : (node (r.stateAt k0) i).myReq with
    | none => have := ((lamport_mutex_active_invariant fair.1 k0).1 i).1.mpr h; rw [hTry0] at this; cases this
    | some ri => exact ⟨ri, rfl⟩
  obtain ⟨ri, hMy0⟩ := hMy0Ex
  have hOrgI : ri.origin = i := ((lamport_mutex_active_invariant fair.1 k0).1 i).2 ri hMy0 |>.1
  -- Step 1: Wait until `i` either enters `.critical` or receives `lastSeen_i p > ri.ts` from every `p ≠ i`!
  obtain ⟨kStab, hkStab, hRes⟩ := fair_eventually_acked fair hTry0 hMy0
  rcases hRes with hCrit | ⟨hTryS, hMyS, hAckS⟩
  · exact ⟨kStab, hkStab, hCrit⟩
  -- For all `m ≥ kStab`, every `p ≠ i` has `clock_p ≥ lastSeen_i p > ri.ts`!
  have hClkGt : ∀ m ≥ kStab, ∀ p : Fin n, p ≠ i → ri.ts < (node (r.stateAt m) p).clock := by
    intro m hm p hpi
    have h1 := hAckS p hpi
    have h2 := (lamport_mutex_fifo_monotone fair.1 kStab p i hpi).1
    have h3 := mutex_clock_le_of_le fair.1 p hm
    omega
  -- Finite universe of all `ReqId n` with `ts ≤ ri.ts` and `reqLt r' ri`:
  let univReqs : Finset (ReqId n) :=
    ((Finset.range (ri.ts + 1)).product Finset.univ).image (fun p => ⟨p.1, p.2⟩)
  let remReqs : Nat → Finset (ReqId n) := fun m =>
    univReqs.filter (fun req => reqLt req ri ∧ ReqPresent (r.stateAt m) req)
  have hMemUniv : ∀ req : ReqId n, reqLt req ri → req ∈ univReqs := by
    intro req hlt
    exact Finset.mem_image.mpr ⟨(req.ts, req.origin),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (reqLt_ts_le hlt)), Finset.mem_univ _⟩,
      by cases req; rfl⟩
  -- Key monotonicity: while `i` has not entered `.critical` (so `phase_i = .trying`, `myReq_i = some ri`),
  -- NO new request with `reqLt req ri` can EVER become present (`remReqs (m + 1) ⊆ remReqs m`)!
  have hRemMono : ∀ m ≥ kStab,
      (node (r.stateAt m) i).phase = .trying → (node (r.stateAt m) i).myReq = some ri →
      remReqs (m + 1) ⊆ remReqs m := by
    intro m hm hTryM hMyM req hIn
    simp only [remReqs, Finset.mem_filter] at hIn ⊢
    refine ⟨hIn.1, hIn.2.1, ?_⟩
    have hPres1 := hIn.2.2
    have hMB := lamport_mutex_msg_bound fair.1 m
    cases hEv : r.events.get? m with
    | none => simpa [ReqPresent, Path.stateAt, hEv] using hPres1
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [ReqPresent, Path.stateAt, hEv] at hPres1
      cases a with
      | invoke u x =>
        cases x
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt m) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            have hui : u ≠ i := by intro h; subst h; rw [hTryM] at hId; cases hId
            have hNewNe : req ≠ ⟨(node (r.stateAt m) u).clock + 1, u⟩ := by
              intro hEq; have := hClkGt m hm u hui; have := reqLt_ts_le hIn.2.1; rw [hEq] at this; dsimp only at this; omega
            rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
            · left
              by_cases ho : req.origin = u
              · rw [ho, hU] at hMy; injection hMy with hEq; exact absurd hEq.symm hNewNe
              · rw [hOther _ ho] at hMy; exact hMy
            · right; left; refine ⟨q, ?_⟩
              by_cases hq : q = u
              · subst hq; rw [hU] at hP; dsimp only at hP
                rcases List.mem_append.mp hP with hOld | hNew
                · exact hOld
                · exact absurd (List.mem_singleton.mp hNew) hNewNe
              · rw [hOther _ hq] at hP; exact hP
            · right; right; refine ⟨q, ?_⟩
              rw [hW] at hQ
              by_cases ho : req.origin = u
              · rw [ho, hU] at hQ; dsimp only at hQ
                by_cases hq : q = u
                · simp only [hq, ↓reduceIte] at hQ; rw [ho, hq]; exact hQ
                · simp only [hq, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ
                  rcases hQ with hOld | hNew
                  · rw [ho]; exact List.mem_append.mpr hOld
                  · injection hNew with hEq; exact absurd hEq hNewNe
              · rw [hOther _ ho] at hQ; exact hQ
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            simpa [ReqPresent, hAll, hW] using hPres1
      | respond u y =>
        cases y
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt m) v).myReq ∧
            (node cfg' v).pending = (node (r.stateAt m) v).pending ∧
            (node cfg' v).outbox = (node (r.stateAt m) v).outbox := fun v => by
          rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl, rfl⟩
        rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
        · exact Or.inl (by rw [(hPres _).1] at hMy; exact hMy)
        · exact Or.inr (Or.inl ⟨q, by rw [(hPres q).2.1] at hP; exact hP⟩)
        · exact Or.inr (Or.inr ⟨q, by rw [hW, (hPres _).2.2] at hQ; exact hQ⟩)
      | stop _ =>
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
          rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        simpa [ReqPresent, hN, hW] using hPres1
      | internal u d =>
        cases d
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · left
            by_cases ho : req.origin = u
            · rw [ho, hU] at hMy; cases hMy
            · rw [hOther _ ho] at hMy; exact hMy
          · right; left; refine ⟨q, ?_⟩
            by_cases hq : q = u
            · subst hq; rw [hU] at hP; exact (List.mem_filter.mp hP).1
            · rw [hOther _ hq] at hP; exact hP
          · right; right; refine ⟨q, ?_⟩
            rw [hW] at hQ
            by_cases ho : req.origin = u
            · rw [ho, hU] at hQ; dsimp only at hQ
              by_cases hq : q = u
              · simp only [hq, ↓reduceIte] at hQ; rw [ho, hq]; exact hQ
              · simp only [hq, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ
                rcases hQ with hOld | hNew
                · rw [ho]; exact List.mem_append.mpr hOld
                · cases hNew
            · rw [hOther _ ho] at hQ; exact hQ
      | send e ms =>
        have hW := wire_send_of_exec fair.1 hEv
        rcases node_step_of_exec fair.1 hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
            wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          have hQEq : ∀ s d, wire cfg' (s, d) ++ (node cfg' s).outbox d =
              wire (r.stateAt m) (s, d) ++ (node (r.stateAt m) s).outbox d := by
            intro s d
            by_cases hsd : (s, d) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB, List.append_assoc]; rfl
            · rw [hOtherW _ hsd]
              by_cases hs : s = e.1
              · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt m) v).myReq ∧
              (node cfg' v).pending = (node (r.stateAt m) v).pending := fun v => by
            by_cases hv : v = e.1
            · subst hv; rw [hU]; exact ⟨rfl, rfl⟩
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl⟩
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · exact Or.inl (by rw [(hPres _).1] at hMy; exact hMy)
          · exact Or.inr (Or.inl ⟨q, by rw [(hPres q).2] at hP; exact hP⟩)
          · exact Or.inr (Or.inr ⟨q, by rw [hQEq] at hQ; exact hQ⟩)
      | receive e ms =>
        have hW := wire_recv_of_exec fair.1 hEv
        rcases node_step_of_exec fair.1 hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
            wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hInE : ms ∈ wire (r.stateAt m) e ++ (node (r.stateAt m) e.1).outbox e.2 := by
            rw [hW]; exact List.mem_cons_self
          have hEM := hMB.1 e.1 e.2 ms hInE
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · left
            by_cases ho : req.origin = e.2
            · rw [ho] at hMy; cases ms <;> (rw [hU] at hMy; exact ho ▸ hMy)
            · rw [hOtherN _ ho] at hMy; exact hMy
          · by_cases hq : q = e.2
            · subst hq
              cases ms with
              | req req0 =>
                rw [hU] at hP; dsimp only at hP
                rcases List.mem_append.mp hP with hOld | hNew
                · exact Or.inr (Or.inl ⟨e.2, hOld⟩)
                · rw [List.mem_singleton.mp hNew]
                  exact Or.inr (Or.inr ⟨e.2, by rw [hEM.2.1, show (e.1, e.2) = e from Prod.eta e, hW, List.cons_append]; exact List.mem_cons_self⟩)
              | ack _ => rw [hU] at hP; exact Or.inr (Or.inl ⟨e.2, hP⟩)
              | rel _ _ => rw [hU] at hP; exact Or.inr (Or.inl ⟨e.2, (List.mem_filter.mp hP).1⟩)
            · rw [hOtherN _ hq] at hP; exact Or.inr (Or.inl ⟨q, hP⟩)
          · right; right; refine ⟨q, ?_⟩
            rcases List.mem_append.mp hQ with hWr | hOB
            · apply List.mem_append_left
              by_cases heq : (req.origin, q) = e
              · rw [heq, hW]; exact List.mem_cons_of_mem _ (heq ▸ hWr)
              · rw [hOtherW _ heq] at hWr; exact hWr
            · apply List.mem_append_right
              by_cases ho : req.origin = e.2
              · rw [ho] at hOB
                cases ms with
                | req _ =>
                  rw [hU] at hOB; dsimp only at hOB
                  by_cases hq1 : q = e.1
                  · subst hq1; rw [Function.update_self, List.mem_append, List.mem_singleton] at hOB
                    rcases hOB with hOld | hEqM
                    · exact ho ▸ hOld
                    · cases hEqM
                  · rw [Function.update_of_ne hq1] at hOB; exact ho ▸ hOB
                | ack _ => rw [hU] at hOB; exact ho ▸ hOB
                | rel _ _ => rw [hU] at hOB; exact ho ▸ hOB
              · rw [hOtherN _ ho] at hOB; exact hOB
  -- Step 2: Strong induction on `(remReqs k).card`!
  have hDesc : ∀ d : Nat, ∀ k ≥ kStab, (remReqs k).card ≤ d →
      (node (r.stateAt k) i).phase = .trying → (node (r.stateAt k) i).myReq = some ri →
      ∃ k' ≥ k, (node (r.stateAt k') i).phase = .critical := by
    intro d
    induction d with
    | zero =>
      intro k hk hCard hTryK hMyK
      -- `remReqs k = ∅`, so while `i` stays in `.trying`, `remReqs m = ∅` and `respond i ()` is enabled!
      have hAdv := fair_stage_advance fair ⟨.inl i, .inr ()⟩
        (fun m => k ≤ m ∧ (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some ri ∧ (remReqs m).card = 0)
        (fun m => (node (r.stateAt m) i).phase = .critical)
        ⟨le_rfl, hTryK, hMyK, Nat.eq_zero_of_le_zero hCard⟩
        (by
          intro m _ ⟨hkm, hTryM, hMyM, hC0⟩
          have hSub := hRemMono m (le_trans hk hkm) hTryM hMyM
          have hC1 : (remReqs (m + 1)).card = 0 := Nat.eq_zero_of_le_zero (by have := Finset.card_le_card hSub; omega)
          cases hEv : r.events.get? m with
          | none => left; refine ⟨Nat.le_succ_of_le hkm, ?_, ?_, hC1⟩ <;> simpa [Path.stateAt, hEv]
          | some pair =>
            rcases pair with ⟨a, cfg'⟩
            simp only [Path.stateAt, hEv]
            rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
            · left; exact ⟨Nat.le_succ_of_le hkm, by rw [hEq]; exact hTryM, by rw [hEq]; exact hMyM, hC1⟩
            · cases a with
              | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m) i).phase ≠ .idle := (by rw [hTryM]; decide); simp only [hNeIdle, ↓reduceIte] at hU; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; right; rw [hU]
              | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [hTryM] at hC; cases hC
              | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | receive _ ms => obtain ⟨_, hU⟩ := hSt; left; cases ms <;> exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩)
        (by
          intro m _ ⟨hkm, hTryM, hMyM, hC0⟩
          have hAckM : IsAcked i (node (r.stateAt m) i) ri := fun p hpi =>
            Nat.lt_of_lt_of_le (hAckS p hpi) (mutex_lastSeen_monotone fair.1 i p (le_trans hk hkm))
          have hMinM : IsMinPending (node (r.stateAt m) i) ri := by
            intro r' hr' hne
            rcases reqLt_trichotomy ri r' with hlt | rfl | hgt
            · exact hlt
            · exact absurd rfl hne
            · exfalso
              have hMem : r' ∈ remReqs m := by
                simp only [remReqs, Finset.mem_filter]
                exact ⟨hMemUniv r' hgt, hgt, Or.inr (Or.inl ⟨i, hr'⟩)⟩
              have hPos := Finset.card_pos.mpr ⟨r', hMem⟩
              omega
          exact enter_enabled (r.stateAt m) i ri hTryM hMyM hOrgI hAckM hMinM)
        (by
          intro m _ a cfg' _ hEv hMem
          cases a with
          | respond u y =>
            cases y; have hu : u = i := hMem; rcases hu.symm with rfl
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
            · simp [role, PointToPoint.control] at hAbs
            · simp only [Path.stateAt, hEv]; rw [hU]
          | _ => cases hMem)
      exact hAdv
    | succ d ih =>
      intro k hk hCard hTryK hMyK
      by_cases hEmpty : (remReqs k).card = 0
      · -- Already 0, recurse via `ih` with `0 ≤ d`!
        exact ih k hk (by omega) hTryK hMyK
      · -- `remReqs k` is nonempty! Pick its `reqLt`-minimum element `rStar`!
        have hNonempty : (remReqs k).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
        let score : ReqId n → Nat := fun x => x.ts * n + x.origin.1
        obtain ⟨rStar, hStarMem, hStarMin⟩ := Finset.exists_min_image (remReqs k) score hNonempty
        have hStarLtI : reqLt rStar ri := (Finset.mem_filter.mp hStarMem).2.1
        let pStar := rStar.origin
        -- Helper: if `i` enters `.critical` at any step `m ≥ k`, we are done!
        by_cases hCritAny : ∃ kc ≥ k, (node (r.stateAt kc) i).phase = .critical
        · exact hCritAny
        -- Otherwise, `i` stays in `.trying` with `myReq = some ri` for all `m ≥ k`, so `remReqs` is monotone non-increasing!
        have hStayI : ∀ m ≥ k, (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some ri := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact ⟨hTryK, hMyK⟩
          | succ m' hm' ihS =>
            cases hEv : r.events.get? m' with
            | none => simpa [Path.stateAt, hEv] using ihS
            | some pair =>
              rcases pair with ⟨a, cfg'⟩
              simp only [Path.stateAt, hEv]
              rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
              · rw [hEq]; exact ihS
              · cases a with
                | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m') i).phase ≠ .idle := (by rw [ihS.1]; decide); simp only [hNeIdle, ↓reduceIte] at hU; rw [hU]; exact ihS
                | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; exfalso; exact hCritAny ⟨m' + 1, Nat.le_succ_of_le hm', by simp only [Path.stateAt, hEv]; rw [hU]⟩
                | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ihS
                | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [ihS.1] at hC; cases hC
                | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ihS
                | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ihS)
        have hRemSub : ∀ m ≥ k, remReqs m ⊆ remReqs k := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact Finset.Subset.rfl
          | succ m' hm' ihSub =>
            exact Finset.Subset.trans (hRemMono m' (le_trans hk hm') (hStayI m' hm').1 (hStayI m' hm').2) ihSub
        -- Minimality of `rStar`: at ANY `m ≥ k`, NO `r' ∈ pending_{pStar}` can satisfy `reqLt r' rStar`!
        have hStarIsMinPending : ∀ m ≥ k, IsMinPending (node (r.stateAt m) pStar) rStar := by
          intro m hm r' hr' hne
          rcases reqLt_trichotomy rStar r' with hlt | rfl | hgt
          · exact hlt
          · exact absurd rfl hne
          · exfalso
            have hltI : reqLt r' ri := reqLt_trans hgt hStarLtI
            have hInM : r' ∈ remReqs m := by
              simp only [remReqs, Finset.mem_filter]
              exact ⟨hMemUniv r' hltI, hltI, Or.inr (Or.inl ⟨pStar, hr'⟩)⟩
            have hSc := hStarMin r' (hRemSub m hm hInM)
            rcases hgt with hltTs | ⟨hEqTs, hLtOrg⟩
            · have h1 : r'.ts * n + r'.origin.1 < (r'.ts + 1) * n := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r'.origin.2 _
              have h2 : (r'.ts + 1) * n ≤ rStar.ts * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hltTs)
              dsimp only [score] at hSc; omega
            · dsimp only [score] at hSc; rw [hEqTs] at hSc; omega
        -- Step A: Show there exists `kRel ≥ k` at which `(node (r.stateAt kRel) pStar).myReq ≠ some rStar`!
        have hEventuallyNotMy : ∃ kRel ≥ k, (node (r.stateAt kRel) pStar).myReq ≠ some rStar := by
          by_cases hMyS : (node (r.stateAt k) pStar).myReq = some rStar
          · -- `pStar` is currently holding `rStar` (either `.trying` or `.critical`)!
            have hPhaseNotIdle : (node (r.stateAt k) pStar).phase ≠ .idle := by
              intro hId; have := ((lamport_mutex_active_invariant fair.1 k).1 pStar).1.mp hId; rw [hMyS] at this; cases this
            cases hPh : (node (r.stateAt k) pStar).phase with
            | idle => exact absurd hPh hPhaseNotIdle
            | critical => exact fair_critical_eventually_exits fair hPh hMyS
            | trying =>
              obtain ⟨kAck, hkAck, hResP⟩ := fair_eventually_acked fair hPh hMyS
              rcases hResP with hCritP | ⟨hTryP, hMyP, hAckP⟩
              · -- `pStar` entered `.critical` at `kAck`! Check if `myReq` is still `some rStar`:
                by_cases hStill : (node (r.stateAt kAck) pStar).myReq = some rStar
                · obtain ⟨kRel, hkRel, hNe⟩ := fair_critical_eventually_exits fair hCritP hStill
                  exact ⟨kRel, le_trans hkAck hkRel, hNe⟩
                · exact ⟨kAck, hkAck, hStill⟩
              · -- `pStar` is acked AND `rStar` is `IsMinPending` for all `m ≥ kAck`, so `respond pStar ()` fires!
                have hEnterP := fair_stage_advance fair ⟨.inl pStar, .inr ()⟩
                  (fun m => kAck ≤ m ∧ (node (r.stateAt m) pStar).phase = .trying ∧ (node (r.stateAt m) pStar).myReq = some rStar)
                  (fun m => (node (r.stateAt m) pStar).phase = .critical ∨ (node (r.stateAt m) pStar).myReq ≠ some rStar)
                  ⟨le_rfl, hTryP, hMyP⟩
                  (by
                    intro m _ ⟨hmA, hT, hM⟩
                    cases hEv : r.events.get? m with
                    | none => left; refine ⟨Nat.le_succ_of_le hmA, ?_, ?_⟩ <;> simpa [Path.stateAt, hEv]
                    | some pair =>
                      rcases pair with ⟨a, cfg'⟩
                      simp only [Path.stateAt, hEv]
                      rcases node_step_of_exec fair.1 hEv pStar with ⟨_, hEq⟩ | ⟨_, hSt⟩
                      · left; exact ⟨Nat.le_succ_of_le hmA, by rw [hEq]; exact hT, by rw [hEq]; exact hM⟩
                      · cases a with
                        | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m) pStar).phase ≠ .idle := (by rw [hT]; decide); simp only [hNeIdle, ↓reduceIte] at hU; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; right; left; rw [hU]
                        | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [hT] at hC; cases hC
                        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | receive _ ms => obtain ⟨_, hU⟩ := hSt; left; cases ms <;> exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩)
                  (fun m _ ⟨hmA, hT, hM⟩ =>
                    enter_enabled (r.stateAt m) pStar rStar hT hM rfl
                      (fun q hqp => Nat.lt_of_lt_of_le (hAckP q hqp) (mutex_lastSeen_monotone fair.1 pStar q hmA))
                      (hStarIsMinPending m (le_trans hkAck hmA)))
                  (by
                    intro m _ a cfg' _ hEv hMem
                    cases a with
                    | respond u y =>
                      cases y; have hu : u = pStar := hMem; rcases hu.symm with rfl
                      rcases node_step_of_exec fair.1 hEv pStar with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
                      · simp [role, PointToPoint.control] at hAbs
                      · left; simp only [Path.stateAt, hEv]; rw [hU]
                    | _ => cases hMem)
                obtain ⟨kC, hkC, hCritP | hNeP⟩ := hEnterP
                · by_cases hStill : (node (r.stateAt kC) pStar).myReq = some rStar
                  · obtain ⟨kRel, hkRel, hNe⟩ := fair_critical_eventually_exits fair hCritP hStill
                    exact ⟨kRel, le_trans hkAck (le_trans hkC hkRel), hNe⟩
                  · exact ⟨kC, le_trans hkAck hkC, hStill⟩
                · exact ⟨kC, le_trans hkAck hkC, hNeP⟩
          · exact ⟨k, le_rfl, hMyS⟩
        -- Step B: Once `(node (r.stateAt kRel) pStar).myReq ≠ some rStar`, `rStar` can NEVER become `myReq` again
        -- (since `clock_{pStar} ≥ rStar.ts`), AND by `RelCleanInv`, for every `q ≠ pStar`, if `.req rStar` or `rStar ∈ pending_q`
        -- is still present, there is a `.rel t rStar` in `wire (pStar, q) ++ outbox_{pStar} q` which weak fairness delivers,
        -- completely erasing `rStar` from `q`!
        obtain ⟨kRel, hkRel, hNotMy⟩ := hEventuallyNotMy
        have hNotMyForever : ∀ m ≥ kRel, (node (r.stateAt m) pStar).myReq ≠ some rStar := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact hNotMy
          | succ m' hm' ihN =>
            cases hEv : r.events.get? m' with
            | none => simpa [Path.stateAt, hEv] using ihN
            | some pair =>
              rcases pair with ⟨a, cfg'⟩
              simp only [Path.stateAt, hEv]
              rcases node_step_of_exec fair.1 hEv pStar with ⟨_, hEq⟩ | ⟨_, hSt⟩
              · rw [hEq]; exact ihN
              · cases a with
                | invoke _ u =>
                  cases u; obtain ⟨_, hU⟩ := hSt
                  split_ifs at hU with hId
                  · rw [hU]; dsimp only; intro hEq; injection hEq with hEqR
                    have hMBk := lamport_mutex_msg_bound fair.1 k
                    have hClkLe : rStar.ts ≤ (node (r.stateAt k) pStar).clock := by
                      rcases (Finset.mem_filter.mp hStarMem).2.2 with hM | ⟨q, hP⟩ | ⟨q, hQ⟩
                      · exact (hMBk.2.2 pStar rStar hM).2
                      · exact hMBk.2.1 q rStar hP
                      · exact (hMBk.1 pStar q (.req rStar) hQ).2.2
                    have hMono := mutex_clock_le_of_le fair.1 pStar (le_trans hkRel hm')
                    have hTs : (node (r.stateAt m') pStar).clock + 1 = rStar.ts := congrArg ReqId.ts hEqR
                    omega
                  · rw [hU]; exact ihN
                | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; rw [hU]; exact ihN
                | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ihN
                | internal _ u => cases u; obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; simp
                | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ihN
                | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ihN)
        -- For every `q ≠ pStar`, eventually `rStar ∉ pending_q ∧ .req rStar ∉ wire (pStar, q) ++ outbox_{pStar} q` (and stays gone forever!):
        have hCleanPeer : ∀ q : Fin n, q ≠ pStar → ∃ kq ≥ kRel,
            ∀ m ≥ kq, rStar ∉ (node (r.stateAt m) q).pending ∧
              .req rStar ∉ wire (r.stateAt m) (pStar, q) ++ (node (r.stateAt m) pStar).outbox q := by
          intro q hqp
          -- First show: once BOTH are false at some `m0 ≥ kRel`, they stay false forever!
          have hStayGone : ∀ m0 ≥ kRel,
              (rStar ∉ (node (r.stateAt m0) q).pending ∧
               .req rStar ∉ wire (r.stateAt m0) (pStar, q) ++ (node (r.stateAt m0) pStar).outbox q) →
              ∀ m ≥ m0, rStar ∉ (node (r.stateAt m) q).pending ∧
                .req rStar ∉ wire (r.stateAt m) (pStar, q) ++ (node (r.stateAt m) pStar).outbox q := by
            intro m0 hm0 hGone0 m hm
            induction m, hm using Nat.le_induction with
            | base => exact hGone0
            | succ m' hm' ihG =>
              have hMBm := lamport_mutex_msg_bound fair.1 m'
              have hNotMyM' := hNotMyForever (m' + 1) (le_trans hm0 (Nat.le_succ_of_le hm'))
              cases hEv : r.events.get? m' with
              | none => simpa [Path.stateAt, hEv] using ihG
              | some pair =>
                rcases pair with ⟨a, cfg'⟩
                simp only [Path.stateAt, hEv] at hNotMyM' ⊢
                cases a with
                | invoke u x =>
                  cases x
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
                  · simp [role, PointToPoint.control, listener] at hAbs
                  · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                      · exact hEq
                      · exact absurd hV.symm hv
                    by_cases hId : (node (r.stateAt m') u).phase = .idle
                    · simp only [hId, ↓reduceIte] at hU
                      constructor
                      · by_cases hqu : q = u
                        · subst hqu; rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                          rintro (hOld | hEq)
                          · exact ihG.1 hOld
                          · exact hqp (congrArg ReqId.origin hEq).symm
                        · rw [hOther _ hqu]; exact ihG.1
                      · rw [hW]
                        by_cases hpu : pStar = u
                        · rw [hpu, hU]; dsimp only
                          simp only [hpu ▸ hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton]
                          rintro (hOld | hEqM)
                          · exact ihG.2 (by rw [hpu]; exact List.mem_append.mpr hOld)
                          · injection hEqM with hEqR; exact hNotMyM' (by rw [hpu, hU, hEqR])
                        · rw [hOther _ hpu]; exact ihG.2
                    · simp only [hId, ↓reduceIte] at hU
                      have hAll : ∀ v, node cfg' v = node (r.stateAt m') v := fun v => by
                        by_cases hv : v = u
                        · subst hv; exact hU
                        · exact hOther v hv
                      simpa [hAll, hW] using ihG
                | respond u y =>
                  cases y
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  have hPres : ∀ v, (node cfg' v).pending = (node (r.stateAt m') v).pending ∧
                      (node cfg' v).outbox = (node (r.stateAt m') v).outbox := fun v => by
                    rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
                    · rw [hEq]; exact ⟨rfl, rfl⟩
                    · rw [hU]; exact ⟨rfl, rfl⟩
                  rw [(hPres q).1, (hPres pStar).2, hW]; exact ihG
                | stop _ =>
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  have hN : ∀ v, node cfg' v = node (r.stateAt m') v := fun v => by
                    rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
                  simpa [hN, hW] using ihG
                | internal u d =>
                  cases d
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
                  · simp [role, PointToPoint.control] at hAbs
                  · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                      · exact hEq
                      · exact absurd hV.symm hv
                    constructor
                    · by_cases hqu : q = u
                      · subst hqu; rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact ihG.1 h.1
                      · rw [hOther _ hqu]; exact ihG.1
                    · rw [hW]
                      by_cases hpu : pStar = u
                      · rw [hpu, hU]; dsimp only
                        simp only [hpu ▸ hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton]
                        rintro (hOld | hEqM)
                        · exact ihG.2 (by rw [hpu]; exact List.mem_append.mpr hOld)
                        · cases hEqM
                      · rw [hOther _ hpu]; exact ihG.2
                | send e ms =>
                  have hW := wire_send_of_exec fair.1 hEv
                  rcases node_step_of_exec fair.1 hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
                  · simp [role, PointToPoint.control, completeTopo] at hAbs
                  · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
                      · exact hEq
                      · exact absurd hS.symm hv
                    have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m') d := fun d hd =>
                      wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
                    constructor
                    · by_cases hq1 : q = e.1
                      · subst hq1; rw [hU]; exact ihG.1
                      · rw [hOtherN _ hq1]; exact ihG.1
                    · by_cases heq : (pStar, q) = e
                      · rcases e with ⟨es, ed⟩; injection heq with h1 h2; subst h2
                        rw [h1, hW, hU]; dsimp only; rw [Function.update_self]
                        rw [h1, hOB] at ihG
                        rw [List.append_assoc]; exact ihG.2
                      · rw [hOtherW _ heq]
                        by_cases hp1 : pStar = e.1
                        · have hq2 : q ≠ e.2 := fun h => heq (Prod.ext hp1 h)
                          rw [hp1, hU]; dsimp only; rw [Function.update_of_ne hq2]; rw [← hp1]; exact ihG.2
                        · rw [hOtherN _ hp1]; exact ihG.2
                | receive e ms =>
                  have hW := wire_recv_of_exec fair.1 hEv
                  rcases node_step_of_exec fair.1 hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
                  · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
                  · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
                      · exact hEq
                      · exact absurd hD.symm hv
                    have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m') d := fun d hd =>
                      wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
                    have hEM := hMBm.1 e.1 e.2 ms (by rw [hW]; exact List.mem_cons_self)
                    constructor
                    · by_cases hq2 : q = e.2
                      · subst hq2
                        cases ms with
                        | req req0 =>
                          rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                          rintro (hOld | rfl)
                          · exact ihG.1 hOld
                          · have heq : (pStar, e.2) = e := Prod.ext hEM.2.1 rfl
                            exact ihG.2 (List.mem_append_left _ (by rw [heq, hW]; exact List.mem_cons_self))
                        | ack _ => rw [hU]; exact ihG.1
                        | rel _ _ => rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact ihG.1 h.1
                      · rw [hOtherN _ hq2]; exact ihG.1
                    · intro hIn
                      rcases List.mem_append.mp hIn with hWr | hOB
                      · apply ihG.2; apply List.mem_append_left
                        by_cases heq : (pStar, q) = e
                        · rw [heq, hW]; exact List.mem_cons_of_mem _ (heq ▸ hWr)
                        · rw [hOtherW _ heq] at hWr; exact hWr
                      · apply ihG.2; apply List.mem_append_right
                        by_cases hp2 : pStar = e.2
                        · rw [hp2] at hOB ⊢; cases ms with
                          | req _ =>
                            rw [hU] at hOB; dsimp only at hOB
                            by_cases hq1 : q = e.1
                            · subst hq1; rw [Function.update_self, List.mem_append, List.mem_singleton] at hOB
                              rcases hOB with hOld | hEqM
                              · exact hOld
                              · cases hEqM
                            · rw [Function.update_of_ne hq1] at hOB; exact hOB
                          | ack _ => rw [hU] at hOB; exact hOB
                          | rel _ _ => rw [hU] at hOB; exact hOB
                        · rw [hOtherN _ hp2] at hOB; exact hOB
          -- Now check at `kRel`: either already gone, or by `RelCleanInv` there is `.rel t rStar` in `wire (pStar, q) ++ outbox_{pStar} q`!
          by_cases hGone : rStar ∉ (node (r.stateAt kRel) q).pending ∧
              .req rStar ∉ wire (r.stateAt kRel) (pStar, q) ++ (node (r.stateAt kRel) pStar).outbox q
          · exact ⟨kRel, le_rfl, hStayGone kRel le_rfl hGone⟩
          · have hSome : .req rStar ∈ wire (r.stateAt kRel) (pStar, q) ++ (node (r.stateAt kRel) pStar).outbox q ∨
                rStar ∈ (node (r.stateAt kRel) q).pending := by tauto
            obtain ⟨t, ht⟩ := (lamport_mutex_rel_clean_invariant fair.1 kRel pStar rStar rfl hNotMy).2 q hqp hSome
            have hDeliv : ∃ kD ≥ kRel, ∃ cfgD, r.events.get? kD = some (.receive (pStar, q) (.rel t rStar), cfgD) := by
              rcases List.mem_append.mp ht with hWr | hOB
              · exact fair_wire_delivers_mem fair hWr
              · exact fair_outbox_delivers_mem fair hOB
            obtain ⟨kD, hkD, cfgD, hEvD⟩ := hDeliv
            -- Immediately after `kD`, `rStar ∉ pending_q` AND `.req rStar ∉ wire (pStar, q) ++ outbox_{pStar} q`!
            have hGoneD : rStar ∉ (node (r.stateAt (kD + 1)) q).pending ∧
                .req rStar ∉ wire (r.stateAt (kD + 1)) (pStar, q) ++ (node (r.stateAt (kD + 1)) pStar).outbox q := by
              simp only [Path.stateAt, hEvD]
              have hW := wire_recv_of_exec fair.1 hEvD
              rcases node_step_of_exec fair.1 hEvD q with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
              · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
              · have hEqP : node cfgD pStar = node (r.stateAt kD) pStar := by
                  rcases node_step_of_exec fair.1 hEvD pStar with ⟨_, hEq⟩ | ⟨_, hD, _⟩
                  · exact hEq
                  · exact absurd hD hqp
                constructor
                · rw [hU]; dsimp only; rw [List.mem_filter]; simp
                · rw [hEqP]; intro hIn
                  have hPW := (lamport_mutex_fifo_monotone fair.1 kD pStar q hqp.symm).2.2
                  rw [hW, List.cons_append, List.pairwise_cons] at hPW
                  have hGt : t < rStar.ts := hPW.1 (.req rStar) hIn
                  have hLt : rStar.ts < t := (lamport_mutex_msg_bound fair.1 kD).1 pStar q (.rel t rStar) (by rw [hW]; exact List.mem_cons_self) |>.2.2.1
                  omega
            exact ⟨kD + 1, Nat.le_succ_of_le hkD, hStayGone (kD + 1) (Nat.le_succ_of_le hkD) hGoneD⟩
        -- Take max `kDone` over all `q ≠ pStar`!
        let f : Fin n → Nat := fun q => if h : q ≠ pStar then (hCleanPeer q h).choose else kRel
        let kDone := Finset.univ.sup f ⊔ kRel
        have hkDoneGe : kRel ≤ kDone := le_sup_right
        have hStarGone : rStar ∉ remReqs kDone := by
          simp only [remReqs, Finset.mem_filter]; intro h
          rcases h.2.2 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · exact hNotMyForever kDone hkDoneGe hMy
          · by_cases hqp : q = pStar
            · subst hqp; exact (lamport_mutex_rel_clean_invariant fair.1 kDone pStar rStar rfl (hNotMyForever kDone hkDoneGe)).1 hP
            · have hLe : f q ≤ kDone := le_trans (Finset.le_sup (Finset.mem_univ q)) le_sup_left
              have hfq : f q = (hCleanPeer q hqp).choose := by simp [f, hqp]
              rw [hfq] at hLe
              exact ((hCleanPeer q hqp).choose_spec.2 kDone hLe).1 hP
          · by_cases hqp : q = pStar
            · subst hqp
              have hMBd := lamport_mutex_msg_bound fair.1 kDone
              exact (hMBd.1 pStar pStar (.req rStar) hQ).1 rfl
            · have hLe : f q ≤ kDone := le_trans (Finset.le_sup (Finset.mem_univ q)) le_sup_left
              have hfq : f q = (hCleanPeer q hqp).choose := by simp [f, hqp]
              rw [hfq] at hLe
              exact ((hCleanPeer q hqp).choose_spec.2 kDone hLe).2 hQ
        have hSubDone : remReqs kDone ⊂ remReqs k :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hRemSub kDone (le_trans hkRel hkDoneGe), fun hEq => hStarGone (hEq ▸ hStarMem)⟩
        have hCardLt : (remReqs kDone).card < (remReqs k).card := Finset.card_lt_card hSubDone
        obtain ⟨k', hk'Ge, hC'⟩ := ih kDone (le_trans hk (le_trans hkRel hkDoneGe)) (by omega)
          (hStayI kDone (le_trans hkRel hkDoneGe)).1 (hStayI kDone (le_trans hkRel hkDoneGe)).2
        exact ⟨k', le_trans (le_trans hkRel hkDoneGe) hk'Ge, hC'⟩
  obtain ⟨k', hk'Ge, hC'⟩ := hDesc (remReqs kStab).card kStab le_rfl le_rfl hTryS hMyS
  exact ⟨k', le_trans hkStab hk'Ge, hC'⟩

end DistributedAlgorithms.LogicalTime.LamportMutex

