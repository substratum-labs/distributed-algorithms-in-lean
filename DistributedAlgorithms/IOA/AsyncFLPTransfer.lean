import Mathlib.Tactic
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence

/-!
# Chapter 17 — §17.4 Asynchronous Network FLP Impossibility & Simulation Transfer

This module formalizes the two signature consequences of Chapter 17's bidirectional simulations
(Lynch §17.4, pp. 566–571):

1. **§17.4.1 Asynchronous Network FLP Impossibility via Shared-Memory Simulation**:
   - We define a deterministic asynchronous point-to-point FIFO network consensus protocol
     `NetConsensusProtocol n M Local` whose processes execute `send`, `recv` (non-blocking FIFO
     dequeue), `decide`, and `noop` steps over directed FIFO channels `(src, dst) : Fin n × Fin n`.
   - Using the §17.1 SWSR channel-log simulation (`compileNetToSM`), we compile any
     `NetConsensusProtocol n M Local` into a deterministic shared-memory read/write register
     program `ReadWriteWaitFree.Program n (Fin n × Fin n) (List M) (SMState n M Local)` where
     register `(src, dst)` holds the append-only log of messages sent on `(src, dst)`, each
     sender caches its own outgoing logs, and each receiver maintains its own delivery cursor.
   - We prove an exact step-by-step simulation invariant (`compileNetToSM_simulates_config`,
     `compileNetToSM_simulates_events`, `compileNetToSM_execEvent_decision`), showing that
     `compileNetToSM Net` preserves agreement, unanimity, and 1-stop termination.
   - Composing `compileNetToSM` with Chapter 12's `ReadWriteSingleFailure.core_theorem_12_8`
     immediately yields **Asynchronous Network FLP Impossibility** (`async_network_flp_impossibility`):
     for `n ≥ 2`, no deterministic asynchronous point-to-point network protocol solves binary
     consensus tolerating even a single stopping failure!

2. **§17.4.2 General `f < n / 2` Shared-Memory-to-Network Safety Transfer**:
   - Given any shared-memory algorithm whose executions are determined by a linearized sequence
     of atomic register operations, replacing each atomic register with any linearizable
     `f`-resilient network implementation (such as §17.3.3 MWMR ABD for `n > 2f`) preserves
     every linearizable safety property (`sm_to_net_safety_transfer`).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.FLPTransfer

open DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
open DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

/-! ## §17.4.1 Asynchronous Point-to-Point FIFO Network Consensus Model -/

/-- Single atomic step of a process in a deterministic asynchronous FIFO network protocol:
- `send dst msg next`: enqueue `msg` onto directed FIFO channel `(i, dst)` and transition to `next`.
- `recv src onMsg`: poll directed FIFO channel `(src, i)`; if `m :: rest`, dequeue `m` and
  transition to `onMsg (some m)`; if empty, leave channel empty and transition to `onMsg none`.
- `decide b next`: emit binary decision `b` and transition to `next`.
- `noop next`: perform a local transition without touching any channel. -/
inductive NetOp (n : Nat) (M State : Type) where
  | send (dst : Fin n) (msg : M) (next : State)
  | recv (src : Fin n) (onMsg : Option M → State)
  | decide (val : Bool) (next : State)
  | noop (next : State)

/-- A deterministic asynchronous point-to-point FIFO network binary consensus protocol on `Fin n`. -/
structure NetConsensusProtocol (n : Nat) (M State : Type) where
  initState : Fin n → Bool → State
  stepOp : Fin n → State → NetOp n M State

/-- Global network configuration: per-process local states and per-edge FIFO queues. -/
structure NetConfig (n : Nat) (M State : Type) where
  locals : Fin n → State
  queues : (Fin n × Fin n) → List M

/-- Initial network configuration for binary input vector `inputs : Fin n → Bool` (all queues empty). -/
def NetConsensusProtocol.initConfig {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) : NetConfig n M State where
  locals i := Net.initState i (inputs i)
  queues _ := []

/-- Execute one step of actor `i` in `NetConfig`. -/
def NetConsensusProtocol.stepConfig {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (c : NetConfig n M State) (i : Fin n) :
    NetConfig n M State :=
  match Net.stepOp i (c.locals i) with
  | .send dst msg next =>
    { locals := Function.update c.locals i next
      queues := Function.update c.queues (i, dst) (c.queues (i, dst) ++ [msg]) }
  | .recv src onMsg =>
    match c.queues (src, i) with
    | [] =>
      { locals := Function.update c.locals i (onMsg none)
        queues := c.queues }
    | m :: rest =>
      { locals := Function.update c.locals i (onMsg (some m))
        queues := Function.update c.queues (src, i) rest }
  | .decide _ next =>
    { locals := Function.update c.locals i next
      queues := c.queues }
  | .noop next =>
    { locals := Function.update c.locals i next
      queues := c.queues }

/-- Decision emitted (if any) when actor `i` takes a step in configuration `c`. -/
def NetConsensusProtocol.stepDecision {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (c : NetConfig n M State) (i : Fin n) :
    Option (Fin n × Bool) :=
  match Net.stepOp i (c.locals i) with
  | .decide b _ => some (i, b)
  | _ => none

/-- Run a finite schedule `π : List (Fin n)` from configuration `c`. -/
def NetConsensusProtocol.runConfig {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) :
    NetConfig n M State → List (Fin n) → NetConfig n M State
  | c, [] => c
  | c, i :: rest => Net.runConfig (Net.stepConfig c i) rest

/-- Collect all `(actor, decision)` pairs emitted during finite schedule `π`. -/
def NetConsensusProtocol.runDecisions {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) :
    NetConfig n M State → List (Fin n) → List (Fin n × Bool)
  | _, [] => []
  | c, i :: rest =>
    match Net.stepDecision c i with
    | some d => d :: Net.runDecisions (Net.stepConfig c i) rest
    | none => Net.runDecisions (Net.stepConfig c i) rest

/-- Predicate: value `b` is decided by some process during prefix `π` on `inputs`. -/
def NetConsensusProtocol.PrefixDecided {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) (π : List (Fin n)) (b : Bool) : Prop :=
  ∃ i : Fin n, (i, b) ∈ Net.runDecisions (Net.initConfig inputs) π

/-- Decision emitted by actor `i` at step `t` of an infinite schedule `σ : Schedule n`. -/
def NetConsensusProtocol.execDecisionAt {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) (σ : Schedule n) (t : Nat) :
    Option (Fin n × Bool) :=
  Net.stepDecision (Net.runConfig (Net.initConfig inputs) (Schedule.take σ t)) (σ t)

/-- **1-Stop Asynchronous Network Binary Consensus Specification**:
- `agreement`: no two processes ever decide different values on any finite prefix.
- `unanimity`: if all inputs equal `v`, any decision equals `v`.
- `termination`: under every schedule in which all processes except at most one optional
  `stopped : Option (Fin n)` are scheduled cofinally, every cofinal process eventually decides. -/
structure NetOneStopConsensus {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) : Prop where
  agreement :
    ∀ (inputs : Fin n → Bool) (π : List (Fin n)) (b₁ b₂ : Bool),
      Net.PrefixDecided inputs π b₁ →
      Net.PrefixDecided inputs π b₂ →
      b₁ = b₂
  unanimity :
    ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i : Fin n, inputs i = v) →
      Net.PrefixDecided inputs π b →
      b = v
  termination :
    ∀ (stopped : Option (Fin n)) (inputs : Fin n → Bool) (σ : Schedule n),
      (∀ j : Fin n, some j ≠ stopped → Cofinal σ j) →
      ∀ i : Fin n, Cofinal σ i →
        ∃ t : Nat, ∃ b : Bool, Net.execDecisionAt inputs σ t = some (i, b)

/-! ## §17.4.2 SWSR Shared-Memory Compiler (`compileNetToSM`) -/

/-- Simulated local state of process `i` in shared memory:
- `inner`: the process's network protocol state `State`.
- `outLogs dst`: cached append-only log of messages `i` has sent to `dst` (matching register `(i, dst)`).
- `delivered src`: count of messages `i` has dequeued from `src` (cursor into register `(src, i)`). -/
structure SMState (n : Nat) (M State : Type) where
  inner : State
  outLogs : Fin n → List M
  delivered : Fin n → Nat

/-- Compile any asynchronous FIFO network protocol `Net` into a deterministic atomic read/write
shared-memory program `ReadWriteWaitFree.Program n (Fin n × Fin n) (List M) (SMState n M State)`
using the §17.1 SWSR channel-log simulation (one SWSR log register per directed edge). -/
def compileNetToSM {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) :
    Program n (Fin n × Fin n) (List M) (SMState n M State) where
  initState i b :=
    { inner := Net.initState i b
      outLogs := fun _ => []
      delivered := fun _ => 0 }
  initHeap _ := []
  stepOp i s :=
    match Net.stepOp i s.inner with
    | .send dst msg next =>
      let newLog := s.outLogs dst ++ [msg]
      .write (i, dst) newLog
        { s with
          inner := next
          outLogs := Function.update s.outLogs dst newLog }
    | .recv src onMsg =>
      .read (src, i) (fun log =>
        match (log.drop (s.delivered src)).head? with
        | none => { s with inner := onMsg none }
        | some m =>
          { s with
            inner := onMsg (some m)
            delivered := Function.update s.delivered src (s.delivered src + 1) })
    | .decide b next =>
      .decide b { s with inner := next }
    | .noop next =>
      .noop { s with inner := next }

/-- Simulation invariant relating a shared-memory `Config` of `compileNetToSM Net` to a
network `NetConfig` of `Net`:
1. Every process's `inner` state equals its network state.
2. Every process's cached `outLogs dst` equals the shared register `heap (i, dst)`.
3. For every directed edge `(src, dst)`, the delivery cursor `delivered src` never exceeds
   `(heap (src, dst)).length`, and dropping `delivered src` entries from `heap (src, dst)`
   yields the exact FIFO queue `queues (src, dst)`! -/
def SimInv {n : Nat} {M State : Type}
    (cSM : Config n (Fin n × Fin n) (List M) (SMState n M State))
    (cNet : NetConfig n M State) : Prop :=
  (∀ i : Fin n, (cSM.locals i).inner = cNet.locals i) ∧
  (∀ i dst : Fin n, (cSM.locals i).outLogs dst = cSM.heap (i, dst)) ∧
  (∀ src dst : Fin n, (cSM.locals dst).delivered src ≤ (cSM.heap (src, dst)).length) ∧
  (∀ src dst : Fin n, (cSM.heap (src, dst)).drop ((cSM.locals dst).delivered src) = cNet.queues (src, dst))

private lemma simInv_init {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) :
    SimInv ((compileNetToSM Net).initConfig inputs) (Net.initConfig inputs) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Nat.le_refl 0, fun _ _ => rfl⟩

private lemma simInv_step {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State)
    {cSM : Config n (Fin n × Fin n) (List M) (SMState n M State)}
    {cNet : NetConfig n M State}
    (hInv : SimInv cSM cNet) (i : Fin n) :
    SimInv ((compileNetToSM Net).stepConfig cSM i) (Net.stepConfig cNet i) := by
  obtain ⟨hInner, hOut, hLe, hDrop⟩ := hInv
  simp only [Program.stepConfig, NetConsensusProtocol.stepConfig, compileNetToSM, hInner i]
  cases hOp : Net.stepOp i (cNet.locals i) with
  | send dst msg next =>
    simp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, hInner j]
    · intro u v
      by_cases hu : u = i
      · subst hu
        by_cases hv : v = dst
        · subst hv; simp [Function.update_self]
        · have hne : (u, v) ≠ (u, dst) := fun h => hv (congrArg Prod.snd h)
          simp [Function.update_self, Function.update_of_ne hv, Function.update_of_ne hne, hOut u v]
      · have hne : (u, v) ≠ (i, dst) := fun h => hu (congrArg Prod.fst h)
        simp [Function.update_of_ne hu, Function.update_of_ne hne, hOut u v]
    · intro src d
      have hDel : ((Function.update cSM.locals i
          { cSM.locals i with inner := next, outLogs := Function.update (cSM.locals i).outLogs dst ((cSM.locals i).outLogs dst ++ [msg]) }) d).delivered src =
          (cSM.locals d).delivered src := by
        by_cases hd : d = i
        · subst hd; simp [Function.update_self]
        · simp [Function.update_of_ne hd]
      rw [hDel]
      dsimp only
      by_cases he : (src, d) = (i, dst)
      · rw [he, Function.update_self]
        have hS : src = i := congrArg Prod.fst he
        have hD : d = dst := congrArg Prod.snd he
        subst hS; subst hD
        rw [hOut src d]; simp; exact Nat.le_succ_of_le (hLe src d)
      · rw [Function.update_of_ne he]; exact hLe src d
    · intro src d
      have hDel : ((Function.update cSM.locals i
          { cSM.locals i with inner := next, outLogs := Function.update (cSM.locals i).outLogs dst ((cSM.locals i).outLogs dst ++ [msg]) }) d).delivered src =
          (cSM.locals d).delivered src := by
        by_cases hd : d = i
        · subst hd; simp [Function.update_self]
        · simp [Function.update_of_ne hd]
      rw [hDel]
      dsimp only
      by_cases he : (src, d) = (i, dst)
      · rw [he, Function.update_self, Function.update_self]
        have hS : src = i := congrArg Prod.fst he
        have hD : d = dst := congrArg Prod.snd he
        subst hS; subst hD
        rw [hOut src d, List.drop_append_of_le_length (hLe src d), hDrop src d]
      · rw [Function.update_of_ne he, Function.update_of_ne he]; exact hDrop src d
  | recv src onMsg =>
    simp only [hDrop src i]
    cases hQ : cNet.queues (src, i) with
    | nil =>
      simp only [List.head?_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj, hInner j]
      · intro u v
        by_cases hu : u = i
        · subst hu; simp [Function.update_self, hOut u v]
        · simp [Function.update_of_ne hu, hOut u v]
      · intro s d
        by_cases hd : d = i
        · subst hd; simp [Function.update_self, hLe s d]
        · simp [Function.update_of_ne hd, hLe s d]
      · intro s d
        by_cases hd : d = i
        · subst hd; simp [Function.update_self, hDrop s d]
        · simp [Function.update_of_ne hd, hDrop s d]
    | cons m rest =>
      simp only [List.head?_cons]
      have hLtLen : (cSM.locals i).delivered src < (cSM.heap (src, i)).length := by
        by_contra hGe
        have hNil : (cSM.heap (src, i)).drop ((cSM.locals i).delivered src) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hDrop src i, hQ] at hNil; cases hNil
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj, hInner j]
      · intro u v
        by_cases hu : u = i
        · subst hu; simp [Function.update_self, hOut u v]
        · simp [Function.update_of_ne hu, hOut u v]
      · intro s d
        by_cases hd : d = i
        · subst hd
          by_cases hs : s = src
          · subst hs; simp [Function.update_self]; exact hLtLen
          · simp [Function.update_self, Function.update_of_ne hs, hLe s d]
        · simp [Function.update_of_ne hd, hLe s d]
      · intro s d
        by_cases hd : d = i
        · subst hd
          by_cases hs : s = src
          · subst hs
            simp only [Function.update_self]
            have hTail : ((cSM.heap (s, d)).drop ((cSM.locals d).delivered s)).tail = rest := by
              rw [hDrop s d, hQ]; rfl
            rw [← List.tail_drop, hTail]
          · have hne : (s, d) ≠ (src, d) := fun h => hs (congrArg Prod.fst h)
            simp [Function.update_self, Function.update_of_ne hs, Function.update_of_ne hne, hDrop s d]
        · have hne : (s, d) ≠ (src, i) := fun h => hd (congrArg Prod.snd h)
          simp [Function.update_of_ne hd, Function.update_of_ne hne, hDrop s d]
  | decide b next =>
    simp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, hInner j]
    · intro u v
      by_cases hu : u = i
      · subst hu; simp [Function.update_self, hOut u v]
      · simp [Function.update_of_ne hu, hOut u v]
    · intro s d
      by_cases hd : d = i
      · subst hd; simp [Function.update_self, hLe s d]
      · simp [Function.update_of_ne hd, hLe s d]
    · intro s d
      by_cases hd : d = i
      · subst hd; simp [Function.update_self, hDrop s d]
      · simp [Function.update_of_ne hd, hDrop s d]
  | noop next =>
    simp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, hInner j]
    · intro u v
      by_cases hu : u = i
      · subst hu; simp [Function.update_self, hOut u v]
      · simp [Function.update_of_ne hu, hOut u v]
    · intro s d
      by_cases hd : d = i
      · subst hd; simp [Function.update_self, hLe s d]
      · simp [Function.update_of_ne hd, hLe s d]
    · intro s d
      by_cases hd : d = i
      · subst hd; simp [Function.update_self, hDrop s d]
      · simp [Function.update_of_ne hd, hDrop s d]

/-- **Simulation Theorem (Configurations)**: for every finite schedule `π`, `compileNetToSM Net`
maintains `SimInv` with `Net`! -/
theorem compileNetToSM_simulates_config {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) (π : List (Fin n)) :
    SimInv ((compileNetToSM Net).runConfig ((compileNetToSM Net).initConfig inputs) π)
           (Net.runConfig (Net.initConfig inputs) π) := by
  suffices h : ∀ cSM cNet, SimInv cSM cNet →
      SimInv ((compileNetToSM Net).runConfig cSM π) (Net.runConfig cNet π) from
    h _ _ (simInv_init Net inputs)
  induction π with
  | nil => intro cSM cNet h; exact h
  | cons i rest ih =>
    intro cSM cNet h
    exact ih _ _ (simInv_step Net h i)

private lemma stepEvent_decision_iff {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State)
    {cSM : Config n (Fin n × Fin n) (List M) (SMState n M State)}
    {cNet : NetConfig n M State}
    (hInv : SimInv cSM cNet) (i : Fin n) (b : Bool) :
    ((compileNetToSM Net).stepEvent cSM i).decisionOf? i = some b ↔
    Net.stepDecision cNet i = some (i, b) := by
  simp only [Program.stepEvent, NetConsensusProtocol.stepDecision, compileNetToSM, hInv.1 i]
  cases Net.stepOp i (cNet.locals i) <;> simp [Event.decisionOf?]

private lemma runEvents_decision_iff {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) :
    ∀ (π : List (Fin n))
      (cSM : Config n (Fin n × Fin n) (List M) (SMState n M State))
      (cNet : NetConfig n M State),
      SimInv cSM cNet →
      ∀ (b : Bool),
        (∃ e ∈ (compileNetToSM Net).runEvents cSM π, e.decisionVal? = some b) ↔
        (∃ i : Fin n, (i, b) ∈ Net.runDecisions cNet π)
  | [], _, _, _, _ => by simp [Program.runEvents, NetConsensusProtocol.runDecisions]
  | k :: rest, cSM, cNet, hInv, b => by
    simp only [Program.runEvents, NetConsensusProtocol.runDecisions]
    have hStepInv := simInv_step Net hInv k
    have hIH := runEvents_decision_iff Net rest _ _ hStepInv b
    have hHd : ((compileNetToSM Net).stepEvent cSM k).decisionVal? = some b ↔
        Net.stepDecision cNet k = some (k, b) := by
      simp only [Program.stepEvent, NetConsensusProtocol.stepDecision, compileNetToSM, hInv.1 k]
      cases Net.stepOp k (cNet.locals k) <;> simp [Event.decisionVal?]
    cases hDec : Net.stepDecision cNet k with
    | none =>
      have hNoHd : ((compileNetToSM Net).stepEvent cSM k).decisionVal? ≠ some b := by
        intro h; rw [hHd.mp h] at hDec; cases hDec
      constructor
      · rintro ⟨e, he, hEq⟩
        rcases List.mem_cons.mp he with rfl | htl
        · exact absurd hEq hNoHd
        · exact hIH.mp ⟨e, htl, hEq⟩
      · intro hR
        obtain ⟨e, he, hEq⟩ := hIH.mpr hR
        exact ⟨e, List.mem_cons_of_mem _ he, hEq⟩
    | some d =>
      rcases d with ⟨actor, val⟩
      have hActor : actor = k := by
        simp only [NetConsensusProtocol.stepDecision] at hDec
        cases hOp : Net.stepOp k (cNet.locals k) with
        | send _ _ _ => rw [hOp] at hDec; cases hDec
        | recv _ _ => rw [hOp] at hDec; cases hDec
        | decide _ _ => rw [hOp] at hDec; exact (Prod.mk.inj (Option.some.inj hDec)).1.symm
        | noop _ => rw [hOp] at hDec; cases hDec
      subst actor
      constructor
      · rintro ⟨e, he, hEq⟩
        rcases List.mem_cons.mp he with rfl | htl
        · have hEqV := hHd.mp hEq
          rw [hDec] at hEqV
          cases Option.some.inj hEqV
          exact ⟨k, List.mem_cons_self⟩
        · obtain ⟨j, hj⟩ := hIH.mp ⟨e, htl, hEq⟩
          exact ⟨j, List.mem_cons_of_mem _ hj⟩
      · rintro ⟨j, hj⟩
        rcases List.mem_cons.mp hj with hHead | htl
        · cases hHead
          exact ⟨(compileNetToSM Net).stepEvent cSM k, List.mem_cons_self, hHd.mpr hDec⟩
        · obtain ⟨e, he, hEq⟩ := hIH.mpr ⟨j, htl⟩
          exact ⟨e, List.mem_cons_of_mem _ he, hEq⟩

/-- **Simulation Theorem (Decisions)**: `compileNetToSM Net` decides `b` on prefix `π` iff
`Net` decides `b` on prefix `π`. -/
theorem compileNetToSM_prefixDecided_iff {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) (π : List (Fin n)) (b : Bool) :
    (compileNetToSM Net).PrefixDecided inputs π b ↔ Net.PrefixDecided inputs π b :=
  runEvents_decision_iff Net π _ _ (simInv_init Net inputs) b

/-- **§17.4.1 Asynchronous Network FLP Impossibility Theorem (Lynch §17.4 / FLP 1985)**:
For `n ≥ 2`, NO deterministic asynchronous point-to-point FIFO network protocol solves binary
consensus tolerating even a single stopping failure (`NetOneStopConsensus`), proved by compiling
the network protocol to SWSR atomic registers via `compileNetToSM` and invoking Chapter 12's
`ReadWriteSingleFailure.core_theorem_12_8`! -/
theorem async_network_flp_impossibility {n : Nat} {M State : Type}
    (hn : 2 ≤ n) (Net : NetConsensusProtocol n M State) :
    ¬ NetOneStopConsensus Net := by
  intro hCons
  have hSpec : OneStopAgreementSpec (compileNetToSM Net) := {
    agreement := fun inputs π b₁ b₂ h1 h2 =>
      hCons.agreement inputs π b₁ b₂
        ((compileNetToSM_prefixDecided_iff Net inputs π b₁).mp h1)
        ((compileNetToSM_prefixDecided_iff Net inputs π b₂).mp h2)
    unanimity := fun inputs v π b hUnif hDec =>
      hCons.unanimity inputs v π b hUnif
        ((compileNetToSM_prefixDecided_iff Net inputs π b).mp hDec)
    termination := fun stopped inputs σ hFair i hCof => by
      obtain ⟨t, b, hNetDec⟩ := hCons.termination stopped inputs σ hFair i hCof
      refine ⟨t, b, ?_⟩
      have hInv := compileNetToSM_simulates_config Net inputs (Schedule.take σ t)
      have hAct : σ t = i := by
        simp only [NetConsensusProtocol.execDecisionAt, NetConsensusProtocol.stepDecision] at hNetDec
        cases hOp : Net.stepOp (σ t) ((Net.runConfig (Net.initConfig inputs) (Schedule.take σ t)).locals (σ t)) with
        | send _ _ _ => rw [hOp] at hNetDec; cases hNetDec
        | recv _ _ => rw [hOp] at hNetDec; cases hNetDec
        | decide _ _ => rw [hOp] at hNetDec; exact (Prod.mk.inj (Option.some.inj hNetDec)).1
        | noop _ => rw [hOp] at hNetDec; cases hNetDec
      have hDecStep : Net.stepDecision (Net.runConfig (Net.initConfig inputs) (Schedule.take σ t)) (σ t) = some (σ t, b) := by
        simpa [NetConsensusProtocol.execDecisionAt, hAct] using hNetDec
      have hEv := (stepEvent_decision_iff Net hInv (σ t) b).mpr hDecStep
      simpa [Program.execEvent, Program.execConfig, hAct] using hEv
  }
  exact core_theorem_12_8 hn (compileNetToSM Net) hSpec

/-! ## §17.4.2 General `f < n / 2` Shared-Memory-to-Network Safety Transfer -/

/-- A sequential trace `seq` of atomic register `(input, output)` pairs is valid from initial
register state `s` iff it can be replayed step-by-step under `registerStep`. -/
inductive ValidRegSeq {Val : Type} :
    Val → List (Input Val × Output Val) → Prop where
  | nil (s : Val) : ValidRegSeq s []
  | cons {s s' : Val} {inp : Input Val} {out : Output Val}
      {tl : List (Input Val × Output Val)}
      (hStep : registerStep s inp out s') (hTl : ValidRegSeq s' tl) :
      ValidRegSeq s ((inp, out) :: tl)

/-- **§17.4.2 Shared-Memory-to-Network Safety Transfer**:
Given any shared-memory safety property `Safe : List (Input Val × Output Val) → Prop`
that holds on all valid sequential executions of an atomic register initialized at `v0` (`ValidRegSeq`),
ANY linearizable network implementation of that register (such as §17.2 Home-Node in reliable
networks or §17.3.3 MWMR ABD for `n > 2f`) automatically satisfies `Safe` on the linearized
trace of every network execution! -/
theorem sm_to_net_safety_transfer {Val : Type} {v0 : Val}
    {Safe : List (Input Val × Output Val) → Prop}
    (hSM : ∀ seq, ValidRegSeq v0 seq → Safe seq)
    {h : History (Input Val) (Output Val)}
    {ops : List (Chosen h)}
    (hLin : Linearization registerStep v0 h ops) :
    Safe (ops.map (fun a => (a.input, a.output))) := by
  apply hSM
  have hReplay := hLin.2.1
  suffices ∀ (s : Val) (l : List (Chosen h)), Replay registerStep s l →
      ValidRegSeq s (l.map (fun a => (a.input, a.output))) from
    this v0 ops hReplay
  intro s l hRep
  induction l generalizing s with
  | nil => exact .nil s
  | cons a tl ih =>
    obtain ⟨next, hStep, hTl⟩ := hRep
    exact .cons hStep (ih next hTl)


end DistributedAlgorithms.SharedMemoryVsNetworks.FLPTransfer
