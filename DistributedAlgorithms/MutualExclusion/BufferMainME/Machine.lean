import DistributedAlgorithms.MutualExclusion.BoundedBypass
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distributed `BufferMainME`: Machine Definition, Alphabet, and Enabledness

Lynch, *Distributed Algorithms* (1996), §10.9.2, pp. 316–319, Theorem 10.42.
Concrete single-cell atomic RMW mutual exclusion machine with shared alphabet
of exact size `n + 10`, distributed supervisor handoff, and message capture/restore.
-/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

/-! ### Shared Cell Alphabet (`n + 10` values) -/

/-- Control-message tags time-shared with arrival counts on the single atomic cell. -/
inductive Msg where
  | enterMain
  | ackMain
  | enterCrit
  | ackCrit
  | incMain
  | incBuf
  | ackXfer
  | handoffDone
  deriving DecidableEq

/-- Value stored in the single atomic RMW cell: `idle`, a bounded arrival count
in `Fin (n + 1)`, or one of the 8 control tags. -/
inductive CellVal (n : Nat) where
  | idle
  | count (c : Fin (n + 1))
  | msg (m : Msg)
  deriving DecidableEq

/-- Explicit bijection between `CellVal n` and `Fin (n + 10)`. -/
def cellValEquiv (n : Nat) : CellVal n ≃ Fin (n + 10) where
  toFun
    | .idle => ⟨0, by omega⟩
    | .msg .enterMain => ⟨1, by omega⟩
    | .msg .ackMain => ⟨2, by omega⟩
    | .msg .enterCrit => ⟨3, by omega⟩
    | .msg .ackCrit => ⟨4, by omega⟩
    | .msg .incMain => ⟨5, by omega⟩
    | .msg .incBuf => ⟨6, by omega⟩
    | .msg .ackXfer => ⟨7, by omega⟩
    | .msg .handoffDone => ⟨8, by omega⟩
    | .count c => ⟨c.val + 9, by omega⟩
  invFun k :=
    match k.val, k.isLt with
    | 0, _ => .idle
    | 1, _ => .msg .enterMain
    | 2, _ => .msg .ackMain
    | 3, _ => .msg .enterCrit
    | 4, _ => .msg .ackCrit
    | 5, _ => .msg .incMain
    | 6, _ => .msg .incBuf
    | 7, _ => .msg .ackXfer
    | 8, _ => .msg .handoffDone
    | m + 9, hlt => .count ⟨m, by omega⟩
  left_inv x := by
    cases x with
    | idle => rfl
    | msg m => cases m <;> rfl
    | count c => rfl
  right_inv k := by
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    | m + 9, _ => rfl

instance instFintypeCellVal (n : Nat) : Fintype (CellVal n) :=
  Fintype.ofEquiv (Fin (n + 10)) (cellValEquiv n).symm

/-- Exact shared-cell alphabet size: `n + 10` for all `n : Nat`. -/
theorem cellVal_card (n : Nat) : Fintype.card (CellVal n) = n + 10 := by
  rw [Fintype.card_congr (cellValEquiv n), Fintype.card_fin]

/-! ### Local Process State and Control Modes -/

/-- Local program counter of a `BufferMainME` process. -/
inductive PC where
  | rem
  | enter
  | restore (m : Msg)
  | buf
  | main
  | recvState
  | emitCrit
  | inCrit
  | supCheck
  | supDrain
  | supWaitAckMain
  | supWaitAckCrit
  | supSend
  | supWaitAckXfer
  | emitRem
  deriving DecidableEq

/-- Alignment between process control mode and user region. -/
def PC.region : PC → Region
  | .rem => .remainder
  | .enter | .restore _ | .buf | .main | .recvState | .emitCrit => .trying
  | .inCrit => .critical
  | .supCheck | .supDrain | .supWaitAckMain | .supWaitAckCrit
  | .supSend | .supWaitAckXfer | .emitRem => .exit

/-- Modes in which the process is locally ready to execute its single RMW step. -/
def PC.rmwReady : PC → Bool
  | .enter | .restore _ | .buf | .main | .recvState
  | .supCheck | .supDrain | .supWaitAckMain | .supWaitAckCrit
  | .supSend | .supWaitAckXfer => true
  | .rem | .emitCrit | .inCrit | .emitRem => false

/-- Local state of a `BufferMainME` process: control mode plus local buffer/main counts. -/
structure ProcState where
  pc   : PC
  buf  : Nat
  main : Nat
  deriving DecidableEq

/-- Initial local state of every process. -/
def initProc : ProcState := ⟨.rem, 0, 0⟩

/-- Single atomic shared cell variable. -/
inductive SharedVar where
  | cell
  deriving DecidableEq

/-- Single atomic RMW operation identifier. -/
inductive RMWOp where
  | step
  deriving DecidableEq

/-! ### Physical Counter Arithmetic and Atomic RMW Transition Function -/

/-- Zero count in `Fin (n + 1)`. -/
def finZero (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Physical saturating increment on `Fin (n + 1)`. Proved never to saturate on
reachable `enter` transitions in `Invariant.no_overflow`. -/
def incSat {n : Nat} (c : Fin (n + 1)) : Fin (n + 1) :=
  if h : c.val + 1 < n + 1 then ⟨c.val + 1, h⟩ else c

/-- Count `1` in `Fin (n + 1)` (equals `1` for every `n ≥ 1`, `0` when `n = 0`). -/
def finOneSat (n : Nat) : Fin (n + 1) := incSat (finZero n)

theorem incSat_val {n : Nat} {c : Fin (n + 1)} (h : c.val + 1 < n + 1) :
    (incSat c).val = c.val + 1 := by
  simp [incSat, h]

theorem finOneSat_val {n : Nat} (hn : 0 < n) : (finOneSat n).val = 1 := by
  have h : 0 + 1 < n + 1 := by omega
  simp [finOneSat, finZero, incSat, h]

/-- Complete atomic RMW transition table. Unmatched `(pc, cell)` pairs perform a
no-op spin `(st, cell)`. -/
def rmwStep {n : Nat} (st : ProcState) (cell : CellVal n) : ProcState × CellVal n :=
  match st.pc, cell with
  | .enter, .idle =>
      (⟨.emitCrit, 0, 0⟩, .count (finZero n))
  | .enter, .count c =>
      (⟨.buf, 0, 0⟩, .count (incSat c))
  | .enter, .msg m =>
      (⟨.restore m, 0, 0⟩, .count (finOneSat n))
  | .restore m, .count c =>
      if c.val = 0 then (⟨.buf, 0, 0⟩, .msg m) else (st, cell)
  | .buf, .msg .enterMain =>
      (⟨.main, 0, 0⟩, .msg .ackMain)
  | .main, .msg .enterCrit =>
      (⟨.recvState, 0, 0⟩, .msg .ackCrit)
  | .recvState, .count c =>
      if c.val > 0 then (⟨.recvState, st.buf + c.val, st.main⟩, .count (finZero n))
      else (st, cell)
  | .recvState, .msg .incMain =>
      (⟨.recvState, st.buf, st.main + 1⟩, .msg .ackXfer)
  | .recvState, .msg .incBuf =>
      (⟨.recvState, st.buf + 1, st.main⟩, .msg .ackXfer)
  | .recvState, .msg .handoffDone =>
      (⟨.emitCrit, st.buf, st.main⟩, .count (finZero n))
  | .supCheck, .count c =>
      if c.val > 0 then (⟨.supCheck, st.buf + c.val, st.main⟩, .count (finZero n))
      else if st.main > 0 then (⟨.supWaitAckCrit, st.buf, st.main - 1⟩, .msg .enterCrit)
      else if st.buf > 0 then (⟨.supWaitAckMain, st.buf - 1, 0⟩, .msg .enterMain)
      else (⟨.emitRem, 0, 0⟩, .idle)
  | .supDrain, .count c =>
      if c.val > 0 then (⟨.supDrain, st.buf + c.val, st.main⟩, .count (finZero n))
      else if st.buf > 0 then (⟨.supWaitAckMain, st.buf - 1, st.main⟩, .msg .enterMain)
      else (⟨.supWaitAckCrit, 0, st.main - 1⟩, .msg .enterCrit)
  | .supWaitAckMain, .count c =>
      if c.val > 0 then (⟨.supWaitAckMain, st.buf + c.val, st.main⟩, .count (finZero n))
      else (st, cell)
  | .supWaitAckMain, .msg .ackMain =>
      (⟨.supDrain, st.buf, st.main + 1⟩, .count (finZero n))
  | .supWaitAckCrit, .count c =>
      if c.val > 0 then (⟨.supWaitAckCrit, st.buf + c.val, st.main⟩, .count (finZero n))
      else (st, cell)
  | .supWaitAckCrit, .msg .ackCrit =>
      (⟨.supSend, st.buf, st.main⟩, .count (finZero n))
  | .supSend, .count c =>
      if c.val > 0 then (⟨.supSend, st.buf + c.val, st.main⟩, .count (finZero n))
      else if st.main > 0 then (⟨.supWaitAckXfer, st.buf, st.main - 1⟩, .msg .incMain)
      else if st.buf > 0 then (⟨.supWaitAckXfer, st.buf - 1, 0⟩, .msg .incBuf)
      else (⟨.emitRem, 0, 0⟩, .msg .handoffDone)
  | .supWaitAckXfer, .count c =>
      if c.val > 0 then (⟨.supWaitAckXfer, st.buf + c.val, st.main⟩, .count (finZero n))
      else (st, cell)
  | .supWaitAckXfer, .msg .ackXfer =>
      (⟨.supSend, st.buf, st.main⟩, .count (finZero n))
  | _, _ => (st, cell)

/-! ### Chapter 9 Shared-Memory Signature and Machine -/

/-- Single-cell shared-memory signature for `BufferMainME`. -/
def signature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := CellVal n
  Proc _ := ProcState
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions for `BufferMainME`. Inputs are receptive everywhere. -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) →
    ProcState → ProcState → Prop
  | .input, .tryEntry, p, q => q = (if p.pc = .rem then ⟨.enter, 0, 0⟩ else p)
  | .input, .release, p, q => q = (if p.pc = .inCrit then ⟨.supCheck, p.buf, p.main⟩ else p)
  | .output, .grant, p, q => p.pc = .emitCrit ∧ q = ⟨.inCrit, p.buf, p.main⟩
  | .output, .done, p, q => p.pc = .emitRem ∧ q = ⟨.rem, 0, 0⟩

/-- RMW readiness depends only on the local program counter. -/
def accessReady (_ : RMWOp) (p : ProcState) : Prop :=
  p.pc.rmwReady = true

/-- RMW outcome relation directly given by `rmwStep`. -/
def accessOutcome {n : Nat} (_ : RMWOp) (p : ProcState) (old : CellVal n)
    (q : ProcState) (new : CellVal n) : Prop :=
  p.pc.rmwReady = true ∧ (q, new) = rmwStep p old

/-- The concrete distributed `BufferMainME` mutual exclusion machine for `n` processes. -/
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = initProc
  varStart _ v := v = .idle
  userStart _ _ := True
  procInit _ := ⟨initProc, rfl⟩
  varInit _ := ⟨.idle, rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun _ _ a p old q new => accessOutcome a p old q new
  accessTotal := @fun _ _ _ p hready v =>
    ⟨(rmwStep p v).1, (rmwStep p v).2, hready, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change ProcState at p
    cases a with
    | tryEntry => exact ⟨if p.pc = .rem then ⟨.enter, 0, 0⟩ else p, rfl⟩
    | release => exact ⟨if p.pc = .inCrit then ⟨.supCheck, p.buf, p.main⟩ else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

/-! ### State Projections, Step Projection, Enabledness, and Fairness -/

section BasicLemmas

variable {n : Nat}

abbrev ClosedRun (U : Collection (signature n)) :=
  Path (Config U) (Label (signature n))

def procAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : ProcState :=
  s.1.proc i

abbrev pcAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : PC :=
  (procAt s i).pc

abbrev bufAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : Nat :=
  (procAt s i).buf

abbrev mainAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : Nat :=
  (procAt s i).main

def cellAt {U : Collection (signature n)} (s : Config U) : CellVal n :=
  s.1.heap .cell

theorem pc_eq_rem_of_region {pc : PC} (h : pc.region = .remainder) : pc = .rem := by
  cases pc <;> simp_all [PC.region]

theorem pc_eq_inCrit_of_region {pc : PC} (h : pc.region = .critical) : pc = .inCrit := by
  cases pc <;> simp_all [PC.region]

theorem step_proc_ne {U : Collection (signature n)} {s t : Config U} {i j : Fin n}
    {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hne : j ≠ i) :
    procAt t j = procAt s j := by
  cases op with
  | port d b => cases d <;> exact st.1.2 j hne
  | internal a => exact nomatch a
  | access x a => exact st.1.2 j hne
  | user a => exact nomatch a

theorem step_pc_ne {U : Collection (signature n)} {s t : Config U} {i j : Fin n}
    {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hne : j ≠ i) :
    pcAt t j = pcAt s j :=
  congrArg ProcState.pc (step_proc_ne st hne)

theorem step_buf_ne {U : Collection (signature n)} {s t : Config U} {i j : Fin n}
    {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hne : j ≠ i) :
    bufAt t j = bufAt s j :=
  congrArg ProcState.buf (step_proc_ne st hne)

theorem step_main_ne {U : Collection (signature n)} {s t : Config U} {i j : Fin n}
    {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hne : j ≠ i) :
    mainAt t j = mainAt s j :=
  congrArg ProcState.main (step_proc_ne st hne)

theorem step_region_ne {U : Collection (signature n)} {s t : Config U} {i j : Fin n}
    {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hne : j ≠ i) :
    regionAt U t j = regionAt U s j :=
  congrArg U.region (st.2.2 j hne)

/-- Concrete effect projection of any step of `closed (machine n) U`. -/
inductive StepEffect {U : Collection (signature n)}
    (s t : Config U) (i : Fin n) : Op (ports (signature n)) i → Prop where
  | tryEntry :
      pcAt s i = .rem → procAt t i = ⟨.enter, 0, 0⟩ →
      regionAt U s i = .remainder → regionAt U t i = .trying →
      cellAt t = cellAt s →
      StepEffect s t i (.port .input .tryEntry)
  | release :
      pcAt s i = .inCrit → procAt t i = ⟨.supCheck, bufAt s i, mainAt s i⟩ →
      regionAt U s i = .critical → regionAt U t i = .exit →
      cellAt t = cellAt s →
      StepEffect s t i (.port .input .release)
  | grant :
      pcAt s i = .emitCrit → procAt t i = ⟨.inCrit, bufAt s i, mainAt s i⟩ →
      regionAt U t i = .critical → cellAt t = cellAt s →
      StepEffect s t i (.port .output .grant)
  | done :
      pcAt s i = .emitRem → procAt t i = ⟨.rem, 0, 0⟩ →
      regionAt U t i = .remainder → cellAt t = cellAt s →
      StepEffect s t i (.port .output .done)
  | rmw :
      (pcAt s i).rmwReady = true →
      (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s) →
      regionAt U t i = regionAt U s i →
      StepEffect s t i (.access .cell .step)

theorem step_effect {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    {op : Op (ports (signature n)) i}
    (hreg : regionAt U s i = (pcAt s i).region)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    StepEffect s t i op := by
  cases op with
  | port d b =>
    cases d with
    | input =>
      have hsend := U.sends st.2.1
      have hheap : cellAt t = cellAt s := congrArg (fun h => h .cell) st.1.1.2
      cases b with
      | tryEntry =>
        have hp : pcAt s i = .rem := pc_eq_rem_of_region (hreg.symm.trans hsend.1)
        have hq : procAt t i = ⟨.enter, 0, 0⟩ := by
          have hstep : procAt t i = (if pcAt s i = .rem then ⟨.enter, 0, 0⟩ else procAt s i) :=
            st.1.1.1
          simpa [hp] using hstep
        exact .tryEntry hp hq hsend.1 hsend.2 hheap
      | release =>
        have hp : pcAt s i = .inCrit := pc_eq_inCrit_of_region (hreg.symm.trans hsend.1)
        have hq : procAt t i = ⟨.supCheck, bufAt s i, mainAt s i⟩ := by
          have hstep : procAt t i =
              (if pcAt s i = .inCrit then ⟨.supCheck, bufAt s i, mainAt s i⟩ else procAt s i) :=
            st.1.1.1
          simpa [hp] using hstep
        exact .release hp hq hsend.1 hsend.2 hheap
    | output =>
      have hrecv := U.receives st.2.1
      have hheap : cellAt t = cellAt s := congrArg (fun h => h .cell) st.1.1.2
      cases b with
      | grant => exact .grant st.1.1.1.1 st.1.1.1.2 hrecv hheap
      | done => exact .done st.1.1.1.1 st.1.1.1.2 hrecv hheap
  | internal a => exact nomatch a
  | access x a =>
    cases x
    cases a
    have huser : regionAt U t i = regionAt U s i := congrArg U.region st.2.1
    rcases st.1.1.2.1 with ⟨hready, hout⟩
    exact .rmw hready hout huser
  | user a => exact nomatch a

/-- A process is enabled iff its local control mode is in an active region (`.trying` or `.exit`). -/
theorem enabled_iff_active {U : Collection (signature n)} {s : Config U} {i : Fin n} :
    Enabled (machine n) U s i ↔ Active (pcAt s i).region := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        rcases hready with ⟨q, hq⟩
        cases b with
        | grant =>
          have hp : pcAt s i = .emitCrit := hq.1
          simp [hp, PC.region, Active]
        | done =>
          have hp : pcAt s i = .emitRem := hq.1
          simp [hp, PC.region, Active]
    | internal a => exact nomatch a
    | access x a =>
      cases x; cases a
      have hr : (pcAt s i).rmwReady = true := hready
      cases hp : pcAt s i <;> simp [hp, PC.rmwReady, PC.region, Active] at hr ⊢
    | user a => exact hready.elim
  · intro hact
    cases hp : pcAt s i with
    | rem => simp [hp, PC.region, Active] at hact
    | inCrit => simp [hp, PC.region, Active] at hact
    | emitCrit =>
      exact ⟨.port .output .grant, ⟨⟨.inCrit, bufAt s i, mainAt s i⟩, hp, rfl⟩⟩
    | emitRem =>
      exact ⟨.port .output .done, ⟨⟨.rem, 0, 0⟩, hp, rfl⟩⟩
    | enter | restore _ | buf | main | recvState
    | supCheck | supDrain | supWaitAckMain | supWaitAckCrit
    | supSend | supWaitAckXfer =>
      refine ⟨.access .cell .step, ?_⟩
      change (pcAt s i).rmwReady = true
      simp [hp, PC.rmwReady]

/-- Weak fairness specialized to per-process tasks. -/
def ProcessFair {U : Collection (signature n)} (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

theorem step_owned_from_emitCrit {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hreg : regionAt U s i = (pcAt s i).region)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .emitCrit) :
    op = .port .output .grant := by
  cases step_effect hreg st <;> simp_all [processOp, PC.rmwReady]

theorem step_owned_from_emitRem {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hreg : regionAt U s i = (pcAt s i).region)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .emitRem) :
    op = .port .output .done := by
  cases step_effect hreg st <;> simp_all [processOp, PC.rmwReady]

theorem step_owned_from_rmwReady {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hreg : regionAt U s i = (pcAt s i).region)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hr : (pcAt s i).rmwReady = true) :
    op = .access .cell .step := by
  cases step_effect hreg st with
  | tryEntry | release => simp [processOp] at hown
  | grant hp _ _ _ => simp [hp, PC.rmwReady] at hr
  | done hp _ _ _ => simp [hp, PC.rmwReady] at hr
  | rmw _ _ _ => rfl

/-! ### Reusable `Finset` and Discrete-Path Helpers -/

theorem sum_eq_of_eq_ne {f g : Fin n → Nat} {i : Fin n}
    (hne : ∀ j, j ≠ i → g j = f j) :
    (∑ j : Fin n, g j) + f i = (∑ j : Fin n, f j) + g i := by
  have h1 : g i + ∑ j ∈ Finset.univ.erase i, g j = ∑ j : Fin n, g j :=
    Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have h2 : f i + ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin n, f j :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, g j = ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
  omega

theorem card_filter_eq_of_eq_ne {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] {i : Fin n}
    (hne : ∀ j, j ≠ i → (q j ↔ p j)) :
    (Finset.univ.filter q).card + (if p i then 1 else 0) =
    (Finset.univ.filter p).card + (if q i then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_eq_of_eq_ne (f := fun j => if p j then 1 else 0)
    (g := fun j => if q j then 1 else 0) (i := i) fun j hj => by
      by_cases hp : p j
      · simp [hp, (hne j hj).mpr hp]
      · have hq : ¬ q j := fun h => hp ((hne j hj).mp h)
        simp [hp, hq]

theorem sum_eq_single_of_zero {f : Fin n → Nat} {i : Fin n}
    (hzero : ∀ j, j ≠ i → f j = 0) :
    (∑ j : Fin n, f j) = f i := by
  have h1 : f i + ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin n, f j :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 : ∑ j ∈ Finset.univ.erase i, f j = 0 :=
    Finset.sum_eq_zero fun j hj => hzero j (Finset.ne_of_mem_erase hj)
  omega

theorem card_filter_pos_of_mem {p : Fin n → Prop} [DecidablePred p] {i : Fin n} (hi : p i) :
    1 ≤ (Finset.univ.filter p).card :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem exists_of_card_filter_pos {p : Fin n → Prop} [DecidablePred p]
    (hpos : 0 < (Finset.univ.filter p).card) : ∃ i : Fin n, p i := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

theorem all_not_of_card_filter_zero {p : Fin n → Prop} [DecidablePred p]
    (hz : (Finset.univ.filter p).card = 0) : ∀ i : Fin n, ¬ p i := by
  intro i hi
  have hpos := card_filter_pos_of_mem hi
  omega

theorem card_filter_disjoint_add_two_le {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] {a b : Fin n}
    (hdisj : ∀ j, ¬ (p j ∧ q j)) (hab : a ≠ b)
    (hpa : ¬ p a) (hqa : ¬ q a) (hpb : ¬ p b) (hqb : ¬ q b) :
    (Finset.univ.filter p).card + (Finset.univ.filter q).card + 2 ≤ n := by
  rw [Finset.card_filter, Finset.card_filter]
  let indAB : Fin n → Nat := fun j => if j = a ∨ j = b then 1 else 0
  have hAB : ∑ j : Fin n, indAB j = 2 := by
    have h1 : indAB a + ∑ j ∈ Finset.univ.erase a, indAB j = ∑ j : Fin n, indAB j :=
      Finset.add_sum_erase Finset.univ indAB (Finset.mem_univ a)
    have hbmem : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have h2 : indAB b + ∑ j ∈ (Finset.univ.erase a).erase b, indAB j =
        ∑ j ∈ Finset.univ.erase a, indAB j :=
      Finset.add_sum_erase (Finset.univ.erase a) indAB hbmem
    have h3 : ∑ j ∈ (Finset.univ.erase a).erase b, indAB j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjb : j ≠ b := Finset.ne_of_mem_erase hj
      have hja : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [indAB, hja, hjb]
    have ha1 : indAB a = 1 := by simp [indAB]
    have hb1 : indAB b = 1 := by simp [indAB]
    omega
  have hle : ∑ j : Fin n,
      ((if p j then 1 else 0) + (if q j then 1 else 0) + indAB j) ≤
      ∑ _j : Fin n, (1 : Nat) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hja : j = a
    · subst hja; simp [indAB, hpa, hqa]
    · by_cases hjb : j = b
      · subst hjb; simp [indAB, hpb, hqb]
      · simp only [indAB, hja, hjb, or_self, ↓reduceIte, Nat.add_zero]
        by_cases hp : p j
        · have hq : ¬ q j := fun hq => hdisj j ⟨hp, hq⟩
          simp [hp, hq]
        · by_cases hq : q j <;> simp [hp, hq]
  have hsum1 : ∑ _j : Fin n, (1 : Nat) = n := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAB, hsum1] at hle
  exact hle

/-- Discrete intermediate-value lemma: if `P a` holds and `¬ P b` with `a ≤ b`,
there is a step `w ∈ [a, b)` transitioning from `P w` to `¬ P (w + 1)`. -/
theorem exists_exit_pred {P : Nat → Prop} {a b : Nat}
    (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ w, a ≤ w ∧ w < b ∧ P w ∧ ¬ P (w + 1) := by
  induction b with
  | zero =>
    have h0 : a = 0 := Nat.le_zero.mp hab
    subst h0
    exact (hb ha).elim
  | succ b ih =>
    have hab' : a ≤ b := by
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact (hb ha).elim
      · exact Nat.le_of_lt_succ hlt
    by_cases hPb : P b
    · exact ⟨b, hab', Nat.lt_succ_self b, hPb, hb⟩
    · obtain ⟨w, haw, hwb, hw1, hw2⟩ := ih hab' hPb
      exact ⟨w, haw, Nat.lt_trans hwb (Nat.lt_succ_self b), hw1, hw2⟩

end BasicLemmas

end DistributedAlgorithms.MutualExclusion.BufferMainME
