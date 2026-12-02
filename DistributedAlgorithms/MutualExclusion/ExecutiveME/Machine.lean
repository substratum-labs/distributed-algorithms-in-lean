import DistributedAlgorithms.MutualExclusion.BoundedBypass
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distributed `ExecutiveME`: Machine Definition, Alphabet, and Transition Witnesses

Lynch, *Distributed Algorithms* (1996), §10.9.3, Theorem 10.43 (refining Algorithm C of
Burns et al., JACM 29(1), §3.4, pp. 192–194).

Concrete single-cell atomic RMW mutual exclusion machine adapting `BufferMainME` to
shared alphabet size `n / 2 + 13` (`idle`, arrival counts `0 .. ⌊n / 2⌋`, the eight
ordinary control/transfer tags, `sleep` (`STOP`), `wake` (`GO`), and `ackWake`).
-/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

/-! ### Shared Cell Alphabet (`n / 2 + 13` values) -/

/-- Half-capacity arrival threshold `h = ⌊n / 2⌋`. -/
def half (n : Nat) : Nat := n / 2

theorem half_zero : half 0 = 0 := rfl

theorem half_one : half 1 = 0 := rfl

theorem half_pos_of_two_le {n : Nat} (hn : 2 ≤ n) : 0 < half n := by
  unfold half
  omega

/-- Control-message tags time-shared with arrival counts on the single atomic cell.
Extends `BufferMainME.Msg` with `sleep` (`STOP`), `wake` (`GO`), and `ackWake`. -/
inductive Msg where
  | enterMain
  | ackMain
  | enterCrit
  | ackCrit
  | incMain
  | incBuf
  | ackXfer
  | handoffDone
  | sleep
  | wake
  | ackWake
  deriving DecidableEq

/-- Ordinary control tags exclude `sleep` (`STOP`), which has dedicated priority and
is never captured into `restore` or an executive's private `held` slot. -/
def Msg.isOrdinary : Msg → Bool
  | .sleep => false
  | _ => true

/-- Value stored in the single atomic RMW cell: `idle`, a bounded arrival count
in `Fin (half n + 1)`, or one of the 11 control tags. -/
inductive CellVal (n : Nat) where
  | idle
  | count (c : Fin (half n + 1))
  | msg (m : Msg)
  deriving DecidableEq

/-- Explicit bijection between `CellVal n` and `Fin (half n + 13)`. -/
def cellValEquiv (n : Nat) : CellVal n ≃ Fin (half n + 13) where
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
    | .msg .sleep => ⟨9, by omega⟩
    | .msg .wake => ⟨10, by omega⟩
    | .msg .ackWake => ⟨11, by omega⟩
    | .count c => ⟨c.val + 12, by omega⟩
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
    | 9, _ => .msg .sleep
    | 10, _ => .msg .wake
    | 11, _ => .msg .ackWake
    | m + 12, hlt => .count ⟨m, by omega⟩
  left_inv x := by
    cases x with
    | idle => rfl
    | msg m => cases m <;> rfl
    | count c => rfl
  right_inv k := by
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ => rfl
    | m + 12, _ => rfl

instance instFintypeCellVal (n : Nat) : Fintype (CellVal n) :=
  Fintype.ofEquiv (Fin (half n + 13)) (cellValEquiv n).symm

/-- Exact shared-cell alphabet size: `half n + 13` for all `n : Nat`. -/
theorem cellVal_card (n : Nat) : Fintype.card (CellVal n) = half n + 13 := by
  rw [Fintype.card_congr (cellValEquiv n), Fintype.card_fin]

/-- Exact shared-cell alphabet size written directly in terms of `n / 2`. -/
theorem cellVal_card_eq_div (n : Nat) : Fintype.card (CellVal n) = n / 2 + 13 :=
  cellVal_card n

/-! ### Local Process State and Control Modes -/

/-- Local program counter of an `ExecutiveME` process.
Adds five mutually exclusive executive/sleep/wake modes (`execWork`, `execWaitStop`,
`execOwnFree`, `asleep`, `supWaitAckWake`) to `BufferMainME.PC`. -/
inductive PC where
  | rem
  | enter
  | execWork
  | execWaitStop
  | execOwnFree
  | asleep
  | restore (m : Msg)
  | buf
  | main
  | recvState
  | emitCrit
  | inCrit
  | supCheck
  | supDrain
  | supWaitAckWake
  | supWaitAckMain
  | supWaitAckCrit
  | supSend
  | supWaitAckXfer
  | emitRem
  deriving DecidableEq

/-- Alignment between process control mode and Chapter 10 user region. -/
def PC.region : PC → Region
  | .rem => .remainder
  | .enter | .execWork | .execWaitStop | .execOwnFree | .asleep
  | .restore _ | .buf | .main | .recvState | .emitCrit => .trying
  | .inCrit => .critical
  | .supCheck | .supDrain | .supWaitAckWake | .supWaitAckMain
  | .supWaitAckCrit | .supSend | .supWaitAckXfer | .emitRem => .exit

/-- Modes in which the process is locally ready to execute its single RMW step. -/
def PC.rmwReady : PC → Bool
  | .enter | .execWork | .execWaitStop | .execOwnFree | .asleep
  | .restore _ | .buf | .main | .recvState
  | .supCheck | .supDrain | .supWaitAckWake | .supWaitAckMain
  | .supWaitAckCrit | .supSend | .supWaitAckXfer => true
  | .rem | .emitCrit | .inCrit | .emitRem => false

/-- Modes specific to the executive sweep, sleep, and wake phases. -/
def PC.isExecutiveOnly : PC → Bool
  | .execWork | .execWaitStop | .execOwnFree | .asleep | .supWaitAckWake => true
  | _ => false

/-- Local state of an `ExecutiveME` process:
* `pc`, `buf`, `main`: core `BufferMainME` control mode and local buffer/main counts;
* `debt`: private unresolved buffer debt accumulated by an executive on wrap and sweep;
* `sleepers`: private count of committed/asleep processes to be woken with `wake` in exit;
* `held`: single private ordinary control tag frozen during an executive's `STOP` sweep. -/
structure ProcState where
  pc       : PC
  buf      : Nat
  main     : Nat
  debt     : Nat
  sleepers : Nat
  held     : Option Msg
  deriving DecidableEq

/-- Core `BufferMainME` projection of a process state. -/
def ProcState.coreFields (p : ProcState) : PC × Nat × Nat :=
  (p.pc, p.buf, p.main)

/-- Executive auxiliary fields projected for comparison with `BufferMainME`. -/
def ProcState.execFields (p : ProcState) : Nat × Nat × Option Msg :=
  (p.debt, p.sleepers, p.held)

/-- Initial local state of every process. -/
def initProc : ProcState := ⟨.rem, 0, 0, 0, 0, none⟩

/-- Single atomic shared cell variable. -/
inductive SharedVar where
  | cell
  deriving DecidableEq

/-- Single atomic RMW operation identifier. -/
inductive RMWOp where
  | step
  deriving DecidableEq

/-! ### Physical Counter Arithmetic and Atomic RMW Transition Function -/

/-- Zero count in `Fin (half n + 1)`. -/
def finZero (n : Nat) : Fin (half n + 1) := ⟨0, Nat.zero_lt_succ (half n)⟩

@[simp] theorem finZero_val (n : Nat) : (finZero n).val = 0 := rfl

/-- Physical saturating increment on `Fin (half n + 1)`. -/
def incSat {n : Nat} (c : Fin (half n + 1)) : Fin (half n + 1) :=
  if h : c.val + 1 < half n + 1 then ⟨c.val + 1, h⟩ else c

/-- Count `1` in `Fin (half n + 1)` (equals `1` for every `n ≥ 2`, `0` when `n ≤ 1`). -/
def finOneSat (n : Nat) : Fin (half n + 1) := incSat (finZero n)

theorem incSat_val {n : Nat} {c : Fin (half n + 1)} (h : c.val + 1 < half n + 1) :
    (incSat c).val = c.val + 1 := by
  simp [incSat, h]

theorem finOneSat_val {n : Nat} (hn : 2 ≤ n) : (finOneSat n).val = 1 := by
  have hhalf : 0 < half n := half_pos_of_two_le hn
  have h : 0 + 1 < half n + 1 := by omega
  simp [finOneSat, finZero, incSat, h]

/-- Complete atomic RMW transition table for `ExecutiveME`.
Unmatched `(pc, cell)` pairs perform a no-op spin `(st, cell)`.
All ordinary transitions preserve `st.sleepers` (and `st.debt`, `st.held`) via record
updates; unreachable second-wrap / non-ordinary branches are totalized as no-op spins
without assuming reachability invariants. -/
def rmwStep {n : Nat} (st : ProcState) (cell : CellVal n) : ProcState × CellVal n :=
  match st.pc, cell with
  | .enter, .idle =>
      ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
        .count (finZero n))
  | .enter, .count c =>
      if hlt : c.val + 1 < half n + 1 then
        ({ st with pc := .buf, buf := 0, main := 0, debt := 0, held := none },
          .count ⟨c.val + 1, hlt⟩)
      else if st.sleepers = 0 ∧ 0 < half n then
        ({ st with pc := .execWork, buf := 0, main := 0, debt := c.val, held := none },
          .count (finZero n))
      else
        (st, cell)
  | .enter, .msg m =>
      if m = .sleep then
        if st.sleepers = 0 then
          ({ st with pc := .asleep, buf := 0, main := 0, debt := 0, held := none },
            .count (finOneSat n))
        else
          (st, cell)
      else
        ({ st with pc := .restore m, buf := 0, main := 0, debt := 0, held := none },
          .count (finOneSat n))
  | .execWork, .idle =>
      match st.held with
      | none =>
          if st.debt > 0 then
            ({ st with pc := .execOwnFree, debt := st.debt - 1,
                       sleepers := st.sleepers + 1 },
              .msg .sleep)
          else
            ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
              .count (finZero n))
      | some _ => (st, cell)
  | .execWork, .count c =>
      if st.debt + c.val > 0 then
        ({ st with pc := .execWaitStop, debt := st.debt + c.val - 1,
                   sleepers := st.sleepers + 1 },
          .msg .sleep)
      else
        match st.held with
        | some m => ({ st with pc := .enter, debt := 0, held := none }, .msg m)
        | none => ({ st with pc := .enter, debt := 0, held := none }, .count (finZero n))
  | .execWork, .msg m =>
      if m = .sleep then
        (st, cell)
      else
        match st.held with
        | none =>
            if st.debt > 0 then
              ({ st with pc := .execWaitStop, debt := st.debt - 1,
                         sleepers := st.sleepers + 1, held := some m },
                .msg .sleep)
            else
              ({ st with pc := .enter, debt := 0, held := none }, .msg m)
        | some _ => (st, cell)
  | .execWaitStop, .idle =>
      match st.held with
      | none =>
          if st.debt > 0 then
            ({ st with pc := .execOwnFree, debt := st.debt - 1,
                       sleepers := st.sleepers + 1 },
              .msg .sleep)
          else
            ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
              .count (finZero n))
      | some _ => (st, cell)
  | .execWaitStop, .count c =>
      if st.debt + c.val > 0 then
        ({ st with pc := .execWaitStop, debt := st.debt + c.val - 1,
                   sleepers := st.sleepers + 1 },
          .msg .sleep)
      else
        match st.held with
        | some m => ({ st with pc := .enter, debt := 0, held := none }, .msg m)
        | none => ({ st with pc := .enter, debt := 0, held := none }, .count (finZero n))
  | .execWaitStop, .msg m =>
      if m = .sleep then
        (st, cell)
      else
        match st.held with
        | none =>
            if st.debt > 0 then
              ({ st with pc := .execWaitStop, debt := st.debt - 1,
                         sleepers := st.sleepers + 1, held := some m },
                .msg .sleep)
            else
              ({ st with pc := .enter, debt := 0, held := none }, .msg m)
        | some _ => (st, cell)
  | .execOwnFree, .idle => (st, cell)
  | .execOwnFree, .count c =>
      match st.held with
      | none =>
          if st.debt + c.val > 0 then
            ({ st with pc := .execOwnFree, debt := st.debt + c.val - 1,
                       sleepers := st.sleepers + 1 },
              .msg .sleep)
          else
            ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
              .count (finZero n))
      | some _ => (st, cell)
  | .execOwnFree, .msg _ => (st, cell)
  | .asleep, .msg .wake =>
      ({ st with pc := .main, buf := 0, main := 0 }, .msg .ackWake)
  | .restore m, .count c =>
      if c.val = 0 then ({ st with pc := .buf, buf := 0, main := 0 }, .msg m)
      else (st, cell)
  | .restore m, .msg .sleep =>
      if st.sleepers = 0 then
        ({ st with pc := .asleep, buf := 0, main := 0 }, .msg m)
      else
        (st, cell)
  | .buf, .msg .enterMain =>
      ({ st with pc := .main, buf := 0, main := 0 }, .msg .ackMain)
  | .buf, .msg .sleep =>
      if st.sleepers = 0 then
        ({ st with pc := .asleep, buf := 0, main := 0 }, .count (finZero n))
      else
        (st, cell)
  | .main, .msg .enterCrit =>
      ({ st with pc := .recvState, buf := 0, main := 0 }, .msg .ackCrit)
  | .recvState, .count c =>
      if c.val > 0 then ({ st with buf := st.buf + c.val }, .count (finZero n))
      else (st, cell)
  | .recvState, .msg .incMain =>
      ({ st with main := st.main + 1 }, .msg .ackXfer)
  | .recvState, .msg .incBuf =>
      ({ st with buf := st.buf + 1 }, .msg .ackXfer)
  | .recvState, .msg .handoffDone =>
      ({ st with pc := .emitCrit }, .count (finZero n))
  | .supCheck, .count c =>
      if c.val > 0 then
        ({ st with buf := st.buf + c.val }, .count (finZero n))
      else if st.sleepers > 0 then
        ({ st with pc := .supWaitAckWake, sleepers := st.sleepers - 1 }, .msg .wake)
      else if st.main > 0 then
        ({ st with pc := .supWaitAckCrit, main := st.main - 1 }, .msg .enterCrit)
      else if st.buf > 0 then
        ({ st with pc := .supWaitAckMain, buf := st.buf - 1 }, .msg .enterMain)
      else
        ({ st with pc := .emitRem, buf := 0, main := 0 }, .idle)
  | .supDrain, .count c =>
      if c.val > 0 then
        ({ st with buf := st.buf + c.val }, .count (finZero n))
      else if st.buf > 0 then
        ({ st with pc := .supWaitAckMain, buf := st.buf - 1 }, .msg .enterMain)
      else
        ({ st with pc := .supWaitAckCrit, buf := 0, main := st.main - 1 }, .msg .enterCrit)
  | .supWaitAckWake, .count c =>
      if c.val > 0 then ({ st with buf := st.buf + c.val }, .count (finZero n))
      else (st, cell)
  | .supWaitAckWake, .msg .ackWake =>
      ({ st with pc := .supCheck, main := st.main + 1 }, .count (finZero n))
  | .supWaitAckMain, .count c =>
      if c.val > 0 then ({ st with buf := st.buf + c.val }, .count (finZero n))
      else (st, cell)
  | .supWaitAckMain, .msg .ackMain =>
      ({ st with pc := .supDrain, main := st.main + 1 }, .count (finZero n))
  | .supWaitAckCrit, .count c =>
      if c.val > 0 then ({ st with buf := st.buf + c.val }, .count (finZero n))
      else (st, cell)
  | .supWaitAckCrit, .msg .ackCrit =>
      ({ st with pc := .supSend }, .count (finZero n))
  | .supSend, .count c =>
      if c.val > 0 then
        ({ st with buf := st.buf + c.val }, .count (finZero n))
      else if st.main > 0 then
        ({ st with pc := .supWaitAckXfer, main := st.main - 1 }, .msg .incMain)
      else if st.buf > 0 then
        ({ st with pc := .supWaitAckXfer, buf := st.buf - 1 }, .msg .incBuf)
      else
        ({ st with pc := .emitRem, buf := 0, main := 0 }, .msg .handoffDone)
  | .supWaitAckXfer, .count c =>
      if c.val > 0 then ({ st with buf := st.buf + c.val }, .count (finZero n))
      else (st, cell)
  | .supWaitAckXfer, .msg .ackXfer =>
      ({ st with pc := .supSend }, .count (finZero n))
  | _, _ => (st, cell)

/-! ### Chapter 9 Shared-Memory Signature and Machine -/

/-- Single-cell shared-memory signature for `ExecutiveME`. -/
def signature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := CellVal n
  Proc _ := ProcState
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions for `ExecutiveME` (unchanged Chapter 10 cyclic interface;
inputs are receptive everywhere, and `grant`/`release` preserve `sleepers`). -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) →
    ProcState → ProcState → Prop
  | .input, .tryEntry, p, q =>
      q = (if p.pc = .rem then ⟨.enter, 0, 0, 0, 0, none⟩ else p)
  | .input, .release, p, q =>
      q = (if p.pc = .inCrit then { p with pc := .supCheck } else p)
  | .output, .grant, p, q =>
      p.pc = .emitCrit ∧ q = { p with pc := .inCrit }
  | .output, .done, p, q =>
      p.pc = .emitRem ∧ q = ⟨.rem, 0, 0, 0, 0, none⟩

/-- RMW readiness depends only on the local program counter. -/
def accessReady (_ : RMWOp) (p : ProcState) : Prop :=
  p.pc.rmwReady = true

/-- RMW outcome relation directly given by `rmwStep`. -/
def accessOutcome {n : Nat} (_ : RMWOp) (p : ProcState) (old : CellVal n)
    (q : ProcState) (new : CellVal n) : Prop :=
  p.pc.rmwReady = true ∧ (q, new) = rmwStep p old

/-- The concrete distributed `ExecutiveME` mutual exclusion machine for `n` processes. -/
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
    | tryEntry => exact ⟨if p.pc = .rem then ⟨.enter, 0, 0, 0, 0, none⟩ else p, rfl⟩
    | release => exact ⟨if p.pc = .inCrit then { p with pc := .supCheck } else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

/-! ### State Projections -/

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

abbrev debtAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : Nat :=
  (procAt s i).debt

abbrev sleepersAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : Nat :=
  (procAt s i).sleepers

abbrev heldAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : Option Msg :=
  (procAt s i).held

end BasicLemmas

/-! ### Concrete Step Lemmas and `BufferMainME` Projection Compatibility -/

section StepLemmas

theorem rmwStep_enter_idle {n : Nat} {st : ProcState} (hpc : st.pc = .enter) :
    rmwStep st (.idle : CellVal n) =
      ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
        .count (finZero n)) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_enter_count_lt {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .enter) (hlt : c.val + 1 < half n + 1) :
    rmwStep st (.count c) =
      ({ st with pc := .buf, buf := 0, main := 0, debt := 0, held := none },
        .count ⟨c.val + 1, hlt⟩) := by
  cases st
  simp only at hpc
  subst hpc
  simp [rmwStep, hlt]

theorem rmwStep_enter_count_wrap {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .enter) (hc : c.val = half n)
    (hs : st.sleepers = 0) (hh : 0 < half n) :
    rmwStep st (.count c) =
      ({ st with pc := .execWork, buf := 0, main := 0, debt := half n, held := none },
        .count (finZero n)) := by
  cases st
  simp only at hpc hs
  subst hpc
  subst hs
  simp [rmwStep, hc, hh]

/-- For `n ≤ 1`, `half n = 0` and `enter` on `count c` never enters `execWork`. -/
theorem rmwStep_enter_no_wrap_le_one {n : Nat} (hn : n ≤ 1)
    (st : ProcState) (hpc : st.pc = .enter) (c : Fin (half n + 1)) :
    rmwStep st (.count c) = (st, .count c) := by
  have hh : half n = 0 := by unfold half; omega
  have hc : c.val = 0 := by have := c.isLt; omega
  have hnot : ¬ (c.val + 1 < half n + 1) := by omega
  have hnot0 : ¬ (0 < half n) := by omega
  cases st
  simp only at hpc
  subst hpc
  simp [rmwStep, hnot, hnot0]

theorem rmwStep_enter_sleep {n : Nat} {st : ProcState}
    (hpc : st.pc = .enter) (hs : st.sleepers = 0) :
    rmwStep st (.msg .sleep : CellVal n) =
      ({ st with pc := .asleep, buf := 0, main := 0, debt := 0, held := none },
        .count (finOneSat n)) := by
  cases st
  simp only at hpc hs
  subst hpc
  subst hs
  simp [rmwStep]

theorem rmwStep_enter_ordinary_msg {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .enter) (hm : m ≠ .sleep) :
    rmwStep st (.msg m : CellVal n) =
      ({ st with pc := .restore m, buf := 0, main := 0, debt := 0, held := none },
        .count (finOneSat n)) := by
  cases st
  simp only at hpc
  subst hpc
  simp [rmwStep, hm]

theorem rmwStep_execWork_idle {n : Nat} {st : ProcState}
    (hpc : st.pc = .execWork) (hheld : st.held = none) (hdebt : st.debt = 0) :
    rmwStep st (.idle : CellVal n) =
      ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
        .count (finZero n)) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  subst hdebt
  simp [rmwStep]

theorem rmwStep_execWork_idle_pos {n : Nat} {st : ProcState}
    (hpc : st.pc = .execWork) (hheld : st.held = none) (hpos : st.debt > 0) :
    rmwStep st (.idle : CellVal n) =
      ({ st with pc := .execOwnFree, debt := st.debt - 1,
                 sleepers := st.sleepers + 1 },
        .msg .sleep) := by
  cases st
  simp only at hpc hheld hpos
  subst hpc
  subst hheld
  simp [rmwStep, hpos]

theorem rmwStep_execWaitStop_idle {n : Nat} {st : ProcState}
    (hpc : st.pc = .execWaitStop) (hheld : st.held = none) (hdebt : st.debt = 0) :
    rmwStep st (.idle : CellVal n) =
      ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
        .count (finZero n)) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  subst hdebt
  simp [rmwStep]

theorem rmwStep_execWaitStop_idle_pos {n : Nat} {st : ProcState}
    (hpc : st.pc = .execWaitStop) (hheld : st.held = none) (hpos : st.debt > 0) :
    rmwStep st (.idle : CellVal n) =
      ({ st with pc := .execOwnFree, debt := st.debt - 1,
                 sleepers := st.sleepers + 1 },
        .msg .sleep) := by
  cases st
  simp only at hpc hheld hpos
  subst hpc
  subst hheld
  simp [rmwStep, hpos]

theorem rmwStep_execOwnFree_sleep {n : Nat} {st : ProcState}
    (hpc : st.pc = .execOwnFree) :
    rmwStep st (.msg .sleep : CellVal n) = (st, .msg .sleep) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_execOwnFree_msg {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .execOwnFree) :
    rmwStep st (.msg m : CellVal n) = (st, .msg m) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_execOwnFree_idle {n : Nat} {st : ProcState}
    (hpc : st.pc = .execOwnFree) :
    rmwStep st (.idle : CellVal n) = (st, .idle) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_execOwnFree_count_pos {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .execOwnFree) (hheld : st.held = none)
    (hpos : st.debt + c.val > 0) :
    rmwStep st (.count c) =
      ({ st with pc := .execOwnFree, debt := st.debt + c.val - 1,
                 sleepers := st.sleepers + 1 },
        .msg .sleep) := by
  cases st
  simp only at hpc hheld hpos
  subst hpc
  subst hheld
  simp [rmwStep, hpos]

theorem rmwStep_execOwnFree_count_zero {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .execOwnFree) (hheld : st.held = none)
    (hdebt : st.debt = 0) (hc : c.val = 0) :
    rmwStep st (.count c) =
      ({ st with pc := .emitCrit, buf := 0, main := 0, debt := 0, held := none },
        .count (finZero n)) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  subst hdebt
  simp [rmwStep, hc]

theorem rmwStep_execOwnFree_count_held {n : Nat} {st : ProcState} {c : Fin (half n + 1)} {m : Msg}
    (hpc : st.pc = .execOwnFree) (hheld : st.held = some m) :
    rmwStep st (.count c) = (st, .count c) := by
  cases st
  simp only at hpc hheld
  subst hpc
  subst hheld
  rfl

theorem rmwStep_execWork_count_pos {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .execWork) (hpos : st.debt + c.val > 0) :
    rmwStep st (.count c) =
      ({ st with pc := .execWaitStop, debt := st.debt + c.val - 1,
                 sleepers := st.sleepers + 1 },
        .msg .sleep) := by
  cases st
  simp only at hpc hpos
  subst hpc
  simp [rmwStep, hpos]

theorem rmwStep_execWork_ordinary_msg_pos {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .execWork) (hm : m ≠ .sleep)
    (hheld : st.held = none) (hdebt : st.debt > 0) :
    rmwStep st (.msg m : CellVal n) =
      ({ st with pc := .execWaitStop, debt := st.debt - 1,
                 sleepers := st.sleepers + 1, held := some m },
        .msg .sleep) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  simp [rmwStep, hm, hdebt]

theorem rmwStep_execWaitStop_sleep {n : Nat} {st : ProcState}
    (hpc : st.pc = .execWaitStop) :
    rmwStep st (.msg .sleep : CellVal n) = (st, .msg .sleep) := by
  cases st
  simp only at hpc
  subst hpc
  simp [rmwStep]

theorem rmwStep_execWaitStop_count_pos {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .execWaitStop) (hpos : st.debt + c.val > 0) :
    rmwStep st (.count c) =
      ({ st with pc := .execWaitStop, debt := st.debt + c.val - 1,
                 sleepers := st.sleepers + 1 },
        .msg .sleep) := by
  cases st
  simp only at hpc hpos
  subst hpc
  simp [rmwStep, hpos]

theorem rmwStep_execWaitStop_count_zero_held {n : Nat} {st : ProcState}
    {c : Fin (half n + 1)} {m : Msg}
    (hpc : st.pc = .execWaitStop) (hdebt : st.debt = 0) (hc : c.val = 0)
    (hheld : st.held = some m) :
    rmwStep st (.count c) =
      ({ st with pc := .enter, debt := 0, held := none }, .msg m) := by
  cases st
  simp only at hpc hdebt hheld
  subst hpc
  subst hdebt
  subst hheld
  have hz : c = finZero n := Fin.ext hc
  subst c
  simp [rmwStep]

theorem rmwStep_execWaitStop_count_zero_none {n : Nat} {st : ProcState}
    {c : Fin (half n + 1)}
    (hpc : st.pc = .execWaitStop) (hdebt : st.debt = 0) (hc : c.val = 0)
    (hheld : st.held = none) :
    rmwStep st (.count c) =
      ({ st with pc := .enter, debt := 0, held := none }, .count (finZero n)) := by
  cases st
  simp only at hpc hdebt hheld
  subst hpc
  subst hdebt
  subst hheld
  have hz : c = finZero n := Fin.ext hc
  subst c
  simp [rmwStep]

theorem rmwStep_execWaitStop_ordinary_msg_pos {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .execWaitStop) (hm : m ≠ .sleep)
    (hheld : st.held = none) (hdebt : st.debt > 0) :
    rmwStep st (.msg m : CellVal n) =
      ({ st with pc := .execWaitStop, debt := st.debt - 1,
                 sleepers := st.sleepers + 1, held := some m },
        .msg .sleep) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  simp [rmwStep, hm, hdebt]

theorem rmwStep_execWaitStop_ordinary_msg_zero {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .execWaitStop) (hm : m ≠ .sleep)
    (hheld : st.held = none) (hdebt : st.debt = 0) :
    rmwStep st (.msg m : CellVal n) =
      ({ st with pc := .enter, debt := 0, held := none }, .msg m) := by
  cases st
  simp only at hpc hheld hdebt
  subst hpc
  subst hheld
  subst hdebt
  simp [rmwStep, hm]

theorem rmwStep_buf_sleep {n : Nat} {st : ProcState}
    (hpc : st.pc = .buf) (hs : st.sleepers = 0) :
    rmwStep st (.msg .sleep : CellVal n) =
      ({ st with pc := .asleep, buf := 0, main := 0 }, .count (finZero n)) := by
  cases st
  simp only at hpc hs
  subst hpc
  subst hs
  simp [rmwStep]

theorem rmwStep_restore_sleep {n : Nat} {st : ProcState} {m : Msg}
    (hpc : st.pc = .restore m) (hs : st.sleepers = 0) :
    rmwStep st (.msg .sleep : CellVal n) =
      ({ st with pc := .asleep, buf := 0, main := 0 }, .msg m) := by
  cases st
  simp only at hpc hs
  subst hpc
  subst hs
  simp [rmwStep]

/-- Processes in `main` are protected from `STOP`. -/
theorem rmwStep_main_sleep {n : Nat} {st : ProcState} (hpc : st.pc = .main) :
    rmwStep st (.msg .sleep : CellVal n) = (st, .msg .sleep) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_supCheck_wake {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .supCheck) (hc : c.val = 0) (hs : st.sleepers > 0) :
    rmwStep st (.count c) =
      ({ st with pc := .supWaitAckWake, sleepers := st.sleepers - 1 }, .msg .wake) := by
  cases st
  simp only at hpc hs
  subst hpc
  have hnot : ¬ (c.val > 0) := by omega
  simp [rmwStep, hnot, hs]

theorem rmwStep_asleep_wake {n : Nat} {st : ProcState} (hpc : st.pc = .asleep) :
    rmwStep st (.msg .wake : CellVal n) =
      ({ st with pc := .main, buf := 0, main := 0 }, .msg .ackWake) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

theorem rmwStep_supWaitAckWake_count_pos {n : Nat} {st : ProcState} {c : Fin (half n + 1)}
    (hpc : st.pc = .supWaitAckWake) (hc : c.val > 0) :
    rmwStep st (.count c) =
      ({ st with buf := st.buf + c.val }, .count (finZero n)) := by
  cases st
  simp only at hpc
  subst hpc
  simp [rmwStep, hc]

theorem rmwStep_supWaitAckWake_ackWake {n : Nat} {st : ProcState}
    (hpc : st.pc = .supWaitAckWake) :
    rmwStep st (.msg .ackWake : CellVal n) =
      ({ st with pc := .supCheck, main := st.main + 1 }, .count (finZero n)) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

/-- Distinct waiting/acknowledgement separation: `supWaitAckWake` ignores `ackMain`. -/
theorem rmwStep_supWaitAckWake_ackMain {n : Nat} {st : ProcState}
    (hpc : st.pc = .supWaitAckWake) :
    rmwStep st (.msg .ackMain : CellVal n) = (st, .msg .ackMain) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

/-- Distinct waiting/acknowledgement separation: `supWaitAckMain` ignores `ackWake`. -/
theorem rmwStep_supWaitAckMain_ackWake {n : Nat} {st : ProcState}
    (hpc : st.pc = .supWaitAckMain) :
    rmwStep st (.msg .ackWake : CellVal n) = (st, .msg .ackWake) := by
  cases st
  simp only at hpc
  subst hpc
  rfl

/-- Ordinary `BufferMainME` modes (and `supCheck` with `sleepers = 0`) preserve the
executive auxiliary fields `(debt, sleepers, held)` on all non-`sleep` cell values. -/
theorem rmwStep_ordinary_preserves_execFields {n : Nat}
    (st : ProcState) (cell : CellVal n)
    (hmode : st.pc = .buf ∨ st.pc = .main ∨ st.pc = .recvState ∨
      (∃ m, st.pc = .restore m) ∨
      (st.pc = .supCheck ∧ st.sleepers = 0) ∨
      st.pc = .supDrain ∨ st.pc = .supWaitAckMain ∨
      st.pc = .supWaitAckCrit ∨ st.pc = .supSend ∨ st.pc = .supWaitAckXfer)
    (hns : cell ≠ .msg .sleep) :
    (rmwStep st cell).1.execFields = st.execFields := by
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  rcases hmode with
    rfl | rfl | rfl | ⟨m, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
    cases cell with
    | idle => rfl
    | count c =>
        dsimp only [rmwStep, ProcState.execFields]
        repeat (first | rfl | split)
    | msg mg =>
        cases mg
        all_goals first | exact absurd rfl hns | rfl

end StepLemmas

/-! ### Initialized Schedule Witness (`n = 3`: wrap → sleep → re-register → wake into main) -/

section Witnesses

/-- Pointwise update of a process-state array for concrete local schedule witnesses. -/
def updateProc {n : Nat} (f : Fin n → ProcState) (i : Fin n) (q : ProcState) :
    Fin n → ProcState :=
  fun j => if j = i then q else f j

/-- Minimal global snapshot `(proc, cell)` for local transition witnesses. -/
structure LocalConfig (n : Nat) where
  proc : Fin n → ProcState
  cell : CellVal n

/-- Initial snapshot matching `machine n`'s `procStart` and `varStart`. -/
def initLocalConfig (n : Nat) : LocalConfig n :=
  ⟨fun _ => initProc, .idle⟩

/-- Single atomic step of process `i` via `portStep` or `accessOutcome`. -/
inductive LocalStep {n : Nat} : LocalConfig n → LocalConfig n → Prop where
  | port (i : Fin n) (d : Direction)
      (a : match d with | .input => Request | .output => Reply)
      (s : LocalConfig n) (q : ProcState)
      (h : portStep (d := d) a (s.proc i) q) :
      LocalStep s ⟨updateProc s.proc i q, s.cell⟩
  | rmw (i : Fin n) (s : LocalConfig n) (q : ProcState) (v : CellVal n)
      (h : accessOutcome .step (s.proc i) s.cell q v) :
      LocalStep s ⟨updateProc s.proc i q, v⟩

/-- Finite execution witness built from `LocalStep`. -/
inductive LocalSteps {n : Nat} : LocalConfig n → LocalConfig n → Prop where
  | refl (s : LocalConfig n) : LocalSteps s s
  | tail {s t u : LocalConfig n} : LocalSteps s t → LocalStep t u → LocalSteps s u

/-- Concrete 27-step initialized witness for `n = 3` (`half 3 = 1`, alphabet size 14):
`p0` claims `idle` and enters critical; `p1` registers on `count 0` writing `count 1`;
`p2` wraps on `count 1` into `execWork` (`debt = 1`), posts `sleep`, puts `p1` to
`asleep`, completes sweep and re-registers into `buf` carrying `sleepers = 1`; `p0`
hands off critical ownership to `p2` while preserving `p2.sleepers = 1`; upon release,
`p2` sends `wake`, `p1` wakes directly into `main` replying `ackWake`, and `p2`
acknowledges `ackWake` into `supCheck` with `main = 1, sleepers = 0`. -/
theorem schedule_n3_wrap_sleep_rereg_wake :
    ∃ s : LocalConfig 3,
      LocalSteps (initLocalConfig 3) s ∧
      s.proc ⟨0, by decide⟩ = ⟨.rem, 0, 0, 0, 0, none⟩ ∧
      s.proc ⟨1, by decide⟩ = ⟨.main, 0, 0, 0, 0, none⟩ ∧
      s.proc ⟨2, by decide⟩ = ⟨.supCheck, 0, 1, 0, 0, none⟩ ∧
      s.cell = .count (finZero 3) := by
  let p0 : Fin 3 := ⟨0, by decide⟩
  let p1 : Fin 3 := ⟨1, by decide⟩
  let p2 : Fin 3 := ⟨2, by decide⟩
  let c0 : CellVal 3 := .count (finZero 3)
  let c1 : CellVal 3 := .count ⟨1, by decide⟩
  let s0 : LocalConfig 3 := initLocalConfig 3
  -- 1. p0 tryEntry
  let q1 : ProcState := ⟨.enter, 0, 0, 0, 0, none⟩
  let s1 : LocalConfig 3 := ⟨updateProc s0.proc p0 q1, s0.cell⟩
  have h1 : LocalSteps s0 s1 :=
    .tail (.refl s0) (.port p0 .input .tryEntry s0 q1 rfl)
  -- 2. p0 rmw on idle -> emitCrit, count 0
  let q2 : ProcState := ⟨.emitCrit, 0, 0, 0, 0, none⟩
  let s2 : LocalConfig 3 := ⟨updateProc s1.proc p0 q2, c0⟩
  have h2 : LocalSteps s0 s2 :=
    .tail h1 (.rmw p0 s1 q2 c0 ⟨rfl, rfl⟩)
  -- 3. p0 grant -> inCrit
  let q3 : ProcState := ⟨.inCrit, 0, 0, 0, 0, none⟩
  let s3 : LocalConfig 3 := ⟨updateProc s2.proc p0 q3, s2.cell⟩
  have h3 : LocalSteps s0 s3 :=
    .tail h2 (.port p0 .output .grant s2 q3 ⟨rfl, rfl⟩)
  -- 4. p1 tryEntry
  let q4 : ProcState := ⟨.enter, 0, 0, 0, 0, none⟩
  let s4 : LocalConfig 3 := ⟨updateProc s3.proc p1 q4, s3.cell⟩
  have h4 : LocalSteps s0 s4 :=
    .tail h3 (.port p1 .input .tryEntry s3 q4 rfl)
  -- 5. p1 rmw on count 0 -> buf, count 1 (= half 3)
  let q5 : ProcState := ⟨.buf, 0, 0, 0, 0, none⟩
  let s5 : LocalConfig 3 := ⟨updateProc s4.proc p1 q5, c1⟩
  have h5 : LocalSteps s0 s5 :=
    .tail h4 (.rmw p1 s4 q5 c1 ⟨rfl, rfl⟩)
  -- 6. p2 tryEntry
  let q6 : ProcState := ⟨.enter, 0, 0, 0, 0, none⟩
  let s6 : LocalConfig 3 := ⟨updateProc s5.proc p2 q6, s5.cell⟩
  have h6 : LocalSteps s0 s6 :=
    .tail h5 (.port p2 .input .tryEntry s5 q6 rfl)
  -- 7. p2 rmw on count 1 -> wrap to execWork (debt = 1), count 0
  let q7 : ProcState := ⟨.execWork, 0, 0, 1, 0, none⟩
  let s7 : LocalConfig 3 := ⟨updateProc s6.proc p2 q7, c0⟩
  have h7 : LocalSteps s0 s7 :=
    .tail h6 (.rmw p2 s6 q7 c0 ⟨rfl, rfl⟩)
  -- 8. p2 rmw on count 0 -> execWaitStop (debt = 0, sleepers = 1), msg sleep
  let q8 : ProcState := ⟨.execWaitStop, 0, 0, 0, 1, none⟩
  let s8 : LocalConfig 3 := ⟨updateProc s7.proc p2 q8, .msg .sleep⟩
  have h8 : LocalSteps s0 s8 :=
    .tail h7 (.rmw p2 s7 q8 (.msg .sleep) ⟨rfl, rfl⟩)
  -- 9. p1 rmw on msg sleep -> asleep, count 0
  let q9 : ProcState := ⟨.asleep, 0, 0, 0, 0, none⟩
  let s9 : LocalConfig 3 := ⟨updateProc s8.proc p1 q9, c0⟩
  have h9 : LocalSteps s0 s9 :=
    .tail h8 (.rmw p1 s8 q9 c0 ⟨rfl, rfl⟩)
  -- 10. p2 rmw on count 0 (debt = 0, held = none) -> enter (sleepers = 1), count 0
  let q10 : ProcState := ⟨.enter, 0, 0, 0, 1, none⟩
  let s10 : LocalConfig 3 := ⟨updateProc s9.proc p2 q10, c0⟩
  have h10 : LocalSteps s0 s10 :=
    .tail h9 (.rmw p2 s9 q10 c0 ⟨rfl, rfl⟩)
  -- 11. p2 rmw on count 0 -> re-register into buf (sleepers = 1), count 1
  let q11 : ProcState := ⟨.buf, 0, 0, 0, 1, none⟩
  let s11 : LocalConfig 3 := ⟨updateProc s10.proc p2 q11, c1⟩
  have h11 : LocalSteps s0 s11 :=
    .tail h10 (.rmw p2 s10 q11 c1 ⟨rfl, rfl⟩)
  -- 12. p0 release -> supCheck
  let q12 : ProcState := ⟨.supCheck, 0, 0, 0, 0, none⟩
  let s12 : LocalConfig 3 := ⟨updateProc s11.proc p0 q12, s11.cell⟩
  have h12 : LocalSteps s0 s12 :=
    .tail h11 (.port p0 .input .release s11 q12 rfl)
  -- 13. p0 rmw on count 1 -> supCheck (buf = 1), count 0
  let q13 : ProcState := ⟨.supCheck, 1, 0, 0, 0, none⟩
  let s13 : LocalConfig 3 := ⟨updateProc s12.proc p0 q13, c0⟩
  have h13 : LocalSteps s0 s13 :=
    .tail h12 (.rmw p0 s12 q13 c0 ⟨rfl, rfl⟩)
  -- 14. p0 rmw on count 0 -> supWaitAckMain, msg enterMain
  let q14 : ProcState := ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩
  let s14 : LocalConfig 3 := ⟨updateProc s13.proc p0 q14, .msg .enterMain⟩
  have h14 : LocalSteps s0 s14 :=
    .tail h13 (.rmw p0 s13 q14 (.msg .enterMain) ⟨rfl, rfl⟩)
  -- 15. p2 rmw on msg enterMain -> main (sleepers = 1), msg ackMain
  let q15 : ProcState := ⟨.main, 0, 0, 0, 1, none⟩
  let s15 : LocalConfig 3 := ⟨updateProc s14.proc p2 q15, .msg .ackMain⟩
  have h15 : LocalSteps s0 s15 :=
    .tail h14 (.rmw p2 s14 q15 (.msg .ackMain) ⟨rfl, rfl⟩)
  -- 16. p0 rmw on msg ackMain -> supDrain (main = 1), count 0
  let q16 : ProcState := ⟨.supDrain, 0, 1, 0, 0, none⟩
  let s16 : LocalConfig 3 := ⟨updateProc s15.proc p0 q16, c0⟩
  have h16 : LocalSteps s0 s16 :=
    .tail h15 (.rmw p0 s15 q16 c0 ⟨rfl, rfl⟩)
  -- 17. p0 rmw on count 0 -> supWaitAckCrit, msg enterCrit
  let q17 : ProcState := ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩
  let s17 : LocalConfig 3 := ⟨updateProc s16.proc p0 q17, .msg .enterCrit⟩
  have h17 : LocalSteps s0 s17 :=
    .tail h16 (.rmw p0 s16 q17 (.msg .enterCrit) ⟨rfl, rfl⟩)
  -- 18. p2 rmw on msg enterCrit -> recvState (sleepers = 1), msg ackCrit
  let q18 : ProcState := ⟨.recvState, 0, 0, 0, 1, none⟩
  let s18 : LocalConfig 3 := ⟨updateProc s17.proc p2 q18, .msg .ackCrit⟩
  have h18 : LocalSteps s0 s18 :=
    .tail h17 (.rmw p2 s17 q18 (.msg .ackCrit) ⟨rfl, rfl⟩)
  -- 19. p0 rmw on msg ackCrit -> supSend, count 0
  let q19 : ProcState := ⟨.supSend, 0, 0, 0, 0, none⟩
  let s19 : LocalConfig 3 := ⟨updateProc s18.proc p0 q19, c0⟩
  have h19 : LocalSteps s0 s19 :=
    .tail h18 (.rmw p0 s18 q19 c0 ⟨rfl, rfl⟩)
  -- 20. p0 rmw on count 0 -> emitRem, msg handoffDone
  let q20 : ProcState := ⟨.emitRem, 0, 0, 0, 0, none⟩
  let s20 : LocalConfig 3 := ⟨updateProc s19.proc p0 q20, .msg .handoffDone⟩
  have h20 : LocalSteps s0 s20 :=
    .tail h19 (.rmw p0 s19 q20 (.msg .handoffDone) ⟨rfl, rfl⟩)
  -- 21. p2 rmw on msg handoffDone -> emitCrit (sleepers = 1), count 0
  let q21 : ProcState := ⟨.emitCrit, 0, 0, 0, 1, none⟩
  let s21 : LocalConfig 3 := ⟨updateProc s20.proc p2 q21, c0⟩
  have h21 : LocalSteps s0 s21 :=
    .tail h20 (.rmw p2 s20 q21 c0 ⟨rfl, rfl⟩)
  -- 22. p0 done -> rem
  let q22 : ProcState := ⟨.rem, 0, 0, 0, 0, none⟩
  let s22 : LocalConfig 3 := ⟨updateProc s21.proc p0 q22, s21.cell⟩
  have h22 : LocalSteps s0 s22 :=
    .tail h21 (.port p0 .output .done s21 q22 ⟨rfl, rfl⟩)
  -- 23. p2 grant -> inCrit (sleepers = 1)
  let q23 : ProcState := ⟨.inCrit, 0, 0, 0, 1, none⟩
  let s23 : LocalConfig 3 := ⟨updateProc s22.proc p2 q23, s22.cell⟩
  have h23 : LocalSteps s0 s23 :=
    .tail h22 (.port p2 .output .grant s22 q23 ⟨rfl, rfl⟩)
  -- 24. p2 release -> supCheck (sleepers = 1)
  let q24 : ProcState := ⟨.supCheck, 0, 0, 0, 1, none⟩
  let s24 : LocalConfig 3 := ⟨updateProc s23.proc p2 q24, s23.cell⟩
  have h24 : LocalSteps s0 s24 :=
    .tail h23 (.port p2 .input .release s23 q24 rfl)
  -- 25. p2 rmw on count 0 -> supWaitAckWake (sleepers = 0), msg wake
  let q25 : ProcState := ⟨.supWaitAckWake, 0, 0, 0, 0, none⟩
  let s25 : LocalConfig 3 := ⟨updateProc s24.proc p2 q25, .msg .wake⟩
  have h25 : LocalSteps s0 s25 :=
    .tail h24 (.rmw p2 s24 q25 (.msg .wake) ⟨rfl, rfl⟩)
  -- 26. p1 rmw on msg wake -> main (protected from STOP), msg ackWake
  let q26 : ProcState := ⟨.main, 0, 0, 0, 0, none⟩
  let s26 : LocalConfig 3 := ⟨updateProc s25.proc p1 q26, .msg .ackWake⟩
  have h26 : LocalSteps s0 s26 :=
    .tail h25 (.rmw p1 s25 q26 (.msg .ackWake) ⟨rfl, rfl⟩)
  -- 27. p2 rmw on msg ackWake -> supCheck (main = 1, sleepers = 0), count 0
  let q27 : ProcState := ⟨.supCheck, 0, 1, 0, 0, none⟩
  let s27 : LocalConfig 3 := ⟨updateProc s26.proc p2 q27, c0⟩
  have h27 : LocalSteps s0 s27 :=
    .tail h26 (.rmw p2 s26 q27 c0 ⟨rfl, rfl⟩)
  exact ⟨s27, h27, rfl, rfl, rfl, rfl⟩

/-- `n = 0` well-typedness and exact alphabet size witness. -/
theorem machine_zero_wellTyped :
    Fintype.card (CellVal 0) = 13 ∧ (machine 0).varStart .cell .idle :=
  ⟨cellVal_card 0, rfl⟩

end Witnesses

end DistributedAlgorithms.MutualExclusion.ExecutiveME
