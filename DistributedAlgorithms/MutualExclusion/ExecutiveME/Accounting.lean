import DistributedAlgorithms.MutualExclusion.ExecutiveME.Machine

/-!
# Accounting Conservation for `ExecutiveME` (Lynch Theorem 10.43)

Exact one-step conservation of the three coupled signed balances — buffer (`buf`),
main queue (`main`), and sleepers (`sleep`) — directly from the atomic transition
table `rmwStep` and cyclic port relation `portStep` in
`DistributedAlgorithms.MutualExclusion.ExecutiveME.Machine`.

## Main Results

* `ProcShape`: purely local per-process shape predicate (no global or cell assumptions),
  inductively preserved by `portStep`, `rmwStep`, `accessOutcome`, and `LocalStep`.
* `procBal` / `cellBal`: signed 3-vector (`Balance`) contributions for one process state
  and for the shared cell, using additive message-credit indicators across `p.held`,
  `p.pc.restoredMsg`, and `cell`.
* `portStep_balance`, `rmwStep_balance`, `accessOutcome_balance`: exact scalar
  actor-plus-cell conservation (for `2 ≤ n`, where `(finOneSat n).val = 1`).
* `globalBal_eq_of_single_actor`, `globalBal_updateProc`: generic single-actor Finset
  update lift reusable for both `LocalConfig` and closed `Config U` runs.
* `globalShape_localSteps`, `globalBal_localSteps`: reachable preservation for
  `LocalSteps` from `initLocalConfig n`.
* `buf_card_eq_of_globalBal_zero`, `main_card_eq_of_globalBal_zero`,
  `asleep_card_eq_of_globalBal_zero` and existential witness corollaries projecting
  zero balance to natural-number process counts.
-/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

/-! ### Signed Balance Vector -/

/-- Combined signed `(buf, main, sleep)` accounting balance vector. -/
@[ext]
structure Balance where
  buf   : Int
  main  : Int
  sleep : Int
  deriving DecidableEq, Repr

instance : Zero Balance where
  zero := ⟨0, 0, 0⟩

instance : Add Balance where
  add x y := ⟨x.buf + y.buf, x.main + y.main, x.sleep + y.sleep⟩

@[simp] theorem Balance.zero_buf : (0 : Balance).buf = 0 := rfl
@[simp] theorem Balance.zero_main : (0 : Balance).main = 0 := rfl
@[simp] theorem Balance.zero_sleep : (0 : Balance).sleep = 0 := rfl

@[simp] theorem Balance.add_buf (x y : Balance) : (x + y).buf = x.buf + y.buf := rfl
@[simp] theorem Balance.add_main (x y : Balance) : (x + y).main = x.main + y.main := rfl
@[simp] theorem Balance.add_sleep (x y : Balance) : (x + y).sleep = x.sleep + y.sleep := rfl

/-! ### Message, Mode, Process, and Cell Accounting Indicators -/

/-- Ordinary buffer-message credit carried by a message tag (`enterMain`, `incBuf`). -/
def msgBufCredit : Msg → Nat
  | .enterMain => 1
  | .incBuf => 1
  | _ => 0

/-- Ordinary main-queue credit carried by a message tag
(`ackMain`, `ackWake`, `enterCrit`, `incMain`). -/
def msgMainCredit : Msg → Nat
  | .ackMain => 1
  | .ackWake => 1
  | .enterCrit => 1
  | .incMain => 1
  | _ => 0

/-- Ordinary wake-message credit carried by a message tag (`wake`). -/
def msgWakeCredit : Msg → Nat
  | .wake => 1
  | _ => 0

/-- Buffer-message credit carried by an optional stored ordinary tag. -/
def optBufCredit : Option Msg → Nat
  | some m => msgBufCredit m
  | none => 0

/-- Main-message credit carried by an optional stored ordinary tag. -/
def optMainCredit : Option Msg → Nat
  | some m => msgMainCredit m
  | none => 0

/-- Wake-message credit carried by an optional stored ordinary tag. -/
def optWakeCredit : Option Msg → Nat
  | some m => msgWakeCredit m
  | none => 0

/-- Whether a control mode counts as an actual buffer occupant (`.buf` or `.restore _`). -/
def PC.inBuffer : PC → Bool
  | .buf => true
  | .restore _ => true
  | _ => false

/-- Whether a control mode counts as an actual main-queue occupant (`.main`). -/
def PC.inMain : PC → Bool
  | .main => true
  | _ => false

/-- Whether a control mode counts as an actual sleeper occupant (`.asleep`). -/
def PC.inAsleep : PC → Bool
  | .asleep => true
  | _ => false

/-- Ordinary message tag temporarily carried by a `.restore m` process. -/
def PC.restoredMsg : PC → Option Msg
  | .restore m => some m
  | _ => none

theorem PC.inBuffer_eq_true_iff (pc : PC) :
    pc.inBuffer = true ↔ pc = .buf ∨ ∃ m, pc = .restore m := by
  cases pc <;> simp [PC.inBuffer]

theorem PC.inMain_eq_true_iff (pc : PC) :
    pc.inMain = true ↔ pc = .main := by
  cases pc <;> simp [PC.inMain]

theorem PC.inAsleep_eq_true_iff (pc : PC) :
    pc.inAsleep = true ↔ pc = .asleep := by
  cases pc <;> simp [PC.inAsleep]

/-- Additive buffer-message credit carried privately by `p` (in `p.held` or `.restore _`). -/
def procBufMsgCredit (p : ProcState) : Nat :=
  optBufCredit p.held + optBufCredit p.pc.restoredMsg

/-- Additive main-message credit carried privately by `p` (in `p.held` or `.restore _`). -/
def procMainMsgCredit (p : ProcState) : Nat :=
  optMainCredit p.held + optMainCredit p.pc.restoredMsg

/-- Additive wake-message credit carried privately by `p` (in `p.held` or `.restore _`). -/
def procWakeMsgCredit (p : ProcState) : Nat :=
  optWakeCredit p.held + optWakeCredit p.pc.restoredMsg

/-- Buffer credit stored in the shared cell: arrival counter, in-flight `STOP`,
or buffer-credit ordinary tag (`enterMain`, `incBuf`). -/
def cellBufCredit {n : Nat} : CellVal n → Nat
  | .idle => 0
  | .count c => c.val
  | .msg .sleep => 1
  | .msg m => msgBufCredit m

/-- Main-queue credit stored in the shared cell
(`ackMain`, `ackWake`, `enterCrit`, `incMain`). -/
def cellMainCredit {n : Nat} : CellVal n → Nat
  | .idle => 0
  | .count _ => 0
  | .msg m => msgMainCredit m

/-- Indicator for an in-flight `STOP` (`.msg .sleep`) in the shared cell. -/
def cellStopCredit {n : Nat} : CellVal n → Nat
  | .msg .sleep => 1
  | _ => 0

/-- Wake credit stored in the shared cell (`.msg .wake`). -/
def cellWakeCredit {n : Nat} : CellVal n → Nat
  | .msg m => msgWakeCredit m
  | _ => 0

theorem cellBufCredit_msg_ne_sleep {n : Nat} {m : Msg} (hm : m ≠ .sleep) :
    cellBufCredit (n := n) (.msg m) = msgBufCredit m := by
  cases m <;> simp_all [cellBufCredit, msgBufCredit]

theorem cellStopCredit_msg_ne_sleep {n : Nat} {m : Msg} (hm : m ≠ .sleep) :
    cellStopCredit (n := n) (.msg m) = 0 := by
  cases m <;> simp_all [cellStopCredit]

theorem cellStopCredit_eq_zero_of_ne_sleep {n : Nat} {cell : CellVal n}
    (h : cell ≠ .msg .sleep) : cellStopCredit cell = 0 := by
  cases cell with
  | idle => rfl
  | count _ => rfl
  | msg m =>
      have hm : m ≠ .sleep := fun hm => h (by rw [hm])
      exact cellStopCredit_msg_ne_sleep hm

/-- Signed `(buf, main, sleep)` balance vector contributed by one private `ProcState`. -/
def procBal (p : ProcState) : Balance :=
  ⟨((if p.pc.inBuffer = true then 1 else 0 : Nat) : Int)
      - (p.buf : Int) - (p.debt : Int) - (procBufMsgCredit p : Int),
   ((if p.pc.inMain = true then 1 else 0 : Nat) : Int)
      - (p.main : Int) - (procMainMsgCredit p : Int),
   ((if p.pc.inAsleep = true then 1 else 0 : Nat) : Int)
      - (p.sleepers : Int) - (procWakeMsgCredit p : Int)⟩

/-- Signed `(buf, main, sleep)` balance vector contributed by the shared cell. -/
def cellBal {n : Nat} (cell : CellVal n) : Balance :=
  ⟨-(cellBufCredit cell : Int),
   -(cellMainCredit cell : Int),
   (cellStopCredit cell : Int) - (cellWakeCredit cell : Int)⟩

@[simp] theorem procBal_buf (p : ProcState) :
    (procBal p).buf =
      ((if p.pc.inBuffer = true then 1 else 0 : Nat) : Int)
        - (p.buf : Int) - (p.debt : Int) - (procBufMsgCredit p : Int) := rfl

@[simp] theorem procBal_main (p : ProcState) :
    (procBal p).main =
      ((if p.pc.inMain = true then 1 else 0 : Nat) : Int)
        - (p.main : Int) - (procMainMsgCredit p : Int) := rfl

@[simp] theorem procBal_sleep (p : ProcState) :
    (procBal p).sleep =
      ((if p.pc.inAsleep = true then 1 else 0 : Nat) : Int)
        - (p.sleepers : Int) - (procWakeMsgCredit p : Int) := rfl

@[simp] theorem cellBal_buf {n : Nat} (cell : CellVal n) :
    (cellBal cell).buf = -(cellBufCredit cell : Int) := rfl

@[simp] theorem cellBal_main {n : Nat} (cell : CellVal n) :
    (cellBal cell).main = -(cellMainCredit cell : Int) := rfl

@[simp] theorem cellBal_sleep {n : Nat} (cell : CellVal n) :
    (cellBal cell).sleep = (cellStopCredit cell : Int) - (cellWakeCredit cell : Int) := rfl

@[simp] theorem procBal_initProc : procBal initProc = 0 := by
  ext <;> simp [initProc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
    optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
    PC.restoredMsg]

@[simp] theorem cellBal_idle {n : Nat} : cellBal (n := n) .idle = 0 := by
  ext <;> simp [cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit]

/-! ### Per-Process Shape Predicate -/

/-- Purely local per-process structural shape invariant for `ExecutiveME`.
Constrains each private field to the control modes that legitimately own it:
* `buf` and `main` are zero outside ownership/handoff modes (`recvState` through
  `supWaitAckXfer`);
* `debt` is zero outside the executive sweep modes (`execWork`, `execWaitStop`);
* `held` is `none` outside `execWaitStop` and never stores `.sleep` (`STOP`);
* `restore m` never stores `.sleep` (`STOP`);
* `sleepers` is zero in `rem`, `execWork`, `asleep`, and the post-wake supervisor
  modes (`supDrain`, `supWaitAckMain`, `supWaitAckCrit`, `supSend`, `supWaitAckXfer`,
  `emitRem`);
* `supDrain` always carries `0 < main` so its zero-buffer exit decrements cleanly. -/
def ProcShape (p : ProcState) : Prop :=
  match p.pc with
  | .rem =>
      p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.sleepers = 0 ∧ p.held = none
  | .enter =>
      p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.held = none
  | .execWork =>
      p.buf = 0 ∧ p.main = 0 ∧ p.sleepers = 0 ∧ p.held = none
  | .execWaitStop =>
      p.buf = 0 ∧ p.main = 0 ∧ p.held ≠ some .sleep
  | .execOwnFree =>
      p.buf = 0 ∧ p.main = 0 ∧ p.held = none
  | .asleep =>
      p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.sleepers = 0 ∧ p.held = none
  | .restore m =>
      m ≠ .sleep ∧ p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.held = none
  | .buf | .main =>
      p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.held = none
  | .recvState | .emitCrit | .inCrit | .supCheck | .supWaitAckWake =>
      p.debt = 0 ∧ p.held = none
  | .supDrain =>
      0 < p.main ∧ p.debt = 0 ∧ p.sleepers = 0 ∧ p.held = none
  | .supWaitAckMain | .supWaitAckCrit | .supSend | .supWaitAckXfer =>
      p.debt = 0 ∧ p.sleepers = 0 ∧ p.held = none
  | .emitRem =>
      p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧ p.sleepers = 0 ∧ p.held = none

theorem procShape_initProc : ProcShape initProc := by
  simp [ProcShape, initProc]

/-- Every `portStep` preserves `ProcShape`. -/
theorem procShape_portStep {d : Direction}
    {a : match d with | .input => Request | .output => Reply}
    {p q : ProcState} (hp : ProcShape p) (hstep : portStep (d := d) a p q) :
    ProcShape q := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          simp only [portStep] at hstep
          subst hstep
          by_cases hpc : p.pc = .rem
          · simp [hpc, ProcShape]
          · simpa [hpc] using hp
      | release =>
          simp only [portStep] at hstep
          subst hstep
          by_cases hpc : p.pc = .inCrit
          · rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
            simp only at hpc
            subst hpc
            simpa [ProcShape] using hp
          · simpa [hpc] using hp
  | output =>
      cases a with
      | grant =>
          simp only [portStep] at hstep
          rcases hstep with ⟨hpc, rfl⟩
          rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
          simp only at hpc
          subst hpc
          simpa [ProcShape] using hp
      | done =>
          simp only [portStep] at hstep
          rcases hstep with ⟨_, rfl⟩
          simp [ProcShape]

/-- Every `rmwStep` preserves `ProcShape` unconditionally (for every cell value and `n`). -/
theorem procShape_rmwStep {n : Nat} {st : ProcState} {cell : CellVal n}
    (h : ProcShape st) : ProcShape (rmwStep st cell).1 := by
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem =>
      cases cell <;> simpa [rmwStep] using h
  | enter =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle =>
          simp [rmwStep, ProcShape]
      | count c =>
          by_cases hlt : c.val + 1 < half n + 1
          · simp [rmwStep, hlt, ProcShape]
          · by_cases hs : sleepers = 0 ∧ 0 < half n
            · simp [rmwStep, hlt, hs, ProcShape]
            · simp [rmwStep, hlt, hs, ProcShape]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            by_cases hs : sleepers = 0
            · simp [rmwStep, hs, ProcShape]
            · simp [rmwStep, hs, ProcShape]
          · simp [rmwStep, hm, ProcShape]
  | execWork =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle =>
          by_cases hd : debt > 0 <;> simp [rmwStep, hd, ProcShape]
      | count c =>
          by_cases hd : debt + c.val > 0
          · simp [rmwStep, hd, ProcShape]
          · simp [rmwStep, hd, ProcShape]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp [rmwStep, ProcShape]
          · by_cases hd : debt > 0
            · simp [rmwStep, hm, hd, ProcShape]
            · simp [rmwStep, hm, hd, ProcShape]
  | execWaitStop =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, hheld⟩
      cases cell with
      | idle =>
          cases held <;> by_cases hd : debt > 0 <;> simp [rmwStep, hd, ProcShape, hheld]
      | count c =>
          by_cases hd : debt + c.val > 0
          · simp [rmwStep, hd, ProcShape, hheld]
          · cases held <;> simp [rmwStep, hd, ProcShape]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp [rmwStep, ProcShape, hheld]
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · simp [rmwStep, hm, hd, ProcShape]
                · simp [rmwStep, hm, hd, ProcShape]
            | some m' =>
                simp [rmwStep, hm, ProcShape, hheld]
  | execOwnFree =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | msg _ => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hd : debt + c.val > 0 <;> simp [rmwStep, hd, ProcShape]
  | asleep =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c => simp [rmwStep, ProcShape]
      | msg m =>
          cases m with
          | wake => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | restore m =>
      simp only [ProcShape] at h
      rcases h with ⟨hm, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape, hm]
      | count c =>
          by_cases hc : c.val = 0
          · simp [rmwStep, hc, ProcShape]
          · simp [rmwStep, hc, ProcShape, hm]
      | msg m' =>
          cases m' with
          | sleep =>
              by_cases hs : sleepers = 0
              · simp [rmwStep, hs, ProcShape]
              · simp [rmwStep, hs, ProcShape, hm]
          | _ => simp [rmwStep, ProcShape, hm]
  | buf =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c => simp [rmwStep, ProcShape]
      | msg m =>
          cases m with
          | enterMain => simp [rmwStep, ProcShape]
          | sleep =>
              by_cases hs : sleepers = 0
              · simp [rmwStep, hs, ProcShape]
              · simp [rmwStep, hs, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | main =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c => simp [rmwStep, ProcShape]
      | msg m =>
          cases m with
          | enterCrit => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | recvState =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0 <;> simp [rmwStep, hc, ProcShape]
      | msg m =>
          cases m with
          | incMain => simp [rmwStep, ProcShape]
          | incBuf => simp [rmwStep, ProcShape]
          | handoffDone => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | emitCrit =>
      cases cell <;> simpa [rmwStep] using h
  | inCrit =>
      cases cell <;> simpa [rmwStep] using h
  | supCheck =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0
          · simp [rmwStep, hc, ProcShape]
          · by_cases hs : sleepers > 0
            · simp [rmwStep, hc, hs, ProcShape]
            · have hs0 : sleepers = 0 := by omega
              by_cases hm : main > 0
              · simp [rmwStep, hc, hs, hm, ProcShape, hs0]
              · by_cases hb : buf > 0
                · simp [rmwStep, hc, hs, hm, hb, ProcShape, hs0]
                · simp [rmwStep, hc, hs, hm, hb, ProcShape, hs0]
      | msg m => simp [rmwStep, ProcShape]
  | supDrain =>
      simp only [ProcShape] at h
      rcases h with ⟨hmain, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape, hmain]
      | count c =>
          by_cases hc : c.val > 0
          · simp [rmwStep, hc, ProcShape, hmain]
          · by_cases hb : buf > 0
            · simp [rmwStep, hc, hb, ProcShape]
            · simp [rmwStep, hc, hb, ProcShape]
      | msg m => simp [rmwStep, ProcShape, hmain]
  | supWaitAckWake =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0 <;> simp [rmwStep, hc, ProcShape]
      | msg m =>
          cases m with
          | ackWake => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | supWaitAckMain =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0 <;> simp [rmwStep, hc, ProcShape]
      | msg m =>
          cases m with
          | ackMain => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | supWaitAckCrit =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0 <;> simp [rmwStep, hc, ProcShape]
      | msg m =>
          cases m with
          | ackCrit => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | supSend =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0
          · simp [rmwStep, hc, ProcShape]
          · by_cases hm : main > 0
            · simp [rmwStep, hc, hm, ProcShape]
            · by_cases hb : buf > 0
              · simp [rmwStep, hc, hm, hb, ProcShape]
              · simp [rmwStep, hc, hm, hb, ProcShape]
      | msg m => simp [rmwStep, ProcShape]
  | supWaitAckXfer =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep, ProcShape]
      | count c =>
          by_cases hc : c.val > 0 <;> simp [rmwStep, hc, ProcShape]
      | msg m =>
          cases m with
          | ackXfer => simp [rmwStep, ProcShape]
          | _ => simp [rmwStep, ProcShape]
  | emitRem =>
      cases cell <;> simpa [rmwStep] using h

theorem procShape_accessOutcome {n : Nat} {op : RMWOp} {p q : ProcState}
    {old new : CellVal n} (hp : ProcShape p) (hacc : accessOutcome op p old q new) :
    ProcShape q := by
  rcases hacc with ⟨_, hstep⟩
  have hq : q = (rmwStep p old).1 := congrArg Prod.fst hstep
  rw [hq]
  exact procShape_rmwStep hp

/-! ### Exact One-Step Scalar Conservation -/

/-- Every `portStep` conserves the actor's `procBal` vector under `ProcShape`. -/
theorem portStep_balance {d : Direction}
    {a : match d with | .input => Request | .output => Reply}
    {p q : ProcState} (hp : ProcShape p) (hstep : portStep (d := d) a p q) :
    procBal q = procBal p := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          simp only [portStep] at hstep
          subst hstep
          by_cases hpc : p.pc = .rem
          · rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
            simp only at hpc
            subst hpc
            simp only [ProcShape] at hp
            rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩
            ext <;> simp [procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain,
              PC.inAsleep, PC.restoredMsg]
          · simp [hpc]
      | release =>
          simp only [portStep] at hstep
          subst hstep
          by_cases hpc : p.pc = .inCrit
          · rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
            simp only at hpc
            subst hpc
            ext <;> simp [procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain,
              PC.inAsleep, PC.restoredMsg]
          · simp [hpc]
  | output =>
      cases a with
      | grant =>
          simp only [portStep] at hstep
          rcases hstep with ⟨hpc, rfl⟩
          rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
          simp only at hpc
          subst hpc
          ext <;> simp [procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
            optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain,
            PC.inAsleep, PC.restoredMsg]
      | done =>
          simp only [portStep] at hstep
          rcases hstep with ⟨hpc, rfl⟩
          rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
          simp only at hpc
          subst hpc
          simp only [ProcShape] at hp
          rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩
          ext <;> simp [procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
            optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain,
            PC.inAsleep, PC.restoredMsg]

/-- Core actor-plus-cell scalar conservation theorem for `rmwStep` (`2 ≤ n`). -/
theorem rmwStep_balance {n : Nat} (hn : 2 ≤ n) {st : ProcState} {cell : CellVal n}
    (h : ProcShape st) :
    procBal (rmwStep st cell).1 + cellBal (rmwStep st cell).2 =
      procBal st + cellBal cell := by
  have hzero : ((0 : Fin (half n + 1)).val : Int) = 0 := rfl
  have h1 : (finOneSat n).val = 1 := finOneSat_val hn
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem =>
      cases cell <;> simp [rmwStep]
  | enter =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle =>
          ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
            optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
            PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
            finZero_val]
      | count c =>
          by_cases hlt : c.val + 1 < half n + 1
          · ext <;> simp [rmwStep, hlt, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit] <;>
              omega
          · by_cases hs : sleepers = 0 ∧ 0 < half n
            · ext <;> simp [rmwStep, hlt, hs, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, finZero_val] <;> omega
            · simp [rmwStep, hlt, hs]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            by_cases hs : sleepers = 0
            · ext <;> simp [rmwStep, hs, h1, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                omega
            · simp [rmwStep, hs]
          · ext <;> simp [rmwStep, hm, h1, cellBufCredit_msg_ne_sleep hm,
              cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
              procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
              PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
              cellStopCredit, cellWakeCredit] <;> omega
  | execWork =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle =>
          by_cases hd : debt > 0 <;>
            ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val] <;> omega
      | count c =>
          by_cases hd : debt + c.val > 0
          · ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              msgBufCredit, msgMainCredit, msgWakeCredit] <;> omega
          · ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp [rmwStep]
          · by_cases hd : debt > 0
            · ext <;> simp [rmwStep, hm, hd, cellBufCredit_msg_ne_sleep hm,
                cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                omega
            · ext <;> simp [rmwStep, hm, hd, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg] <;> omega
  | execWaitStop =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, hheld⟩
      cases cell with
      | idle =>
          cases held with
          | none =>
              by_cases hd : debt > 0 <;>
                ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val] <;> omega
          | some m =>
              simp [rmwStep]
      | count c =>
          by_cases hd : debt + c.val > 0
          · ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              msgBufCredit, msgMainCredit, msgWakeCredit] <;> omega
          · cases held with
            | none =>
                ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                  optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                  PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                  finZero_val] <;> omega
            | some m =>
                have hm : m ≠ .sleep := fun heq => hheld (by rw [heq])
                ext <;> simp [rmwStep, hd, cellBufCredit_msg_ne_sleep hm,
                  cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
                  procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                  PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                  cellStopCredit, cellWakeCredit] <;> (cases m <;> simp_all [msgWakeCredit] <;> omega)
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp [rmwStep]
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · ext <;> simp [rmwStep, hm, hd, cellBufCredit_msg_ne_sleep hm,
                    cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
                    procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                    PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                    cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                    omega
                · ext <;> simp [rmwStep, hm, hd, procBufMsgCredit, procMainMsgCredit,
                    procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                    PC.inMain, PC.inAsleep, PC.restoredMsg] <;> omega
            | some m' =>
                simp [rmwStep, hm]
  | execOwnFree =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | msg _ => simp [rmwStep]
      | count c =>
          by_cases hd : debt + c.val > 0 <;>
            ext <;> simp [rmwStep, hd, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val] <;> omega
  | asleep =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c => simp [rmwStep]
      | msg m =>
          cases m with
          | wake =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit]
          | _ => simp [rmwStep]
  | restore m =>
      simp only [ProcShape] at h
      rcases h with ⟨hm, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val = 0
          · ext <;> simp [rmwStep, hc, cellBufCredit_msg_ne_sleep hm,
              cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
              procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
              PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
              cellStopCredit, cellWakeCredit] <;> (cases m <;> simp_all [msgWakeCredit] <;> omega)
          · simp [rmwStep, hc]
      | msg m' =>
          cases m' with
          | sleep =>
              by_cases hs : sleepers = 0
              · ext <;> simp [rmwStep, hs, cellBufCredit_msg_ne_sleep hm,
                  cellStopCredit_msg_ne_sleep hm, procBufMsgCredit, procMainMsgCredit,
                  procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                  PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                  cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                  (cases m <;> simp_all [msgWakeCredit] <;> omega)
              · simp [rmwStep, hs]
          | _ => simp [rmwStep]
  | buf =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c => simp [rmwStep]
      | msg m =>
          cases m with
          | enterMain =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit]
          | sleep =>
              by_cases hs : sleepers = 0
              · ext <;> simp [rmwStep, hs, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                  optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                  PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                  msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val]
              · simp [rmwStep, hs]
          | _ => simp [rmwStep]
  | main =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c => simp [rmwStep]
      | msg m =>
          cases m with
          | enterCrit =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit]
          | _ => simp [rmwStep]
  | recvState =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · simp [rmwStep, hc]
      | msg m =>
          cases m with
          | incMain =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit] <;> omega
          | incBuf =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit] <;> omega
          | handoffDone =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val]
          | _ => simp [rmwStep]
  | emitCrit =>
      cases cell <;> simp [rmwStep]
  | inCrit =>
      cases cell <;> simp [rmwStep]
  | supCheck =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · by_cases hs : sleepers > 0
            · ext <;> simp [rmwStep, hc, hs, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                (first | exact Fin.ext (by omega) | omega)
            · by_cases hm : main > 0
              · ext <;> simp [rmwStep, hc, hs, hm, procBufMsgCredit, procMainMsgCredit,
                  procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                  PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                  cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                  (first | exact Fin.ext (by omega) | omega)
              · by_cases hb : buf > 0
                · ext <;> simp [rmwStep, hc, hs, hm, hb, procBufMsgCredit, procMainMsgCredit,
                    procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                    PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                    cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                    omega
                · ext <;> simp [rmwStep, hc, hs, hm, hb, procBufMsgCredit, procMainMsgCredit,
                    procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                    PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                    cellStopCredit, cellWakeCredit] <;> omega
      | msg m => simp [rmwStep]
  | supDrain =>
      simp only [ProcShape] at h
      rcases h with ⟨hmain, rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · by_cases hb : buf > 0
            · ext <;> simp [rmwStep, hc, hb, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                omega
            · ext <;> simp [rmwStep, hc, hb, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                omega
      | msg m => simp [rmwStep]
  | supWaitAckWake =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · simp [rmwStep, hc]
      | msg m =>
          cases m with
          | ackWake =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val] <;> omega
          | _ => simp [rmwStep]
  | supWaitAckMain =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · simp [rmwStep, hc]
      | msg m =>
          cases m with
          | ackMain =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val] <;> omega
          | _ => simp [rmwStep]
  | supWaitAckCrit =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · simp [rmwStep, hc]
      | msg m =>
          cases m with
          | ackCrit =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val]
          | _ => simp [rmwStep]
  | supSend =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · by_cases hm : main > 0
            · ext <;> simp [rmwStep, hc, hm, procBufMsgCredit, procMainMsgCredit,
                procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                (first | exact Fin.ext (by omega) | omega)
            · by_cases hb : buf > 0
              · ext <;> simp [rmwStep, hc, hm, hb, procBufMsgCredit, procMainMsgCredit,
                  procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                  PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                  cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                  omega
              · ext <;> simp [rmwStep, hc, hm, hb, procBufMsgCredit, procMainMsgCredit,
                  procWakeMsgCredit, optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer,
                  PC.inMain, PC.inAsleep, PC.restoredMsg, cellBufCredit, cellMainCredit,
                  cellStopCredit, cellWakeCredit, msgBufCredit, msgMainCredit, msgWakeCredit] <;>
                  omega
      | msg m => simp [rmwStep]
  | supWaitAckXfer =>
      simp only [ProcShape] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          by_cases hc : c.val > 0
          · ext <;> simp [rmwStep, hc, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
              optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
              PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
              finZero_val] <;> omega
          · simp [rmwStep, hc]
      | msg m =>
          cases m with
          | ackXfer =>
              ext <;> simp [rmwStep, procBufMsgCredit, procMainMsgCredit, procWakeMsgCredit,
                optBufCredit, optMainCredit, optWakeCredit, PC.inBuffer, PC.inMain, PC.inAsleep,
                PC.restoredMsg, cellBufCredit, cellMainCredit, cellStopCredit, cellWakeCredit,
                msgBufCredit, msgMainCredit, msgWakeCredit, finZero_val]
          | _ => simp [rmwStep]
  | emitRem =>
      cases cell <;> simp [rmwStep]

theorem accessOutcome_balance {n : Nat} (hn : 2 ≤ n) {op : RMWOp} {p q : ProcState}
    {old new : CellVal n} (hp : ProcShape p) (hacc : accessOutcome op p old q new) :
    procBal q + cellBal new = procBal p + cellBal old := by
  rcases hacc with ⟨_, hstep⟩
  have hq : q = (rmwStep p old).1 := congrArg Prod.fst hstep
  have hnew : new = (rmwStep p old).2 := congrArg Prod.snd hstep
  rw [hq, hnew]
  exact rmwStep_balance hn hp

/-! ### Global Sum, Single-Actor Update Lift, and `LocalSteps` Preservation -/

/-- Sum of `procBal` over all `n` processes. -/
def sumProcBal {n : Nat} (f : Fin n → ProcState) : Balance :=
  ⟨∑ i : Fin n, (procBal (f i)).buf,
   ∑ i : Fin n, (procBal (f i)).main,
   ∑ i : Fin n, (procBal (f i)).sleep⟩

/-- Combined global `(buf, main, sleep)` balance of a process array and the shared cell. -/
def globalBal {n : Nat} (f : Fin n → ProcState) (cell : CellVal n) : Balance :=
  sumProcBal f + cellBal cell

/-- Global per-process shape invariant: every process satisfies `ProcShape`. -/
def GlobalShape {n : Nat} (f : Fin n → ProcState) : Prop :=
  ∀ i : Fin n, ProcShape (f i)

/-- Updating a single actor's process state changes any additive `Int`-valued sum over
`Fin n` by exactly the actor's scalar delta. -/
theorem sum_eq_of_eq_except {n : Nat} (g : ProcState → Int)
    {f f' : Fin n → ProcState} (i : Fin n)
    (hother : ∀ j : Fin n, j ≠ i → f' j = f j) :
    (∑ j : Fin n, g (f' j)) - g (f' i) = (∑ j : Fin n, g (f j)) - g (f i) := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j => g (f' j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => g (f j)) (Finset.mem_univ i)
  have heq :
      (∑ j ∈ Finset.univ.erase i, g (f' j)) = ∑ j ∈ Finset.univ.erase i, g (f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hother j (Finset.mem_erase.mp hj).1]
  omega

/-- Generic single-actor lift: any step modifying only actor `i` and `cell` that
preserves `procBal + cellBal` preserves `globalBal`. -/
theorem globalBal_eq_of_single_actor {n : Nat}
    {f f' : Fin n → ProcState} {cell cell' : CellVal n} (i : Fin n)
    (hother : ∀ j : Fin n, j ≠ i → f' j = f j)
    (hactor : procBal (f' i) + cellBal cell' = procBal (f i) + cellBal cell) :
    globalBal f' cell' = globalBal f cell := by
  have hbuf := sum_eq_of_eq_except (fun p => (procBal p).buf) i hother
  have hmain := sum_eq_of_eq_except (fun p => (procBal p).main) i hother
  have hsleep := sum_eq_of_eq_except (fun p => (procBal p).sleep) i hother
  have hab : (procBal (f' i)).buf + (cellBal cell').buf =
      (procBal (f i)).buf + (cellBal cell).buf := congrArg Balance.buf hactor
  have ham : (procBal (f' i)).main + (cellBal cell').main =
      (procBal (f i)).main + (cellBal cell).main := congrArg Balance.main hactor
  have has : (procBal (f' i)).sleep + (cellBal cell').sleep =
      (procBal (f i)).sleep + (cellBal cell).sleep := congrArg Balance.sleep hactor
  ext <;> simp only [globalBal, sumProcBal, Balance.add_buf, Balance.add_main, Balance.add_sleep] <;>
    omega

/-- Single-actor lift specialized to `updateProc`. -/
theorem globalBal_updateProc {n : Nat}
    (f : Fin n → ProcState) (i : Fin n) (q : ProcState) (cell cell' : CellVal n)
    (hactor : procBal q + cellBal cell' = procBal (f i) + cellBal cell) :
    globalBal (updateProc f i q) cell' = globalBal f cell := by
  apply globalBal_eq_of_single_actor i
  · intro j hj
    simp [updateProc, hj]
  · simpa [updateProc] using hactor

theorem globalShape_updateProc {n : Nat} {f : Fin n → ProcState} {i : Fin n} {q : ProcState}
    (hf : GlobalShape f) (hq : ProcShape q) :
    GlobalShape (updateProc f i q) := by
  intro j
  by_cases hji : j = i
  · simpa [updateProc, hji] using hq
  · simpa [updateProc, hji] using hf j

theorem globalShape_initLocalConfig (n : Nat) :
    GlobalShape (initLocalConfig n).proc := by
  intro _
  exact procShape_initProc

theorem globalBal_initLocalConfig (n : Nat) :
    globalBal (initLocalConfig n).proc (initLocalConfig n).cell = 0 := by
  ext <;> simp [globalBal, sumProcBal, initLocalConfig]

theorem globalShape_localStep {n : Nat} {s t : LocalConfig n}
    (hs : GlobalShape s.proc) (hstep : LocalStep s t) :
    GlobalShape t.proc := by
  cases hstep with
  | port i d a s q hp =>
      exact globalShape_updateProc hs (procShape_portStep (hs i) hp)
  | rmw i s q v hacc =>
      exact globalShape_updateProc hs (procShape_accessOutcome (hs i) hacc)

theorem globalBal_localStep {n : Nat} (hn : 2 ≤ n) {s t : LocalConfig n}
    (hs : GlobalShape s.proc) (hstep : LocalStep s t) :
    globalBal t.proc t.cell = globalBal s.proc s.cell := by
  cases hstep with
  | port i d a s q hp =>
      apply globalBal_updateProc
      rw [portStep_balance (hs i) hp]
  | rmw i s q v hacc =>
      apply globalBal_updateProc
      exact accessOutcome_balance hn (hs i) hacc

theorem globalShape_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) :
    GlobalShape s.proc := by
  induction h with
  | refl => exact globalShape_initLocalConfig n
  | tail _ hstep ih => exact globalShape_localStep ih hstep

theorem globalBal_localSteps {n : Nat} (hn : 2 ≤ n) {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) :
    globalBal s.proc s.cell = 0 := by
  induction h with
  | refl => exact globalBal_initLocalConfig n
  | tail hpre hstep ih =>
      rw [globalBal_localStep hn (globalShape_localSteps hpre) hstep, ih]

/-! ### Natural-Number Cardinality Projections -/

private theorem sum_sub_int {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Int) :
    (∑ x ∈ s, (f x - g x)) = (∑ x ∈ s, f x) - (∑ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
      omega

private theorem sum_natCast_int {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Nat) :
    (∑ x ∈ s, (f x : Int)) = ((∑ x ∈ s, f x : Nat) : Int) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      omega

private theorem sum_bool_indicator {α : Type*} (s : Finset α) (p : α → Bool) :
    (∑ x ∈ s, if p x = true then (1 : Nat) else 0) =
      (s.filter (fun x => p x = true)).card := by
  have h := Finset.sum_filter (s := s) (p := fun x => p x = true) (f := fun _ => (1 : Nat))
  rw [← h]
  simp

private theorem single_le_sum_nat {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → Nat) {i : α} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hi]
  omega

private theorem exists_of_filter_card_pos {n : Nat} {p : Fin n → Bool}
    (h : 0 < (Finset.univ.filter (fun i => p i = true)).card) :
    ∃ i : Fin n, p i = true := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Number of processes currently occupying buffer modes (`.buf` or `.restore _`). -/
def bufProcCount {n : Nat} (f : Fin n → ProcState) : Nat :=
  (Finset.univ.filter (fun i : Fin n => (f i).pc.inBuffer = true)).card

/-- Number of processes currently in `.main`. -/
def mainProcCount {n : Nat} (f : Fin n → ProcState) : Nat :=
  (Finset.univ.filter (fun i : Fin n => (f i).pc.inMain = true)).card

/-- Number of processes currently in `.asleep`. -/
def asleepProcCount {n : Nat} (f : Fin n → ProcState) : Nat :=
  (Finset.univ.filter (fun i : Fin n => (f i).pc.inAsleep = true)).card

theorem globalBal_buf_eq {n : Nat} (f : Fin n → ProcState) (cell : CellVal n) :
    (globalBal f cell).buf =
      (bufProcCount f : Int)
      - ((∑ i : Fin n, (f i).buf : Nat) : Int)
      - ((∑ i : Fin n, (f i).debt : Nat) : Int)
      - ((∑ i : Fin n, procBufMsgCredit (f i) : Nat) : Int)
      - (cellBufCredit cell : Int) := by
  let ind (i : Fin n) : Nat := if (f i).pc.inBuffer then 1 else 0
  have h1 :
      (∑ i : Fin n, (procBal (f i)).buf) =
        (∑ i : Fin n, (ind i : Int))
        - (∑ i : Fin n, ((f i).buf : Int))
        - (∑ i : Fin n, ((f i).debt : Int))
        - (∑ i : Fin n, (procBufMsgCredit (f i) : Int)) := by
    simp only [procBal_buf]
    rw [sum_sub_int, sum_sub_int, sum_sub_int]
  have h2 :
      (∑ i : Fin n, (ind i : Int)) =
        (bufProcCount f : Int) := by
    rw [sum_natCast_int]
    change (↑(∑ i : Fin n, if (f i).pc.inBuffer then (1 : Nat) else 0) : Int) = _
    rw [sum_bool_indicator]
    rfl
  simp only [globalBal, sumProcBal, Balance.add_buf, cellBal_buf]
  rw [h1, h2, sum_natCast_int, sum_natCast_int, sum_natCast_int]
  omega

theorem globalBal_main_eq {n : Nat} (f : Fin n → ProcState) (cell : CellVal n) :
    (globalBal f cell).main =
      (mainProcCount f : Int)
      - ((∑ i : Fin n, (f i).main : Nat) : Int)
      - ((∑ i : Fin n, procMainMsgCredit (f i) : Nat) : Int)
      - (cellMainCredit cell : Int) := by
  let ind (i : Fin n) : Nat := if (f i).pc.inMain then 1 else 0
  have h1 :
      (∑ i : Fin n, (procBal (f i)).main) =
        (∑ i : Fin n, (ind i : Int))
        - (∑ i : Fin n, ((f i).main : Int))
        - (∑ i : Fin n, (procMainMsgCredit (f i) : Int)) := by
    simp only [procBal_main]
    rw [sum_sub_int, sum_sub_int]
  have h2 :
      (∑ i : Fin n, (ind i : Int)) =
        (mainProcCount f : Int) := by
    rw [sum_natCast_int]
    change (↑(∑ i : Fin n, if (f i).pc.inMain then (1 : Nat) else 0) : Int) = _
    rw [sum_bool_indicator]
    rfl
  simp only [globalBal, sumProcBal, Balance.add_main, cellBal_main]
  rw [h1, h2, sum_natCast_int, sum_natCast_int]
  omega

theorem globalBal_sleep_eq {n : Nat} (f : Fin n → ProcState) (cell : CellVal n) :
    (globalBal f cell).sleep =
      (asleepProcCount f : Int)
      - ((∑ i : Fin n, (f i).sleepers : Nat) : Int)
      - ((∑ i : Fin n, procWakeMsgCredit (f i) : Nat) : Int)
      + (cellStopCredit cell : Int)
      - (cellWakeCredit cell : Int) := by
  let ind (i : Fin n) : Nat := if (f i).pc.inAsleep then 1 else 0
  have h1 :
      (∑ i : Fin n, (procBal (f i)).sleep) =
        (∑ i : Fin n, (ind i : Int))
        - (∑ i : Fin n, ((f i).sleepers : Int))
        - (∑ i : Fin n, (procWakeMsgCredit (f i) : Int)) := by
    simp only [procBal_sleep]
    rw [sum_sub_int, sum_sub_int]
  have h2 :
      (∑ i : Fin n, (ind i : Int)) =
        (asleepProcCount f : Int) := by
    rw [sum_natCast_int]
    change (↑(∑ i : Fin n, if (f i).pc.inAsleep then (1 : Nat) else 0) : Int) = _
    rw [sum_bool_indicator]
    rfl
  simp only [globalBal, sumProcBal, Balance.add_sleep, cellBal_sleep]
  rw [h1, h2, sum_natCast_int, sum_natCast_int]
  omega

/-- Pure `Nat` buffer accounting equality projected from zero buffer balance. -/
theorem buf_card_eq_of_globalBal_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).buf = 0) :
    bufProcCount f =
      (∑ i : Fin n, (f i).buf)
      + (∑ i : Fin n, (f i).debt)
      + (∑ i : Fin n, procBufMsgCredit (f i))
      + cellBufCredit cell := by
  rw [globalBal_buf_eq] at h
  omega

/-- Pure `Nat` main-queue accounting equality projected from zero main balance. -/
theorem main_card_eq_of_globalBal_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).main = 0) :
    mainProcCount f =
      (∑ i : Fin n, (f i).main)
      + (∑ i : Fin n, procMainMsgCredit (f i))
      + cellMainCredit cell := by
  rw [globalBal_main_eq] at h
  omega

/-- Pure `Nat` sleeper accounting equality projected from zero sleeper balance. -/
theorem asleep_card_eq_of_globalBal_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).sleep = 0) :
    asleepProcCount f + cellStopCredit cell =
      (∑ i : Fin n, (f i).sleepers)
      + (∑ i : Fin n, procWakeMsgCredit (f i))
      + cellWakeCredit cell := by
  rw [globalBal_sleep_eq] at h
  omega

/-! ### Existence Corollaries for Lockout-Freedom Progress -/

theorem exists_inBuffer_of_local_buf_pos {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).buf = 0) {i : Fin n} (hi : 0 < (f i).buf) :
    ∃ j : Fin n, (f j).pc = .buf ∨ ∃ m, (f j).pc = .restore m := by
  have hcard := buf_card_eq_of_globalBal_zero h
  have hle := single_le_sum_nat (fun j : Fin n => (f j).buf) (Finset.mem_univ i)
  have hpos : 0 < bufProcCount f := by omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inBuffer_eq_true_iff _).mp hj⟩

theorem exists_inBuffer_of_local_debt_pos {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).buf = 0) {i : Fin n} (hi : 0 < (f i).debt) :
    ∃ j : Fin n, (f j).pc = .buf ∨ ∃ m, (f j).pc = .restore m := by
  have hcard := buf_card_eq_of_globalBal_zero h
  have hle := single_le_sum_nat (fun j : Fin n => (f j).debt) (Finset.mem_univ i)
  have hpos : 0 < bufProcCount f := by omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inBuffer_eq_true_iff _).mp hj⟩

theorem exists_inBuffer_of_cell_count_pos {n : Nat} {f : Fin n → ProcState}
    {c : Fin (half n + 1)} (h : (globalBal f (.count c)).buf = 0) (hc : 0 < c.val) :
    ∃ j : Fin n, (f j).pc = .buf ∨ ∃ m, (f j).pc = .restore m := by
  have hcard := buf_card_eq_of_globalBal_zero h
  have hpos : 0 < bufProcCount f := by
    simp only [cellBufCredit] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inBuffer_eq_true_iff _).mp hj⟩

theorem exists_inBuffer_of_cell_sleep {n : Nat} {f : Fin n → ProcState}
    (h : (globalBal f (.msg .sleep)).buf = 0) :
    ∃ j : Fin n, (f j).pc = .buf ∨ ∃ m, (f j).pc = .restore m := by
  have hcard := buf_card_eq_of_globalBal_zero h
  have hpos : 0 < bufProcCount f := by
    simp only [cellBufCredit] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inBuffer_eq_true_iff _).mp hj⟩

theorem exists_inBuffer_of_cell_enterMain {n : Nat} {f : Fin n → ProcState}
    (h : (globalBal f (.msg .enterMain)).buf = 0) :
    ∃ j : Fin n, (f j).pc = .buf ∨ ∃ m, (f j).pc = .restore m := by
  have hcard := buf_card_eq_of_globalBal_zero h
  have hpos : 0 < bufProcCount f := by
    simp only [cellBufCredit, msgBufCredit] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inBuffer_eq_true_iff _).mp hj⟩

theorem exists_inMain_of_local_main_pos {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : (globalBal f cell).main = 0) {i : Fin n} (hi : 0 < (f i).main) :
    ∃ j : Fin n, (f j).pc = .main := by
  have hcard := main_card_eq_of_globalBal_zero h
  have hle := single_le_sum_nat (fun j : Fin n => (f j).main) (Finset.mem_univ i)
  have hpos : 0 < mainProcCount f := by omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inMain_eq_true_iff _).mp hj⟩

theorem exists_inMain_of_cell_enterCrit {n : Nat} {f : Fin n → ProcState}
    (h : (globalBal f (.msg .enterCrit)).main = 0) :
    ∃ j : Fin n, (f j).pc = .main := by
  have hcard := main_card_eq_of_globalBal_zero h
  have hpos : 0 < mainProcCount f := by
    simp only [cellMainCredit, msgMainCredit] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inMain_eq_true_iff _).mp hj⟩

theorem exists_inAsleep_of_local_sleepers_pos {n : Nat} {f : Fin n → ProcState}
    {cell : CellVal n} (h : (globalBal f cell).sleep = 0)
    (hns : cell ≠ .msg .sleep) {i : Fin n} (hi : 0 < (f i).sleepers) :
    ∃ j : Fin n, (f j).pc = .asleep := by
  have hcard := asleep_card_eq_of_globalBal_zero h
  have hstop : cellStopCredit cell = 0 := cellStopCredit_eq_zero_of_ne_sleep hns
  have hle := single_le_sum_nat (fun j : Fin n => (f j).sleepers) (Finset.mem_univ i)
  have hpos : 0 < asleepProcCount f := by omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inAsleep_eq_true_iff _).mp hj⟩

theorem exists_inAsleep_of_cell_wake {n : Nat} {f : Fin n → ProcState}
    (h : (globalBal f (.msg .wake)).sleep = 0) :
    ∃ j : Fin n, (f j).pc = .asleep := by
  have hcard := asleep_card_eq_of_globalBal_zero h
  have hpos : 0 < asleepProcCount f := by
    simp only [cellStopCredit, cellWakeCredit, msgWakeCredit] at hcard
    omega
  obtain ⟨j, hj⟩ := exists_of_filter_card_pos hpos
  exact ⟨j, (PC.inAsleep_eq_true_iff _).mp hj⟩

end DistributedAlgorithms.MutualExclusion.ExecutiveME
