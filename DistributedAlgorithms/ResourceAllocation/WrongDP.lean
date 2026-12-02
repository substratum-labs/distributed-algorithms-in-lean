import DistributedAlgorithms.ResourceAllocation.SymmetricDining

/-!
# WrongDP (Lynch §11.2, pp. 342–344)

Models the symmetric right-first CAS / left-first polling Dining Philosophers
protocol `WrongDP` and constructs an explicit infinite fair execution with:
1. an `n`-step all-try prefix,
2. an `n`-step all-right-fork-taken round, and
3. forever-repeating fairly scheduled rounds of no-op left-fork tests.

Every philosopher remains forever `Enabled` after step `2 * n`, yet no `grant`
is ever emitted — directly distinguishing **progress deadlock** (livelock) from
**absence of enabled actions** (a halted/stuck state).
-/

namespace DistributedAlgorithms.ResourceAllocation.WrongDP

open IOA SharedMemory.LocalReplay
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable At Emits ProcessTasks tasks tasks_process)

/-- Shared fork variable state in `WrongDP`. -/
inductive ForkVal where
  | free
  | taken
  deriving DecidableEq

/-- Local program counter of each philosopher in `WrongDP`. -/
inductive PC where
  | rem
  | tryRight
  | tryLeft
  | enterCrit
  | crit
  | relRight
  | relLeft
  | leaveExit
  deriving DecidableEq

/-- Atomic operations on each relative fork: test-and-set (`cas`) and `reset`. -/
inductive ForkOp where
  | cas
  | reset
  deriving DecidableEq

/-- Input/output port transition relation of `WrongDP`. -/
def port : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → PC → PC → Prop
  | .input, .tryEntry, PC.rem, q => q = PC.tryRight
  | .input, .tryEntry, p, q => q = p
  | .input, .release, PC.crit, q => q = PC.relRight
  | .input, .release, p, q => q = p
  | .output, .grant, PC.enterCrit, q => q = PC.crit
  | .output, .done, PC.leaveExit, q => q = PC.rem
  | .output, _, _, _ => False

/-- Readiness predicate for right-first acquisition, left-first polling, and
exit-region fork resets. -/
def ready : {side : ForkSide} → ForkOp → PC → Prop
  | .right, ForkOp.cas, p => p = PC.tryRight
  | .left, ForkOp.cas, p => p = PC.tryLeft
  | .right, ForkOp.reset, p => p = PC.relRight
  | .left, ForkOp.reset, p => p = PC.relLeft

/-- Atomic read-modify-write outcomes for `WrongDP` fork operations. -/
def outcome : {side : ForkSide} → ForkOp → PC → ForkVal → PC → ForkVal → Prop
  | .right, ForkOp.cas, PC.tryRight, ForkVal.free, q, w => q = PC.tryLeft ∧ w = ForkVal.taken
  | .right, ForkOp.cas, PC.tryRight, ForkVal.taken, q, w => q = PC.tryRight ∧ w = ForkVal.taken
  | .left, ForkOp.cas, PC.tryLeft, ForkVal.free, q, w => q = PC.enterCrit ∧ w = ForkVal.taken
  | .left, ForkOp.cas, PC.tryLeft, ForkVal.taken, q, w => q = PC.tryLeft ∧ w = ForkVal.taken
  | .right, ForkOp.reset, PC.relRight, _, q, w => q = PC.relLeft ∧ w = ForkVal.free
  | .left, ForkOp.reset, PC.relLeft, _, q, w => q = PC.leaveExit ∧ w = ForkVal.free
  | _, _, _, _, _, _ => False

/-- `WrongDP` packaged as a `SymmetricProtocol` under the §11.1.4 architecture. -/
@[reducible] def protocol : SymmetricProtocol where
  Proc := PC
  Val := ForkVal
  Local := PEmpty
  Access _ := ForkOp
  Private := PEmpty
  procStart p := p = PC.rem
  varStart v := v = ForkVal.free
  procInit := ⟨PC.rem, rfl⟩
  varInit := ⟨ForkVal.free, rfl⟩
  port := fun {d} => port (d := d)
  localStep a _ _ := nomatch a
  ready := fun {side} => ready (side := side)
  outcome := fun {side} => outcome (side := side)
  accessTotal := by
    intro side a p hready v
    cases side <;> cases a
    · simp only [ready] at hready; subst p
      cases v
      · exact ⟨PC.tryLeft, ForkVal.taken, rfl, rfl⟩
      · exact ⟨PC.tryRight, ForkVal.taken, rfl, rfl⟩
    · simp only [ready] at hready; subst p
      exact ⟨PC.relLeft, ForkVal.free, rfl, rfl⟩
    · simp only [ready] at hready; subst p
      cases v
      · exact ⟨PC.enterCrit, ForkVal.taken, rfl, rfl⟩
      · exact ⟨PC.tryLeft, ForkVal.taken, rfl, rfl⟩
    · simp only [ready] at hready; subst p
      exact ⟨PC.leaveExit, ForkVal.free, rfl, rfl⟩
  procInput := by
    intro b p
    cases b <;> cases p <;> exact ⟨_, rfl⟩

/-- Immediate failure of `WrongDP` by Theorem 11.2. -/
theorem wrongDP_not_solves {n : Nat} (hn : 2 ≤ n) :
    ¬ Solves (needsExclusion (dpNeeds n)) (protocol.machine n) :=
  not_solves_symmetric_dining hn protocol

/-! ### Explicit Constructive Livelock / Progress-Deadlock Witness -/

/-- Round-2 choice: acquire the free right fork via CAS. -/
def rightTakeStep : NoGrantStep protocol PC.tryRight ForkVal.free PC.tryLeft ForkVal.taken :=
  NoGrantStep.access (P := protocol) .right ForkOp.cas PC.tryLeft ForkVal.taken rfl (by exact ⟨rfl, rfl⟩)

/-- Round-3+ choice: no-op polling CAS on an already-taken left fork. -/
def leftPollStep : NoGrantStep protocol PC.tryLeft ForkVal.taken PC.tryLeft ForkVal.taken :=
  NoGrantStep.access (P := protocol) .left ForkOp.cas PC.tryLeft ForkVal.taken rfl (by exact ⟨rfl, rfl⟩)

/-- The uniform livelock configuration: every philosopher holds its right fork,
polls its left fork, every fork is `taken`, and every user is `trying`. -/
def deadlockState (n : Nat) : Config (dpUsers (protocol.signature n)) :=
  uniformConfig protocol PC.tryLeft ForkVal.taken .trying

theorem leftPollStep_stateAt {n : Nat} (k : Nat) :
    leftPollStep.toControlled.stateAt (n := n) k = deadlockState n := by
  apply Prod.ext
  · apply SystemState.ext
    · funext j
      change (if j.val < k then PC.tryLeft else PC.tryLeft) = PC.tryLeft
      split <;> rfl
    · funext x
      change (if (ownerOf .left x).val < k then ForkVal.taken else ForkVal.taken) = ForkVal.taken
      split <;> rfl
  · funext j
    change (if j.val < k then Region.trying else Region.trying) = Region.trying
    split <;> rfl

/-- At `deadlockState n`, every philosopher `i` has an enabled no-op left-fork
polling self-loop step. -/
theorem leftPoll_step {n : Nat} (i : Fin n) :
    (closed (protocol.machine n) (dpUsers (protocol.signature n))).step
      (deadlockState n) (leftPollStep.toControlled.action i) (deadlockState n) := by
  have h := leftPollStep.toControlled.step_at (n := n) i.isLt
  rw [leftPollStep_stateAt, leftPollStep_stateAt] at h
  exact h

/-- Every philosopher is `Enabled` at `deadlockState n`: progress deadlock is
not caused by absence of enabled actions. -/
theorem deadlockState_all_enabled {n : Nat} (i : Fin n) :
    Enabled (protocol.machine n) (dpUsers (protocol.signature n)) (deadlockState n) i :=
  ⟨leftPollStep.toControlled.action i, deadlockState n,
   leftPollStep.toControlled.action_owned i, leftPoll_step i⟩

/-- Concrete infinite event stream for `WrongDP` on `n ≥ 2` philosophers:
- `0 ≤ t < n`: all-try prefix,
- `n ≤ t < 2 * n`: all-right-taken CAS round,
- `2 * n ≤ t`: round-robin no-op left-fork polling tests forever. -/
def wrongDPEvents (n : Nat) (hn : 2 ≤ n) (t : Nat) :
    Label (protocol.signature n) × Config (dpUsers (protocol.signature n)) :=
  if h1 : t < n then
    (⟨⟨t, h1⟩, .port .input .tryEntry⟩, tryPrefixState protocol PC.rem PC.tryRight ForkVal.free (t + 1))
  else if h2 : t < 2 * n then
    (rightTakeStep.toControlled.action ⟨t - n, by omega⟩,
     rightTakeStep.toControlled.stateAt (t - n + 1))
  else
    let k : Fin n := ⟨(t - 2 * n) % n, Nat.mod_lt _ (by omega)⟩
    (leftPollStep.toControlled.action k, deadlockState n)

/-- Expected state at boundary `t` along `wrongDPRun n hn`. -/
def wrongDPExpectedState (n : Nat) (t : Nat) : Config (dpUsers (protocol.signature n)) :=
  if t < n then
    tryPrefixState protocol PC.rem PC.tryRight ForkVal.free t
  else if t < 2 * n then
    rightTakeStep.toControlled.stateAt (t - n)
  else
    deadlockState n

/-- Concrete initialized infinite execution path of `WrongDP`. -/
def wrongDPRun (n : Nat) (hn : 2 ≤ n) :
    Path (Config (dpUsers (protocol.signature n))) (Label (protocol.signature n)) :=
  ⟨uniformConfig protocol PC.rem ForkVal.free .remainder, Word.ofStream (wrongDPEvents n hn)⟩

theorem wrongDPRun_stateAt {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    (wrongDPRun n hn).stateAt t = wrongDPExpectedState n t := by
  have hn0 : 0 < n := by omega
  induction t with
  | zero =>
    simp only [Path.stateAt, wrongDPRun, wrongDPExpectedState, ite_eq_left hn0]
    exact (tryPrefixState_zero protocol PC.rem PC.tryRight ForkVal.free).symm
  | succ t _ =>
    simp only [Path.stateAt, wrongDPRun, Word.ofStream]
    by_cases h1 : t < n
    · simp only [wrongDPEvents, dite_eq_left h1]
      by_cases h1' : t + 1 < n
      · simp only [wrongDPExpectedState, ite_eq_left h1']
      · have heq : t + 1 = n := by omega
        simp only [wrongDPExpectedState, heq, Nat.lt_irrefl, ite_false, ite_eq_left (show n < 2*n by omega), Nat.sub_self]
        exact (tryPrefixState_full protocol PC.rem PC.tryRight ForkVal.free).trans
          (rightTakeStep.toControlled.stateAt_zero).symm
    · by_cases h2 : t < 2 * n
      · have h1' : ¬ (t + 1 < n) := by omega
        simp only [wrongDPEvents, dite_eq_right h1, dite_eq_left h2]
        by_cases h2' : t + 1 < 2 * n
        · simp only [wrongDPExpectedState, ite_eq_right h1', ite_eq_left h2']
          have hsub : t + 1 - n = t - n + 1 := by omega
          rw [hsub]
        · have hsub : t - n + 1 = n := by omega
          simp only [wrongDPExpectedState, ite_eq_right h1', ite_eq_right h2', hsub]
          exact rightTakeStep.toControlled.stateAt_full
      · have h1' : ¬ (t + 1 < n) := by omega
        have h2' : ¬ (t + 1 < 2 * n) := by omega
        simp only [wrongDPEvents, wrongDPExpectedState, dite_eq_right h1, dite_eq_right h2,
          ite_eq_right h1', ite_eq_right h2']

theorem wrongDPRun_legal {n : Nat} (hn : 2 ≤ n) :
    (wrongDPRun n hn).Legal (closed (protocol.machine n) (dpUsers (protocol.signature n))) := by
  intro t a s' hev
  simp only [wrongDPRun, Word.ofStream, Option.some.injEq] at hev
  have ha : a = (wrongDPEvents n hn t).1 := (congrArg Prod.fst hev).symm
  have hs' : s' = (wrongDPEvents n hn t).2 := (congrArg Prod.snd hev).symm
  rw [ha, hs', wrongDPRun_stateAt hn t]
  by_cases h1 : t < n
  · simp only [wrongDPExpectedState, wrongDPEvents, ite_eq_left h1, dite_eq_left h1]
    exact tryPrefix_step rfl h1
  · by_cases h2 : t < 2 * n
    · simp only [wrongDPExpectedState, wrongDPEvents, ite_eq_right h1, ite_eq_left h2,
        dite_eq_right h1, dite_eq_left h2]
      exact rightTakeStep.toControlled.step_at (by omega)
    · simp only [wrongDPExpectedState, wrongDPEvents, ite_eq_right h1, ite_eq_right h2,
        dite_eq_right h1, dite_eq_right h2]
      exact leftPoll_step ⟨(t - 2 * n) % n, Nat.mod_lt _ (by omega)⟩

theorem wrongDPRun_fair {n : Nat} (hn : 2 ≤ n) :
    (wrongDPRun n hn).Fair (tasks (protocol.machine n) (dpUsers (protocol.signature n))) := by
  have hn0 : 0 < n := by omega
  rw [Path.fair_iff_of_infinite (wrongDPRun n hn) (tasks (protocol.machine n) (dpUsers (protocol.signature n))) (v := wrongDPEvents n hn) rfl]
  rintro ⟨i, b⟩
  cases b with
  | true =>
    left
    intro N
    let t := 2 * n + (n * N + i.val)
    have hle : N ≤ t := by
      have h1 : N ≤ n * N := by
        have := Nat.mul_le_mul_right N hn0
        simpa using this
      omega
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    have hsub : t - 2 * n = n * N + i.val := by omega
    obtain ⟨_, hmod⟩ := div_mod_unique i.isLt (q := N)
    have hfin : (⟨(t - 2 * n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i :=
      Fin.ext (show (t - 2 * n) % n = i.val by rw [hsub, hmod])
    refine ⟨t, hle, ?_⟩
    simp only [wrongDPEvents, dite_eq_right h1, dite_eq_right h2]
    have hown := leftPollStep.toControlled.action_owned ⟨(t - 2 * n) % n, Nat.mod_lt _ hn0⟩
    exact Prod.ext (hown.1.trans hfin) hown.2
  | false =>
    right
    intro N
    let t := max N (2 * n)
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    refine ⟨t, Nat.le_max_left N (2 * n), ?_⟩
    apply userTask_not_enabled_of_trying
    rw [wrongDPRun_stateAt hn t]
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_right h2]
    rfl

/-- Discriminator theorem for `WrongDP` (`n ≥ 2`): exhibits the concrete fair
infinite execution reaching the all-try boundary at `n` and the all-right-taken
boundary at `2 * n`, remaining forever in `deadlockState n` with every
philosopher `Enabled` at every `t ≥ 2 * n` (no-op left-fork tests scheduled
fairly) while emitting no `grant` after trying — proving progress deadlock
despite omnipresent enabled controlled actions. -/
theorem wrongDP_progress_deadlock_not_stuck {n : Nat} (hn : 2 ≤ n) :
    let r := wrongDPRun n hn
    let A := protocol.machine n
    let U := dpUsers (protocol.signature n)
    let P := tasks A U
    r.IsFairExecution P ∧
    r.stateAt n = uniformConfig protocol PC.tryRight ForkVal.free .trying ∧
    r.stateAt (2 * n) = deadlockState n ∧
    (∀ t ≥ 2 * n, r.stateAt t = deadlockState n) ∧
    (∀ t ≥ 2 * n, ∀ i : Fin n, Enabled A U (r.stateAt t) i) ∧
    (∃ i, At r n i = .trying) ∧
    criticalAt r n = ∅ ∧
    (∀ l ≥ n, ¬ Emits r l .grant) ∧
    ¬ EntryProgress P := by
  have hn0 : 0 < n := by omega
  have hfair : (wrongDPRun n hn).IsFairExecution
      (tasks (protocol.machine n) (dpUsers (protocol.signature n))) :=
    ⟨⟨uniformConfig_initial rfl rfl, wrongDPRun_legal hn⟩, wrongDPRun_fair hn⟩
  have hstate_n : (wrongDPRun n hn).stateAt n = uniformConfig protocol PC.tryRight ForkVal.free .trying := by
    rw [wrongDPRun_stateAt hn n]
    have h1 : ¬ (n < n) := Nat.lt_irrefl n
    have h2 : n < 2 * n := by omega
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_left h2, Nat.sub_self]
    exact ControlledStep.stateAt_zero _
  have hstate_ge : ∀ t ≥ 2 * n, (wrongDPRun n hn).stateAt t = deadlockState n := by
    intro t ht
    rw [wrongDPRun_stateAt hn t]
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_right h2]
  have htry : ∃ i, At (wrongDPRun n hn) n i = .trying := by
    refine ⟨⟨0, hn0⟩, ?_⟩
    change ((wrongDPRun n hn).stateAt n).2 _ = .trying
    rw [hstate_n]
    rfl
  have hcrit : criticalAt (wrongDPRun n hn) n = ∅ := by
    rw [criticalAt_eq_empty_iff]
    intro i
    change ((wrongDPRun n hn).stateAt n).2 i ≠ .critical
    rw [hstate_n]
    exact Region.noConfusion
  have hno_grant : ∀ l ≥ n, ¬ Emits (wrongDPRun n hn) l .grant := by
    intro l hl ⟨j, s', hev⟩
    simp only [wrongDPRun, Word.ofStream, Option.some.injEq] at hev
    have hact : (wrongDPEvents n hn l).1 = ⟨j, .port .output .grant⟩ := congrArg Prod.fst hev
    have h1 : ¬ (l < n) := by omega
    by_cases h2 : l < 2 * n
    · simp only [wrongDPEvents, dite_eq_right h1, dite_eq_left h2] at hact
      exact rightTakeStep.not_grant ⟨l - n, by omega⟩ j hact
    · simp only [wrongDPEvents, dite_eq_right h1, dite_eq_right h2] at hact
      exact leftPollStep.not_grant ⟨(l - 2 * n) % n, Nat.mod_lt _ hn0⟩ j hact
  refine ⟨hfair, hstate_n, hstate_ge (2 * n) (Nat.le_refl _), hstate_ge, ?_,
    htry, hcrit, hno_grant, ?_⟩
  · intro t ht i
    rw [hstate_ge t ht]
    exact deadlockState_all_enabled i
  · intro hprog
    obtain ⟨l, hl, hem⟩ := hprog (wrongDPRun n hn) hfair n htry hcrit
    exact hno_grant l hl hem

end DistributedAlgorithms.ResourceAllocation.WrongDP
