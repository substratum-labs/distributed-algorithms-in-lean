import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import DistributedAlgorithms.IOA.MMTGeneralTimed
import DistributedAlgorithms.IOA.TimedSimulation

/-! Formalization of Lynch, *Distributed Algorithms*, Example 23.3.3:
a receive-free one-shot countdown MMT automaton `A` and its single-timeout
MMT specification `B`, related by a forward `TimedSimulation` from `gen(A)`
to `gen(B)` yielding admissible timed trace inclusion and target timing
consequences. -/

namespace DistributedAlgorithms.IOA.TimedTimeoutSimulation

/-! ### Arithmetic Helpers -/

theorem succ_sub_one (n : Nat) : n + 1 - 1 = n := rfl

theorem natCast_mul_zero (x : Real) : ((0 : Nat) : Real) * x = 0 := by
  rw [Nat.cast_zero, zero_mul]

theorem natCast_mul_succ (n : Nat) (x : Real) :
    ((n + 1 : Nat) : Real) * x = (n : Real) * x + x := by
  rw [Nat.cast_succ, add_mul, one_mul]

theorem natCast_mul_nonneg (n : Nat) {x : Real} (hx : 0 ≤ x) :
    0 ≤ (n : Real) * x := by
  induction n with
  | zero =>
    rw [natCast_mul_zero]
  | succ n ih =>
    rw [natCast_mul_succ]
    linarith

theorem natCast_mul_le_mul (n : Nat) {x y : Real} (hxy : x ≤ y) :
    (n : Real) * x ≤ (n : Real) * y := by
  induction n with
  | zero =>
    rw [natCast_mul_zero, natCast_mul_zero]
  | succ n ih =>
    rw [natCast_mul_succ, natCast_mul_succ]
    linarith

/-! ### Shared Action Type, Status, and Parameters -/

/-- Shared action alphabet for the countdown implementation `A` and the
single-timeout specification `B`. -/
inductive Action where
  | decrement
  | timeout
  deriving DecidableEq, Repr

/-- Activity status shared by both automata. -/
inductive Status where
  | active
  | done
  deriving DecidableEq, Repr

/-- Parameters for Lynch Example 23.3.3: positive initial count `k`,
decrement task bounds `[lo, hi]` with `0 ≤ lo ≤ hi` and `0 < hi`,
and timeout grace bound `0 < grace`. -/
structure Params where
  k : Nat
  lo : Real
  hi : Real
  grace : Real
  k_pos : 0 < k
  lo_nonneg : 0 ≤ lo
  lo_le_hi : lo ≤ hi
  hi_pos : 0 < hi
  grace_pos : 0 < grace

/-! ### Source Countdown MMT Automaton `A` -/

/-- Base state of the countdown implementation `A`. -/
structure SourceState where
  count : Nat
  status : Status
  deriving DecidableEq, Repr

def sourceInit (p : Params) : SourceState :=
  ⟨p.k, .active⟩

def sourceRole : Action → IOA.Role
  | .decrement => .internal
  | .timeout => .output

inductive SourceTrans : SourceState → Action → SourceState → Prop where
  | decrement (n : Nat) :
      SourceTrans ⟨n + 1, .active⟩ .decrement ⟨n, .active⟩
  | timeout :
      SourceTrans ⟨0, .active⟩ .timeout ⟨0, .done⟩

theorem sourceTrans_cases {s s' : SourceState} {a : Action}
    (h : SourceTrans s a s') :
    (∃ n, a = .decrement ∧ s = ⟨n + 1, .active⟩ ∧ s' = ⟨n, .active⟩) ∨
    (a = .timeout ∧ s = ⟨0, .active⟩ ∧ s' = ⟨0, .done⟩) := by
  cases h with
  | decrement n => exact Or.inl ⟨n, rfl, rfl, rfl⟩
  | timeout => exact Or.inr ⟨rfl, rfl, rfl⟩

def sourceBase (p : Params) : IOA.Automaton SourceState Action where
  role := sourceRole
  initial := fun s => s = sourceInit p
  step := SourceTrans
  initialized := ⟨sourceInit p, rfl⟩
  step_labeled := by
    intro s a t hstep habs
    cases hstep <;> cases habs
  input_enabled := by
    intro s a hrole
    cases a <;> cases hrole

/-- Task index for internal `decrement` (bounds `[lo, hi]`). -/
def decTask : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩

/-- Task index for output `timeout` (bounds `[0, grace]`). -/
def timeoutTask : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩

theorem decTask_ne_timeoutTask : decTask ≠ timeoutTask := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  cases hv

theorem fin2_cases (c : Fin 2) : c = decTask ∨ c = timeoutTask := by
  cases c with
  | mk v hv =>
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      cases v' with
      | zero => exact Or.inr rfl
      | succ v'' =>
        exact False.elim
          (Nat.not_lt_zero v'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

def sourceTask : Action → Option (Fin 2)
  | .decrement => some decTask
  | .timeout => some timeoutTask

def sourceLower (p : Params) (c : Fin 2) : Real :=
  match c.val with
  | 0 => p.lo
  | _ => 0

def sourceUpper (p : Params) (c : Fin 2) : Option Real :=
  match c.val with
  | 0 => some p.hi
  | _ => some p.grace

/-- Two-task MMT automaton `A` implementing the receive-free one-shot countdown. -/
def sourceMMT (p : Params) : MMT.Automaton SourceState Action 2 where
  base := sourceBase p
  task := sourceTask
  task_local := by
    intro a
    cases a with
    | decrement =>
      constructor
      · intro _
        exact Or.inr rfl
      · intro _
        exact ⟨decTask, rfl⟩
    | timeout =>
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        exact ⟨timeoutTask, rfl⟩
  lower := sourceLower p
  upper := sourceUpper p
  lower_nonneg := by
    intro c
    cases fin2_cases c with
    | inl h =>
      rw [h]
      exact p.lo_nonneg
    | inr h =>
      rw [h]
      exact le_refl 0
  upper_pos := by
    intro c u hu
    cases fin2_cases c with
    | inl h =>
      rw [h] at hu
      injection hu with hu'
      rw [← hu']
      exact p.hi_pos
    | inr h =>
      rw [h] at hu
      injection hu with hu'
      rw [← hu']
      exact p.grace_pos
  lower_le_upper := by
    intro c u hu
    cases fin2_cases c with
    | inl h =>
      rw [h] at hu ⊢
      injection hu with hu'
      rw [← hu']
      exact p.lo_le_hi
    | inr h =>
      rw [h] at hu ⊢
      injection hu with hu'
      rw [← hu']
      exact le_of_lt p.grace_pos

theorem decTask_enabled_iff (p : Params) (s : SourceState) :
    MMT.taskEnabled (sourceMMT p) s decTask ↔ 0 < s.count ∧ s.status = .active := by
  constructor
  · intro ⟨a, s', htask, hstep⟩
    cases hstep with
    | decrement n => exact ⟨Nat.zero_lt_succ n, rfl⟩
    | timeout =>
      injection htask with h
      exact False.elim (decTask_ne_timeoutTask h.symm)
  · intro ⟨hpos, hst⟩
    cases s with
    | mk c st =>
      cases c with
      | zero => exact False.elim (Nat.not_lt_zero 0 hpos)
      | succ n =>
        cases hst
        exact ⟨.decrement, ⟨n, .active⟩, rfl, SourceTrans.decrement n⟩

theorem timeoutTask_enabled_iff (p : Params) (s : SourceState) :
    MMT.taskEnabled (sourceMMT p) s timeoutTask ↔ s.count = 0 ∧ s.status = .active := by
  constructor
  · intro ⟨a, s', htask, hstep⟩
    cases hstep with
    | decrement n =>
      injection htask with h
      exact False.elim (decTask_ne_timeoutTask h)
    | timeout => exact ⟨rfl, rfl⟩
  · intro ⟨hzero, hst⟩
    cases s with
    | mk c st =>
      cases hzero
      cases hst
      exact ⟨.timeout, ⟨0, .done⟩, rfl, SourceTrans.timeout⟩

/-! ### Target Single-Timeout MMT Specification `B` -/

abbrev TargetState := Status

def targetInit : TargetState := .active

def targetRole : Action → IOA.Role
  | .decrement => .absent
  | .timeout => .output

inductive TargetTrans : TargetState → Action → TargetState → Prop where
  | timeout : TargetTrans .active .timeout .done

theorem targetTrans_cases {s s' : TargetState} {a : Action}
    (h : TargetTrans s a s') :
    a = .timeout ∧ s = .active ∧ s' = .done := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

def targetBase : IOA.Automaton TargetState Action where
  role := targetRole
  initial := fun s => s = targetInit
  step := TargetTrans
  initialized := ⟨targetInit, rfl⟩
  step_labeled := by
    intro s a t hstep habs
    cases hstep
    cases habs
  input_enabled := by
    intro s a hrole
    cases a <;> cases hrole

/-- Unique task index of the single-timeout specification `B`. -/
def specTimeoutTask : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩

theorem fin1_eq (c : Fin 1) : c = specTimeoutTask := by
  cases c with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ v' =>
      exact False.elim (Nat.not_lt_zero v' (Nat.lt_of_succ_lt_succ hv))

def targetTask : Action → Option (Fin 1)
  | .decrement => none
  | .timeout => some specTimeoutTask

def targetLower (p : Params) (_ : Fin 1) : Real :=
  (p.k : Real) * p.lo

def targetUpper (p : Params) (_ : Fin 1) : Option Real :=
  some ((p.k : Real) * p.hi + p.grace)

/-- One-task MMT automaton `B` specifying a single timeout in `[k * lo, k * hi + grace]`. -/
def targetMMT (p : Params) : MMT.Automaton TargetState Action 1 where
  base := targetBase
  task := targetTask
  task_local := by
    intro a
    cases a with
    | decrement =>
      constructor
      · intro ⟨_, hc⟩
        cases hc
      · intro h
        cases h with
        | inl ho => cases ho
        | inr hi => cases hi
    | timeout =>
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        exact ⟨specTimeoutTask, rfl⟩
  lower := targetLower p
  upper := targetUpper p
  lower_nonneg := by
    intro _
    exact natCast_mul_nonneg p.k p.lo_nonneg
  upper_pos := by
    intro _ u hu
    injection hu with hu'
    rw [← hu']
    have hhi : 0 ≤ (p.k : Real) * p.hi := natCast_mul_nonneg p.k (le_of_lt p.hi_pos)
    linarith [p.grace_pos]
  lower_le_upper := by
    intro _ u hu
    injection hu with hu'
    rw [← hu']
    have hmul : (p.k : Real) * p.lo ≤ (p.k : Real) * p.hi :=
      natCast_mul_le_mul p.k p.lo_le_hi
    change (p.k : Real) * p.lo ≤ (p.k : Real) * p.hi + p.grace
    linarith [p.grace_pos]

theorem specTimeoutTask_enabled_iff (p : Params) (s : TargetState) :
    MMT.taskEnabled (targetMMT p) s specTimeoutTask ↔ s = .active := by
  constructor
  · intro ⟨_, _, _, hstep⟩
    cases hstep
    rfl
  · intro hact
    rw [hact]
    exact ⟨.timeout, .done, rfl, TargetTrans.timeout⟩

/-! ### Translated General Timed Automata `gen(A)` and `gen(B)` -/

abbrev SourceClockState := MMTGeneralTimed.ClockState SourceState 2
abbrev TargetClockState := MMTGeneralTimed.ClockState TargetState 1

/-- General timed automaton `gen(A)` obtained via `MMTGeneralTimed.toGeneralTimed`. -/
abbrev sourceGTA (p : Params) : GeneralTimed.Automaton SourceClockState Action :=
  MMTGeneralTimed.toGeneralTimed (sourceMMT p)

/-- General timed automaton `gen(B)` obtained via `MMTGeneralTimed.toGeneralTimed`. -/
abbrev targetGTA (p : Params) : GeneralTimed.Automaton TargetClockState Action :=
  MMTGeneralTimed.toGeneralTimed (targetMMT p)

private theorem wellTimed_of_reachable {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) {s : MMTGeneralTimed.ClockState State n}
    (hr : TimedSimulation.Reachable (MMTGeneralTimed.toGeneralTimed M) s) :
    MMTGeneralTimed.WellTimed M s := by
  obtain ⟨_, _, hi, he⟩ := hr
  exact MMTGeneralTimed.finiteRun_wellTimed ⟨hi, he⟩

private theorem enabled_finite_last {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : MMTGeneralTimed.ClockState State n}
    (h : MMTGeneralTimed.WellTimed M s) (c : Fin n) {u : Real}
    (hen : MMT.taskEnabled M s.state c) (hupper : M.upper c = some u) :
    ∃ last, s.last c = some last := by
  rw [h.last_consistent c hen, hupper]
  exact ⟨_, rfl⟩

/-! ### Reachability Invariants of `gen(A)` and `gen(B)` -/

/-- Reachable invariant of `gen(A)`: positive count implies `active`. -/
def SourcePosActive (s : SourceClockState) : Prop :=
  0 < s.state.count → s.state.status = .active

theorem sourcePosActive_step (p : Params)
    {s s' : SourceClockState} {ev : GeneralTimed.Event Action}
    (hpa : SourcePosActive s)
    (hstep : GeneralTimed.Step (sourceGTA p) s ev s') :
    SourcePosActive s' := by
  cases ev with
  | act a =>
    have hdisc : MMTGeneralTimed.DiscreteStep (sourceMMT p) s a s' := hstep
    cases sourceTrans_cases hdisc.base_step with
    | inl hdec =>
      obtain ⟨_, _, _, hs'_st⟩ := hdec
      intro _
      rw [hs'_st]
    | inr hto =>
      obtain ⟨_, _, hs'_st⟩ := hto
      intro hpos
      rw [hs'_st] at hpos
      exact False.elim (Nat.not_lt_zero 0 hpos)
  | wait d =>
    have hdelay : MMTGeneralTimed.DelayStep (sourceMMT p) s d s' := hstep
    intro hpos
    rw [hdelay.state_eq] at hpos ⊢
    exact hpa hpos

theorem sourcePosActive_of_reachable (p : Params) {s : SourceClockState}
    (hr : TimedSimulation.Reachable (sourceGTA p) s) :
    SourcePosActive s := by
  obtain ⟨s₀, events, hinit, hex⟩ := hr
  have hpa₀ : SourcePosActive s₀ := by
    intro _
    rw [hinit.1]
    rfl
  clear hinit
  induction hex with
  | nil _ => exact hpa₀
  | cons hstep _ ih => exact ih (sourcePosActive_step p hpa₀ hstep)

theorem source_done_count_zero (p : Params) {s : SourceClockState}
    (hr : TimedSimulation.Reachable (sourceGTA p) s)
    (hdone : s.state.status = .done) :
    s.state.count = 0 := by
  cases hcnt : s.state.count with
  | zero => rfl
  | succ n =>
    have hact :=
      sourcePosActive_of_reachable p hr (by rw [hcnt]; exact Nat.zero_lt_succ n)
    rw [hdone] at hact
    cases hact

theorem source_active_pos_clocks (p : Params) {s : SourceClockState}
    (hr : TimedSimulation.Reachable (sourceGTA p) s)
    (hact : s.state.status = .active) (hpos : 0 < s.state.count) :
    (∃ u, s.last decTask = some u) ∧
    s.first timeoutTask = 0 ∧ s.last timeoutTask = none := by
  have hinv := wellTimed_of_reachable (sourceMMT p) hr
  have hen_dec : MMT.taskEnabled (sourceMMT p) s.state decTask :=
    (decTask_enabled_iff p s.state).mpr ⟨hpos, hact⟩
  have hdis_to : ¬ MMT.taskEnabled (sourceMMT p) s.state timeoutTask := by
    intro hen
    have hz := ((timeoutTask_enabled_iff p s.state).mp hen).1
    rw [hz] at hpos
    exact Nat.not_lt_zero 0 hpos
  obtain ⟨hf, hl⟩ := hinv.disabled_canon timeoutTask hdis_to
  exact ⟨enabled_finite_last hinv decTask (u := p.hi) hen_dec rfl, hf, hl⟩

theorem source_active_zero_clocks (p : Params) {s : SourceClockState}
    (hr : TimedSimulation.Reachable (sourceGTA p) s)
    (hact : s.state.status = .active) (hzero : s.state.count = 0) :
    (∃ u, s.last timeoutTask = some u) ∧
    s.first decTask = 0 ∧ s.last decTask = none := by
  have hinv := wellTimed_of_reachable (sourceMMT p) hr
  have hen_to : MMT.taskEnabled (sourceMMT p) s.state timeoutTask :=
    (timeoutTask_enabled_iff p s.state).mpr ⟨hzero, hact⟩
  have hdis_dec : ¬ MMT.taskEnabled (sourceMMT p) s.state decTask := by
    intro hen
    have hpos := ((decTask_enabled_iff p s.state).mp hen).1
    rw [hzero] at hpos
    exact Nat.not_lt_zero 0 hpos
  obtain ⟨hf, hl⟩ := hinv.disabled_canon decTask hdis_dec
  exact ⟨enabled_finite_last hinv timeoutTask (u := p.grace) hen_to rfl, hf, hl⟩

theorem source_done_clocks (p : Params) {s : SourceClockState}
    (hr : TimedSimulation.Reachable (sourceGTA p) s)
    (hdone : s.state.status = .done) :
    s.first decTask = 0 ∧ s.last decTask = none ∧
    s.first timeoutTask = 0 ∧ s.last timeoutTask = none := by
  have hinv := wellTimed_of_reachable (sourceMMT p) hr
  have hdis_dec : ¬ MMT.taskEnabled (sourceMMT p) s.state decTask := by
    intro hen
    have hact := ((decTask_enabled_iff p s.state).mp hen).2
    rw [hdone] at hact
    cases hact
  have hdis_to : ¬ MMT.taskEnabled (sourceMMT p) s.state timeoutTask := by
    intro hen
    have hact := ((timeoutTask_enabled_iff p s.state).mp hen).2
    rw [hdone] at hact
    cases hact
  obtain ⟨hf₁, hl₁⟩ := hinv.disabled_canon decTask hdis_dec
  obtain ⟨hf₂, hl₂⟩ := hinv.disabled_canon timeoutTask hdis_to
  exact ⟨hf₁, hl₁, hf₂, hl₂⟩

/-- Exact clock invariant of `gen(B)`: while `active`, the timeout task holds its
initial bounds `[k * lo, k * hi + grace]` and `now ≤ k * hi + grace`; once `done`,
the task clocks are canonical `(0, none)`. -/
structure TargetInv (p : Params) (t : TargetClockState) : Prop where
  now_nonneg : 0 ≤ t.now
  active_clocks :
    t.state = .active →
    t.first specTimeoutTask = (p.k : Real) * p.lo ∧
    t.last specTimeoutTask = some ((p.k : Real) * p.hi + p.grace) ∧
    t.now ≤ (p.k : Real) * p.hi + p.grace
  done_clocks :
    t.state = .done →
    t.first specTimeoutTask = 0 ∧
    t.last specTimeoutTask = none

theorem targetInv_init (p : Params) {t : TargetClockState}
    (hinit : (targetGTA p).initial t) :
    TargetInv p t where
  now_nonneg := by
    rw [hinit.2.1]
  active_clocks := by
    intro hact
    have hen : MMT.taskEnabled (targetMMT p) t.state specTimeoutTask :=
      (specTimeoutTask_enabled_iff p t.state).mpr hact
    obtain ⟨hf, hl⟩ := hinit.2.2.1 specTimeoutTask hen
    have hhi : 0 ≤ (p.k : Real) * p.hi := natCast_mul_nonneg p.k (le_of_lt p.hi_pos)
    refine ⟨hf, hl, ?_⟩
    linarith [hinit.2.1, p.grace_pos]
  done_clocks := by
    intro hdone
    have hact : t.state = .active := hinit.1
    rw [hact] at hdone
    cases hdone

theorem targetInv_step (p : Params)
    {t t' : TargetClockState} {ev : GeneralTimed.Event Action}
    (hinv : TargetInv p t)
    (hstep : GeneralTimed.Step (targetGTA p) t ev t') :
    TargetInv p t' := by
  cases ev with
  | act a =>
    have hdisc : MMTGeneralTimed.DiscreteStep (targetMMT p) t a t' := hstep
    obtain ⟨_, _, hdone'⟩ := targetTrans_cases hdisc.base_step
    refine
      { now_nonneg := by
          rw [hdisc.now_eq]
          exact hinv.now_nonneg
        active_clocks := by
          intro hact'
          rw [hdone'] at hact'
          cases hact'
        done_clocks := by
          intro _
          have hdis' : ¬ MMT.taskEnabled (targetMMT p) t'.state specTimeoutTask := by
            intro hen'
            have hact' := (specTimeoutTask_enabled_iff p t'.state).mp hen'
            rw [hdone'] at hact'
            cases hact'
          exact hdisc.cancel specTimeoutTask hdis' }
  | wait d =>
    have hdelay : MMTGeneralTimed.DelayStep (targetMMT p) t d t' := hstep
    refine
      { now_nonneg := by linarith [hinv.now_nonneg, hdelay.pos, hdelay.now_eq]
        active_clocks := by
          intro hact'
          rw [hdelay.state_eq] at hact'
          obtain ⟨hf, hl, _⟩ := hinv.active_clocks hact'
          have hlg := hdelay.last_guard specTimeoutTask _ hl
          refine ⟨?_, ?_, ?_⟩
          · rw [hdelay.first_eq]
            exact hf
          · rw [hdelay.last_eq]
            exact hl
          · linarith [hdelay.now_eq]
        done_clocks := by
          intro hdone'
          rw [hdelay.state_eq] at hdone'
          rw [hdelay.first_eq, hdelay.last_eq]
          exact hinv.done_clocks hdone' }

theorem targetInv_of_reachable (p : Params) {t : TargetClockState}
    (hr : TimedSimulation.Reachable (targetGTA p) t) :
    TargetInv p t := by
  obtain ⟨t₀, events, hinit, hex⟩ := hr
  have hinv₀ := targetInv_init p hinit
  clear hinit
  induction hex with
  | nil _ => exact hinv₀
  | cons hstep _ ih => exact ih (targetInv_step p hinv₀ hstep)

/-! ### Forward Timed Simulation from `gen(A)` to `gen(B)` -/

/-- Forward simulation relation from `gen(A)` to `gen(B)` (Lynch Example 23.3.3):
current times and statuses agree; while active with positive count, the target
timeout window encloses the remaining `count - 1` decrements plus grace; while
active with zero count, the target timeout window encloses the source timeout window. -/
structure SimRel (p : Params) (s : SourceClockState) (t : TargetClockState) : Prop where
  now_eq : t.now = s.now
  status_eq : t.state = s.state.status
  active_pos :
    s.state.status = .active → 0 < s.state.count →
    t.first specTimeoutTask ≤
      s.first decTask + ((s.state.count - 1 : Nat) : Real) * p.lo ∧
    ∀ uA uB, s.last decTask = some uA → t.last specTimeoutTask = some uB →
      uA + ((s.state.count - 1 : Nat) : Real) * p.hi + p.grace ≤ uB
  active_zero :
    s.state.status = .active → s.state.count = 0 →
    t.first specTimeoutTask ≤ s.first timeoutTask ∧
    ∀ uA uB, s.last timeoutTask = some uA → t.last specTimeoutTask = some uB →
      uA ≤ uB

/-- Forward `TimedSimulation` from `gen(A)` to `gen(B)`, matching `decrement` by
stuttering and `timeout` / time passage by singleton steps. -/
def timeoutSimulation (p : Params) : TimedSimulation (sourceGTA p) (targetGTA p) where
  rel := SimRel p
  input_iff := by
    intro a
    cases a with
    | decrement => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | timeout => exact Iff.rfl
  output_iff := by
    intro a
    cases a with
    | decrement => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | timeout => exact Iff.rfl
  init := by
    intro s hs
    let t : TargetClockState := MMTGeneralTimed.mkInitial (targetMMT p) targetInit
    have ht : (targetGTA p).initial t :=
      MMTGeneralTimed.initialState_mkInitial (targetMMT p) rfl
    refine ⟨t, ht, ?_⟩
    have hs_st : s.state = ⟨p.k, .active⟩ := hs.1
    have hs_now : s.now = 0 := hs.2.1
    have ht_st : t.state = .active := ht.1
    have ht_now : t.now = 0 := ht.2.1
    have hen_dec : MMT.taskEnabled (sourceMMT p) s.state decTask := by
      apply (decTask_enabled_iff p s.state).mpr
      rw [hs_st]
      exact ⟨p.k_pos, rfl⟩
    obtain ⟨hs_fdec, hs_ldec⟩ := hs.2.2.1 decTask hen_dec
    have hen_spec : MMT.taskEnabled (targetMMT p) t.state specTimeoutTask :=
      (specTimeoutTask_enabled_iff p t.state).mpr ht_st
    obtain ⟨ht_fspec, ht_lspec⟩ := ht.2.2.1 specTimeoutTask hen_spec
    obtain ⟨m, hm⟩ : ∃ m, p.k = m + 1 := by
      cases hk : p.k with
      | zero =>
        have hpos := p.k_pos
        rw [hk] at hpos
        exact False.elim (Nat.not_lt_zero 0 hpos)
      | succ m => exact ⟨m, rfl⟩
    refine
      { now_eq := by rw [ht_now, hs_now]
        status_eq := by rw [ht_st, hs_st]
        active_pos := by
          intro _ _
          have hcnt : s.state.count = m + 1 := by
            rw [hs_st]
            exact hm
          constructor
          · rw [ht_fspec, hs_fdec, hcnt, succ_sub_one]
            change (p.k : Real) * p.lo ≤ p.lo + (m : Real) * p.lo
            rw [hm, natCast_mul_succ]
            linarith
          · intro uA uB huA huB
            rw [hs_ldec] at huA
            rw [ht_lspec] at huB
            change some p.hi = some uA at huA
            change some ((p.k : Real) * p.hi + p.grace) = some uB at huB
            injection huA with huA'
            injection huB with huB'
            rw [hcnt, succ_sub_one, ← huA', ← huB', hm, natCast_mul_succ]
            linarith
        active_zero := by
          intro _ hzero
          rw [hs_st] at hzero
          change p.k = 0 at hzero
          have hpos := p.k_pos
          rw [hzero] at hpos
          exact False.elim (Nat.not_lt_zero 0 hpos) }
  step := by
    intro s s' t e hrs hrt hrel hstep
    cases e with
    | act a =>
      have hdisc : MMTGeneralTimed.DiscreteStep (sourceMMT p) s a s' := hstep
      cases sourceTrans_cases hdisc.base_step with
      | inl hdec =>
        obtain ⟨n, ha, hs_st, hs'_st⟩ := hdec
        cases ha
        refine ⟨[], t, GeneralTimed.Execution.nil t, ?_, rfl⟩
        have hs_act : s.state.status = .active := by rw [hs_st]
        have hs_cnt : s.state.count = n + 1 := by rw [hs_st]
        have hs_pos : 0 < s.state.count := by
          rw [hs_cnt]
          exact Nat.zero_lt_succ n
        have hs'_act : s'.state.status = .active := by rw [hs'_st]
        have hs'_cnt : s'.state.count = n := by rw [hs'_st]
        obtain ⟨hf_before, hl_before⟩ := hrel.active_pos hs_act hs_pos
        rw [hs_cnt, succ_sub_one] at hf_before hl_before
        have hdec_first : s.first decTask ≤ s.now := hdisc.first_guard decTask rfl
        obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_pos_clocks p hrs hs_act hs_pos
        have hdec_last : s.now ≤ uA := hdisc.last_guard decTask uA huA
        refine
          { now_eq := by
              rw [hdisc.now_eq]
              exact hrel.now_eq
            status_eq := by
              rw [hs'_act, ← hs_act]
              exact hrel.status_eq
            active_pos := by
              intro _ hpos'
              cases n with
              | zero =>
                rw [hs'_cnt] at hpos'
                exact False.elim (Nat.not_lt_zero 0 hpos')
              | succ m =>
                have hen'_dec : MMT.taskEnabled (sourceMMT p) s'.state decTask :=
                  (decTask_enabled_iff p s'.state).mpr ⟨hpos', hs'_act⟩
                obtain ⟨hf', hl'⟩ := hdisc.reset decTask hen'_dec (Or.inr rfl)
                change s'.first decTask = s.now + p.lo at hf'
                change s'.last decTask = some (s.now + p.hi) at hl'
                rw [hs'_cnt, succ_sub_one]
                constructor
                · rw [natCast_mul_succ] at hf_before
                  linarith
                · intro uA' uB huA' huB
                  rw [hl'] at huA'
                  injection huA' with huA'_eq
                  have hle := hl_before uA uB huA huB
                  rw [natCast_mul_succ] at hle
                  linarith
            active_zero := by
              intro _ hzero'
              cases n with
              | succ m =>
                rw [hs'_cnt] at hzero'
                cases hzero'
              | zero =>
                have hen'_to : MMT.taskEnabled (sourceMMT p) s'.state timeoutTask :=
                  (timeoutTask_enabled_iff p s'.state).mpr ⟨hzero', hs'_act⟩
                have hdis_to : ¬ MMT.taskEnabled (sourceMMT p) s.state timeoutTask := by
                  intro hen
                  have hz := ((timeoutTask_enabled_iff p s.state).mp hen).1
                  rw [hs_cnt] at hz
                  cases hz
                obtain ⟨hf', hl'⟩ := hdisc.reset timeoutTask hen'_to (Or.inl hdis_to)
                change s'.first timeoutTask = s.now + 0 at hf'
                change s'.last timeoutTask = some (s.now + p.grace) at hl'
                constructor
                · rw [natCast_mul_zero] at hf_before
                  linarith
                · intro uA' uB huA' huB
                  rw [hl'] at huA'
                  injection huA' with huA'_eq
                  have hle := hl_before uA uB huA huB
                  rw [natCast_mul_zero] at hle
                  linarith }
      | inr hto =>
        obtain ⟨ha, hs_st, hs'_st⟩ := hto
        cases ha
        have hs_act : s.state.status = .active := by rw [hs_st]
        have hs_zero : s.state.count = 0 := by rw [hs_st]
        have hs'_done : s'.state.status = .done := by rw [hs'_st]
        have ht_act : t.state = .active := hrel.status_eq.trans hs_act
        obtain ⟨hf_le, hl_le⟩ := hrel.active_zero hs_act hs_zero
        have hs_first : s.first timeoutTask ≤ s.now := hdisc.first_guard timeoutTask rfl
        obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_zero_clocks p hrs hs_act hs_zero
        have hs_last : s.now ≤ uA := hdisc.last_guard timeoutTask uA huA
        let t' : TargetClockState :=
          { state := .done, now := t.now, first := fun _ => 0, last := fun _ => none }
        have htstep : MMTGeneralTimed.DiscreteStep (targetMMT p) t .timeout t' :=
          { base_step := by
              rw [ht_act]
              exact TargetTrans.timeout
            now_eq := rfl
            first_guard := by
              intro c _
              rw [fin1_eq c]
              linarith [hf_le, hs_first, hrel.now_eq]
            last_guard := by
              intro c uB huB
              rw [fin1_eq c] at huB
              have hle := hl_le uA uB huA huB
              linarith [hs_last, hle, hrel.now_eq]
            reset := by
              intro c hen' _
              rw [fin1_eq c] at hen'
              have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
              cases hact
            preserve := by
              intro c _ hen' _
              rw [fin1_eq c] at hen'
              have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
              cases hact
            cancel := by
              intro _ _
              exact ⟨rfl, rfl⟩ }
        refine ⟨[.act .timeout], t', MMTGeneralTimed.gtaExecution_single htstep, ?_, rfl⟩
        exact
          { now_eq := by
              change t.now = s'.now
              rw [hdisc.now_eq]
              exact hrel.now_eq
            status_eq := by
              change Status.done = s'.state.status
              rw [hs'_done]
            active_pos := by
              intro hact _
              rw [hs'_done] at hact
              cases hact
            active_zero := by
              intro hact _
              rw [hs'_done] at hact
              cases hact }
    | wait d =>
      have hdelay : MMTGeneralTimed.DelayStep (sourceMMT p) s d s' := hstep
      let t' : TargetClockState :=
        { state := t.state, now := t.now + d, first := t.first, last := t.last }
      have htstep : MMTGeneralTimed.DelayStep (targetMMT p) t d t' :=
        { pos := hdelay.pos
          state_eq := rfl
          now_eq := rfl
          first_eq := rfl
          last_eq := rfl
          last_guard := by
            intro c uB huB
            rw [fin1_eq c] at huB
            cases htst : t.state with
            | done =>
              have hinvT := wellTimed_of_reachable (targetMMT p) hrt
              have hdisT : ¬ MMT.taskEnabled (targetMMT p) t.state specTimeoutTask := by
                intro hen
                have hact := (specTimeoutTask_enabled_iff p t.state).mp hen
                rw [htst] at hact
                cases hact
              have hnone := (hinvT.disabled_canon specTimeoutTask hdisT).2
              rw [hnone] at huB
              cases huB
            | active =>
              have hs_act : s.state.status = .active := hrel.status_eq.symm.trans htst
              cases hcnt : s.state.count with
              | zero =>
                obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_zero_clocks p hrs hs_act hcnt
                have hlg := hdelay.last_guard timeoutTask uA huA
                have hle := (hrel.active_zero hs_act hcnt).2 uA uB huA huB
                linarith [hrel.now_eq]
              | succ m =>
                have hs_pos : 0 < s.state.count := by
                  rw [hcnt]
                  exact Nat.zero_lt_succ m
                obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_pos_clocks p hrs hs_act hs_pos
                have hlg := hdelay.last_guard decTask uA huA
                have hle := (hrel.active_pos hs_act hs_pos).2 uA uB huA huB
                have hmul : 0 ≤ ((s.state.count - 1 : Nat) : Real) * p.hi :=
                  natCast_mul_nonneg (s.state.count - 1) (le_of_lt p.hi_pos)
                linarith [hrel.now_eq, p.grace_pos] }
      refine ⟨[.wait d], t', MMTGeneralTimed.gtaExecution_single htstep, ?_, rfl⟩
      exact
        { now_eq := by
            change t.now + d = s'.now
            linarith [hrel.now_eq, hdelay.now_eq]
          status_eq := by
            change t.state = s'.state.status
            rw [hdelay.state_eq]
            exact hrel.status_eq
          active_pos := by
            intro hact hpos
            rw [hdelay.state_eq] at hact hpos ⊢
            change t.first specTimeoutTask ≤
                s'.first decTask + ((s.state.count - 1 : Nat) : Real) * p.lo ∧
              ∀ uA uB, s'.last decTask = some uA → t.last specTimeoutTask = some uB →
                uA + ((s.state.count - 1 : Nat) : Real) * p.hi + p.grace ≤ uB
            rw [hdelay.first_eq, hdelay.last_eq]
            exact hrel.active_pos hact hpos
          active_zero := by
            intro hact hzero
            rw [hdelay.state_eq] at hact hzero
            change t.first specTimeoutTask ≤ s'.first timeoutTask ∧
              ∀ uA uB, s'.last timeoutTask = some uA → t.last specTimeoutTask = some uB →
                uA ≤ uB
            rw [hdelay.first_eq, hdelay.last_eq]
            exact hrel.active_zero hact hzero }

/-! ### Admissible Trace Inclusion and Finite Observation Inclusion -/

/-- Every admissible timed trace of `gen(A)` is an admissible timed trace of `gen(B)`. -/
theorem source_admissibleTrace_subset_target (p : Params)
    (β : GeneralTimedAdmissible.UnitTimedTrace Action)
    (h : GeneralTimedAdmissible.HasAdmissibleTrace (sourceGTA p) β) :
    GeneralTimedAdmissible.HasAdmissibleTrace (targetGTA p) β :=
  TimedSimulation.admissibleTrace (timeoutSimulation p) h

/-- Every finite run of `gen(A)` has the same timed observation as some finite run of `gen(B)`. -/
theorem source_finiteRun_observe_subset_target (p : Params)
    {s₀ s : SourceClockState} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (sourceGTA p) s₀ events s) :
    ∃ t₀ events' t,
      GeneralTimed.FiniteRun (targetGTA p) t₀ events' t ∧
      GeneralTimed.observe (targetGTA p).role 0 events' =
        GeneralTimed.observe (sourceGTA p).role 0 events :=
  TimedSimulation.finiteTrace (timeoutSimulation p) hrun

/-! ### Timing Consequences on `gen(B)` and `gen(A)` -/

/-- Every state along an infinite run is reachable. -/
theorem infiniteRun_reachable {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (i : Nat) :
    TimedSimulation.Reachable A (r.state i) := by
  induction i with
  | zero => exact ⟨r.state 0, [], r.initial, GeneralTimed.Execution.nil (r.state 0)⟩
  | succ i ih => exact ih.step (r.step i)

/-- Once `gen(B)` reaches `done`, it remains `done` and emits no further visible actions. -/
theorem target_done_exec (p : Params)
    {t t' : TargetClockState} {events : List (GeneralTimed.Event Action)}
    (hdone : t.state = .done)
    (hex : GeneralTimed.Execution (targetGTA p) t events t') :
    t'.state = .done ∧
    (GeneralTimed.observe (targetGTA p).role t.now events).1 = [] := by
  induction hex with
  | nil _ => exact ⟨hdone, rfl⟩
  | @cons t₁ t₂ t₃ ev rest hstep _ ih =>
    cases ev with
    | act a =>
      obtain ⟨_, hact, _⟩ := targetTrans_cases hstep.base_step
      rw [hdone] at hact
      cases hact
    | wait d =>
      have hdone₂ : t₂.state = .done := hstep.state_eq.trans hdone
      obtain ⟨hdone₃, hobs⟩ := ih hdone₂
      refine ⟨hdone₃, ?_⟩
      change (GeneralTimed.observe (targetGTA p).role (t₁.now + d) rest).1 = []
      rw [← hstep.now_eq]
      exact hobs

/-- Classification of any execution fragment of `gen(B)` starting from a state satisfying
`TargetInv p`. -/
theorem target_exec_observe (p : Params)
    {t t' : TargetClockState} {events : List (GeneralTimed.Event Action)}
    (hinv : TargetInv p t)
    (hex : GeneralTimed.Execution (targetGTA p) t events t') :
    (t'.state = .active ∧ (GeneralTimed.observe (targetGTA p).role t.now events).1 = []) ∨
    (t.state = .done ∧ t'.state = .done ∧
      (GeneralTimed.observe (targetGTA p).role t.now events).1 = []) ∨
    (t.state = .active ∧ t'.state = .done ∧
      ∃ τ, (GeneralTimed.observe (targetGTA p).role t.now events).1 = [(.timeout, τ)] ∧
        (p.k : Real) * p.lo ≤ τ ∧ τ ≤ (p.k : Real) * p.hi + p.grace) := by
  induction hex with
  | nil s =>
    cases hst : s.state with
    | active => exact Or.inl ⟨rfl, rfl⟩
    | done => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | @cons t₁ t₂ t₃ ev rest hstep hrest ih =>
    cases ev with
    | act a =>
      obtain ⟨ha, hact₁, hdone₂⟩ := targetTrans_cases hstep.base_step
      cases ha
      obtain ⟨hf₁, hl₁, _⟩ := hinv.active_clocks hact₁
      have hlo : (p.k : Real) * p.lo ≤ t₁.now := by
        have hfg := hstep.first_guard specTimeoutTask rfl
        linarith
      have hhi : t₁.now ≤ (p.k : Real) * p.hi + p.grace :=
        hstep.last_guard specTimeoutTask _ hl₁
      obtain ⟨hdone₃, hobs_rest⟩ := target_done_exec p hdone₂ hrest
      refine Or.inr (Or.inr ⟨hact₁, hdone₃, t₁.now, ?_, hlo, hhi⟩)
      change (Action.timeout, t₁.now) ::
          (GeneralTimed.observe (targetGTA p).role t₁.now rest).1 =
        [(Action.timeout, t₁.now)]
      rw [← hstep.now_eq, hobs_rest]
    | wait d =>
      have hinv₂ := targetInv_step p hinv hstep
      have hst_eq : t₂.state = t₁.state := hstep.state_eq
      have hobs_eq :
          (GeneralTimed.observe (targetGTA p).role t₁.now (.wait d :: rest)).1 =
            (GeneralTimed.observe (targetGTA p).role t₂.now rest).1 := by
        change (GeneralTimed.observe (targetGTA p).role (t₁.now + d) rest).1 = _
        rw [← hstep.now_eq]
      rw [hobs_eq]
      cases ih hinv₂ with
      | inl h => exact Or.inl h
      | inr h =>
        cases h with
        | inl h =>
          rw [hst_eq] at h
          exact Or.inr (Or.inl h)
        | inr h =>
          rw [hst_eq] at h
          exact Or.inr (Or.inr h)

/-- Every finite run of `gen(B)` either remains `active` with no visible actions,
or ends `done` with a single `timeout` within the closed window `[k * lo, k * hi + grace]`. -/
theorem target_finiteRun_classify (p : Params)
    {t₀ t : TargetClockState} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (targetGTA p) t₀ events t) :
    (t.state = .active ∧ (GeneralTimed.observe (targetGTA p).role 0 events).1 = []) ∨
    (t.state = .done ∧
      ∃ τ, (GeneralTimed.observe (targetGTA p).role 0 events).1 = [(.timeout, τ)] ∧
        (p.k : Real) * p.lo ≤ τ ∧ τ ≤ (p.k : Real) * p.hi + p.grace) := by
  obtain ⟨hinit, hex⟩ := hrun
  have hinv₀ := targetInv_init p hinit
  have hnow₀ : t₀.now = 0 := hinit.2.1
  have hst₀ : t₀.state = .active := hinit.1
  have hcl := target_exec_observe p hinv₀ hex
  rw [hnow₀] at hcl
  cases hcl with
  | inl h => exact Or.inl h
  | inr h =>
    cases h with
    | inl hdone =>
      rw [hst₀] at hdone
      cases hdone.1
    | inr hto => exact Or.inr ⟨hto.2.1, hto.2.2⟩

/-- In any finite run of `gen(B)`, every observed action is `timeout` within
`[k * lo, k * hi + grace]` and at most one timeout occurs. -/
theorem target_finiteRun_timeout_window_unique (p : Params)
    {t₀ t : TargetClockState} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (targetGTA p) t₀ events t) :
    (∀ e ∈ (GeneralTimed.observe (targetGTA p).role 0 events).1,
      e.1 = .timeout ∧ (p.k : Real) * p.lo ≤ e.2 ∧ e.2 ≤ (p.k : Real) * p.hi + p.grace) ∧
    (GeneralTimed.observe (targetGTA p).role 0 events).1.length ≤ 1 := by
  cases target_finiteRun_classify p hrun with
  | inl h =>
    rw [h.2]
    refine ⟨?_, Nat.zero_le 1⟩
    intro e hmem
    cases hmem
  | inr h =>
    obtain ⟨_, τ, hobs, hlo, hhi⟩ := h
    rw [hobs]
    refine ⟨?_, Nat.le_refl 1⟩
    intro e hmem
    cases hmem with
    | head => exact ⟨rfl, hlo, hhi⟩
    | tail _ htail => cases htail

/-- By simulation, every finite run of `gen(A)` observes either no visible actions
or a single `timeout` within the closed window `[k * lo, k * hi + grace]`. -/
theorem source_finiteRun_classify (p : Params)
    {s₀ s : SourceClockState} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (sourceGTA p) s₀ events s) :
    (GeneralTimed.observe (sourceGTA p).role 0 events).1 = [] ∨
    (∃ τ, (GeneralTimed.observe (sourceGTA p).role 0 events).1 = [(.timeout, τ)] ∧
      (p.k : Real) * p.lo ≤ τ ∧ τ ≤ (p.k : Real) * p.hi + p.grace) := by
  obtain ⟨t₀, events', t, hrunB, hobs⟩ := source_finiteRun_observe_subset_target p hrun
  have hcl := target_finiteRun_classify p hrunB
  rw [hobs] at hcl
  cases hcl with
  | inl h => exact Or.inl h.2
  | inr h => exact Or.inr h.2

/-- A countdown run that advances beyond the upper bound has already emitted its
unique timeout. This also applies to finite prefixes of time-divergent runs. -/
theorem source_timeout_of_elapsed_gt (p : Params)
    {s₀ s : SourceClockState} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (sourceGTA p) s₀ events s)
    (hpassed : (p.k : Real) * p.hi + p.grace <
      (GeneralTimed.observe (sourceGTA p).role 0 events).2) :
    ∃ τ, (GeneralTimed.observe (sourceGTA p).role 0 events).1 = [(.timeout, τ)] ∧
      (p.k : Real) * p.lo ≤ τ ∧ τ ≤ (p.k : Real) * p.hi + p.grace := by
  obtain ⟨t₀, matching, t, htarget, hobs⟩ :=
    source_finiteRun_observe_subset_target p hrun
  rcases target_finiteRun_classify p htarget with hactive | hdone
  · have hinv := targetInv_of_reachable p ⟨t₀, matching, htarget⟩
    have hcap := (hinv.active_clocks hactive.1).2.2
    have hnow := MMTGeneralTimed.gtaExecution_now_eq_finalTime htarget.2
    have hinit : t₀.now = 0 := htarget.1.2.1
    rw [hinit] at hnow
    rw [← hobs, MMTGeneralTimed.observe_eq_timedTrace] at hpassed
    change (p.k : Real) * p.hi + p.grace <
      MMTGeneralTimed.finalTime 0 matching at hpassed
    linarith
  · rw [← hobs]
    exact hdone.2

/-- Tightness of the target window: every `τ ∈ [k * lo, k * hi + grace]` is realized
as the timeout timestamp of a finite run of `gen(B)`. -/
theorem target_timeout_window_achievable (p : Params) {τ : Real}
    (hlo : (p.k : Real) * p.lo ≤ τ) (hhi : τ ≤ (p.k : Real) * p.hi + p.grace) :
    ∃ t₀ events t,
      GeneralTimed.FiniteRun (targetGTA p) t₀ events t ∧
      GeneralTimed.observe (targetGTA p).role 0 events = ([(.timeout, τ)], τ) := by
  let t₀ : TargetClockState := MMTGeneralTimed.mkInitial (targetMMT p) targetInit
  have hinit : (targetGTA p).initial t₀ :=
    MMTGeneralTimed.initialState_mkInitial (targetMMT p) rfl
  have hen₀ : MMT.taskEnabled (targetMMT p) t₀.state specTimeoutTask :=
    (specTimeoutTask_enabled_iff p t₀.state).mpr hinit.1
  obtain ⟨hf₀, hl₀⟩ := hinit.2.2.1 specTimeoutTask hen₀
  have hτ_nonneg : 0 ≤ τ := by
    have hklo : 0 ≤ (p.k : Real) * p.lo := natCast_mul_nonneg p.k p.lo_nonneg
    linarith
  cases Classical.em (0 < τ) with
  | inr hnotpos =>
    have hzero : τ = 0 := by linarith
    let t₁ : TargetClockState :=
      { state := .done, now := 0, first := fun _ => 0, last := fun _ => none }
    have hdisc : MMTGeneralTimed.DiscreteStep (targetMMT p) t₀ .timeout t₁ :=
      { base_step := TargetTrans.timeout
        now_eq := rfl
        first_guard := by
          intro c _
          rw [fin1_eq c, hf₀]
          change (p.k : Real) * p.lo ≤ (0 : Real)
          linarith
        last_guard := by
          intro c u hu
          rw [fin1_eq c, hl₀] at hu
          injection hu with hu'
          rw [← hu']
          change (0 : Real) ≤ (p.k : Real) * p.hi + p.grace
          linarith
        reset := by
          intro c hen' _
          rw [fin1_eq c] at hen'
          have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
          cases hact
        preserve := by
          intro c _ hen' _
          rw [fin1_eq c] at hen'
          have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
          cases hact
        cancel := by
          intro _ _
          exact ⟨rfl, rfl⟩ }
    refine ⟨t₀, [.act .timeout], t₁, ⟨hinit, MMTGeneralTimed.gtaExecution_single hdisc⟩, ?_⟩
    rw [hzero]
    rfl
  | inl hpos =>
    let t₁ : TargetClockState :=
      { state := .active, now := 0 + τ, first := t₀.first, last := t₀.last }
    let t₂ : TargetClockState :=
      { state := .done, now := 0 + τ, first := fun _ => 0, last := fun _ => none }
    have hdelay : MMTGeneralTimed.DelayStep (targetMMT p) t₀ τ t₁ :=
      { pos := hpos
        state_eq := rfl
        now_eq := rfl
        first_eq := rfl
        last_eq := rfl
        last_guard := by
          intro c u hu
          rw [fin1_eq c, hl₀] at hu
          injection hu with hu'
          rw [← hu']
          change (0 : Real) + τ ≤ (p.k : Real) * p.hi + p.grace
          linarith }
    have hdisc : MMTGeneralTimed.DiscreteStep (targetMMT p) t₁ .timeout t₂ :=
      { base_step := TargetTrans.timeout
        now_eq := rfl
        first_guard := by
          intro c _
          rw [fin1_eq c]
          change t₀.first specTimeoutTask ≤ 0 + τ
          rw [hf₀]
          change (p.k : Real) * p.lo ≤ 0 + τ
          linarith
        last_guard := by
          intro c u hu
          rw [fin1_eq c] at hu
          change t₀.last specTimeoutTask = some u at hu
          rw [hl₀] at hu
          injection hu with hu'
          rw [← hu']
          change (0 : Real) + τ ≤ (p.k : Real) * p.hi + p.grace
          linarith
        reset := by
          intro c hen' _
          rw [fin1_eq c] at hen'
          have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
          cases hact
        preserve := by
          intro c _ hen' _
          rw [fin1_eq c] at hen'
          have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
          cases hact
        cancel := by
          intro _ _
          exact ⟨rfl, rfl⟩ }
    refine ⟨t₀, [.wait τ, .act .timeout], t₂,
      ⟨hinit, GeneralTimed.Execution.cons hdelay (MMTGeneralTimed.gtaExecution_single hdisc)⟩, ?_⟩
    change ([(Action.timeout, 0 + τ)], 0 + τ) = ([(Action.timeout, τ)], τ)
    have h0 : (0 : Real) + τ = τ := by linarith
    rw [h0]

theorem target_infiniteRun_done_add (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p)) (i d : Nat)
    (hdone : (r.state i).state = .done) :
    (r.state (i + d)).state = .done := by
  induction d with
  | zero => exact hdone
  | succ d ih =>
    have hstep := r.step (i + d)
    cases hev : r.event (i + d) with
    | act a =>
      rw [hev] at hstep
      obtain ⟨_, hact, _⟩ := targetTrans_cases hstep.base_step
      rw [ih] at hact
      cases hact
    | wait _ =>
      rw [hev] at hstep
      exact hstep.state_eq.trans ih

theorem target_infiniteRun_done_mono (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p)) {i j : Nat}
    (hij : i ≤ j) (hdone : (r.state i).state = .done) :
    (r.state j).state = .done := by
  have heq : i + (j - i) = j := Nat.add_sub_of_le hij
  rw [← heq]
  exact target_infiniteRun_done_add p r i (j - i) hdone

/-- Every visible observation of an infinite run of `gen(B)` is `timeout` within
the closed window `[k * lo, k * hi + grace]`, transitioning from `active` to `done`. -/
theorem target_infiniteRun_observation_window (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p)) {i : Nat} {a : Action} {τ : Real}
    (hobs : r.observation i = some (a, τ)) :
    a = .timeout ∧
    (p.k : Real) * p.lo ≤ τ ∧
    τ ≤ (p.k : Real) * p.hi + p.grace ∧
    (r.state i).state = .active ∧
    (r.state (i + 1)).state = .done := by
  have hstep := r.step i
  cases hev : r.event i with
  | wait d =>
    unfold GeneralTimed.InfiniteRun.observation at hobs
    rw [hev] at hobs
    cases hobs
  | act act =>
    rw [hev] at hstep
    obtain ⟨hact_eq, hst_act, hst_done⟩ := targetTrans_cases hstep.base_step
    cases hact_eq
    unfold GeneralTimed.InfiniteRun.observation at hobs
    rw [hev] at hobs
    change some (Action.timeout, GeneralTimed.elapsed r.event i) = some (a, τ) at hobs
    injection hobs with hpair
    have ha : a = .timeout := (congrArg Prod.fst hpair).symm
    have hτ : τ = GeneralTimed.elapsed r.event i := (congrArg Prod.snd hpair).symm
    have hinv := targetInv_of_reachable p (infiniteRun_reachable r i)
    obtain ⟨hf, hl, _⟩ := hinv.active_clocks hst_act
    have hnow_eq := MMTGeneralTimed.infiniteRun_now_eq_elapsed r i
    have hfg := hstep.first_guard specTimeoutTask rfl
    have hlg := hstep.last_guard specTimeoutTask _ hl
    refine ⟨ha, ?_, ?_, hst_act, hst_done⟩
    · linarith
    · linarith

/-- Any infinite run of `gen(B)` has at most one visible observation. -/
theorem target_infiniteRun_observation_unique (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p)) {i j : Nat}
    {e₁ e₂ : Action × Real}
    (h₁ : r.observation i = some e₁)
    (h₂ : r.observation j = some e₂) :
    i = j ∧ e₁ = e₂ := by
  cases e₁ with
  | mk a₁ τ₁ =>
    cases e₂ with
    | mk a₂ τ₂ =>
      obtain ⟨_, _, _, hact₁, hdone₁⟩ := target_infiniteRun_observation_window p r h₁
      obtain ⟨_, _, _, hact₂, hdone₂⟩ := target_infiniteRun_observation_window p r h₂
      have hij : i = j := by
        cases Nat.lt_or_ge i j with
        | inl hlt =>
          have hdone_j :=
            target_infiniteRun_done_mono p r (Nat.succ_le_of_lt hlt) hdone₁
          rw [hact₂] at hdone_j
          cases hdone_j
        | inr hge =>
          cases Nat.lt_or_ge j i with
          | inl hgt =>
            have hdone_i :=
              target_infiniteRun_done_mono p r (Nat.succ_le_of_lt hgt) hdone₂
            rw [hact₁] at hdone_i
            cases hdone_i
          | inr hle => exact Nat.le_antisymm hle hge
      rw [hij] at h₁
      have heq : (a₁, τ₁) = (a₂, τ₂) := by
        have h' : some (a₁, τ₁) = some (a₂, τ₂) := h₁.symm.trans h₂
        injection h'
      exact ⟨hij, heq⟩

/-- While `gen(B)` stays `active`, all elapsed time is capped by `k * hi + grace`. -/
theorem target_active_elapsed_le (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p)) (i : Nat)
    (hact : (r.state i).state = .active) :
    GeneralTimed.elapsed r.event i ≤ (p.k : Real) * p.hi + p.grace := by
  have hinv := targetInv_of_reachable p (infiniteRun_reachable r i)
  have hnow := MMTGeneralTimed.infiniteRun_now_eq_elapsed r i
  have hle := (hinv.active_clocks hact).2.2
  linarith

/-- Positive timing consequence: every admissible infinite run of `gen(B)` must
emit `timeout`, uniquely, within the closed window `[k * lo, k * hi + grace]`. -/
theorem target_admissible_must_timeout (p : Params)
    (r : GeneralTimed.InfiniteRun (targetGTA p))
    (hadm : r.Admissible) :
    ∃ i τ,
      r.observation i = some (.timeout, τ) ∧
      (p.k : Real) * p.lo ≤ τ ∧
      τ ≤ (p.k : Real) * p.hi + p.grace ∧
      ∀ j e, r.observation j = some e → j = i ∧ e = (.timeout, τ) := by
  have hex : ∃ i, (r.state i).state = .done := by
    apply Classical.byContradiction
    intro hno
    have hall_act : ∀ i, (r.state i).state = .active := by
      intro i
      cases hst : (r.state i).state with
      | active => rfl
      | done => exact False.elim (hno ⟨i, hst⟩)
    obtain ⟨i, hi⟩ := hadm ((p.k : Real) * p.hi + p.grace)
    have hcap := target_active_elapsed_le p r i (hall_act i)
    linarith
  have hex_step : ∃ i, (r.state i).state = .active ∧ (r.state (i + 1)).state = .done := by
    obtain ⟨n, hn⟩ := hex
    induction n with
    | zero =>
      have hinit : (r.state 0).state = .active := r.initial.1
      rw [hinit] at hn
      cases hn
    | succ n ih =>
      cases hst : (r.state n).state with
      | active => exact ⟨n, hst, hn⟩
      | done => exact ih hst
  obtain ⟨i, hact, hdone⟩ := hex_step
  have hstep := r.step i
  cases hev : r.event i with
  | wait d =>
    rw [hev] at hstep
    have hbad : (r.state (i + 1)).state = .active := hstep.state_eq.trans hact
    rw [hdone] at hbad
    cases hbad
  | act a =>
    rw [hev] at hstep
    obtain ⟨ha, _, _⟩ := targetTrans_cases hstep.base_step
    cases ha
    have hobs : r.observation i = some (.timeout, GeneralTimed.elapsed r.event i) := by
      unfold GeneralTimed.InfiniteRun.observation
      rw [hev]
      rfl
    obtain ⟨_, hlo, hhi, _, _⟩ := target_infiniteRun_observation_window p r hobs
    refine ⟨i, GeneralTimed.elapsed r.event i, hobs, hlo, hhi, ?_⟩
    intro j e hj
    exact target_infiniteRun_observation_unique p r hj hobs

end DistributedAlgorithms.IOA.TimedTimeoutSimulation
