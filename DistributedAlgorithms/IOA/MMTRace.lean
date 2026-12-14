import Mathlib.Basic.Real.Basic
import DistributedAlgorithms.IOA.MMT

/-! The Race MMT automaton and its exact-once bounded report proof, following
Lynch, *Distributed Algorithms*, §23.1. -/
namespace DistributedAlgorithms.IOA.MMTRace

open DistributedAlgorithms.IOA.MMT

/-- Timing parameters for the Race MMT automaton:
main task bounds `[l1, l2]` with `0 < l1 ≤ l2`, and set task bounds `[0, a]` with `0 < a`. -/
structure Params where
  l1 : Real
  l2 : Real
  a : Real
  l1_pos : 0 < l1
  l1_le_l2 : l1 ≤ l2
  a_pos : 0 < a

/-- Deadline by which `report` must occur: `a + l2 + (l2 / l1) * a`. -/
noncomputable def reportDeadline (p : Params) : Real :=
  p.a + p.l2 + (p.l2 / p.l1) * p.a

/-- State of the Race automaton. -/
structure State where
  count : Nat
  flag : Bool
  reported : Bool
  deriving DecidableEq, Repr

/-- Canonical initial state: `count = 0`, `flag = false`, `reported = false`. -/
def initState : State where
  count := 0
  flag := false
  reported := false

/-- Actions of the input-free Race automaton. -/
inductive Action where
  | increment
  | decrement
  | set
  | report
  deriving DecidableEq, Repr

/-- Action roles: `increment`, `decrement`, `set` are internal; `report` is output. -/
def actionRole : Action → IOA.Role
  | .increment => .internal
  | .decrement => .internal
  | .set       => .internal
  | .report    => .output

/-- Base transition relation of the Race automaton. -/
inductive RaceStep : State → Action → State → Prop where
  | increment (s : State) (hf : s.flag = false) :
      RaceStep s .increment { s with count := s.count + 1 }
  | decrement (s : State) (hf : s.flag = true) (hc : 0 < s.count) :
      RaceStep s .decrement { s with count := s.count - 1 }
  | set (s : State) (hf : s.flag = false) :
      RaceStep s .set { s with flag := true }
  | report (s : State) (hf : s.flag = true) (hc : s.count = 0) (hr : s.reported = false) :
      RaceStep s .report { s with reported := true }

/-- Input-free base I/O automaton for Race. -/
def raceBase : IOA.Automaton State Action where
  role := actionRole
  initial := fun s => s = initState
  step := RaceStep
  initialized := ⟨initState, rfl⟩
  step_labeled := fun {_ a _} _ h => by
    cases a <;> cases h
  input_enabled := fun _ a h => by
    cases a <;> cases h

/-- Task 0: the single main task owning `increment`, `decrement`, and `report`. -/
def mainTask : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩

/-- Task 1: the interrupt task owning `set`. -/
def setTask : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

theorem mainTask_ne_setTask : mainTask ≠ setTask := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  cases hv

theorem setTask_ne_mainTask : setTask ≠ mainTask :=
  fun h => mainTask_ne_setTask h.symm

theorem some_mainTask_ne_setTask : (some mainTask : Option (Fin 2)) ≠ some setTask := by
  intro h
  injection h with h'
  exact mainTask_ne_setTask h'

theorem some_setTask_ne_mainTask : (some setTask : Option (Fin 2)) ≠ some mainTask := by
  intro h
  injection h with h'
  exact setTask_ne_mainTask h'

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P mainTask) (h1 : P setTask) (c : Fin 2) : P c := by
  cases c with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v' =>
      cases v' with
      | zero => exact h1
      | succ v'' =>
        exact False.elim
          (Nat.not_lt_zero v'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

private theorem real_le_of_lt {x y : Real} (h : x < y) : x ≤ y := by
  cases le_total x y with
  | inl hle => exact hle
  | inr hge => exact False.elim (lt_irrefl x (lt_of_lt_of_le h hge))

/-- Task assignment for Race actions. -/
def actionTask : Action → Option (Fin 2)
  | .increment => some mainTask
  | .decrement => some mainTask
  | .report    => some mainTask
  | .set       => some setTask

/-- Task lower bounds: `l1` for `mainTask`, `0` for `setTask`. -/
def taskLower (p : Params) (c : Fin 2) : Real :=
  match c.val with
  | 0 => p.l1
  | _ => 0

/-- Task upper bounds: `some l2` for `mainTask`, `some a` for `setTask`. -/
def taskUpper (p : Params) (c : Fin 2) : Option Real :=
  match c.val with
  | 0 => some p.l2
  | _ => some p.a

/-- The Race MMT automaton with two tasks: `mainTask` (`[l1, l2]`) and `setTask` (`[0, a]`). -/
def raceAutomaton (p : Params) : MMT.Automaton State Action 2 where
  base := raceBase
  task := actionTask
  task_local := fun a => by
    cases a with
    | increment => exact ⟨fun _ => Or.inr rfl, fun _ => ⟨mainTask, rfl⟩⟩
    | decrement => exact ⟨fun _ => Or.inr rfl, fun _ => ⟨mainTask, rfl⟩⟩
    | set       => exact ⟨fun _ => Or.inr rfl, fun _ => ⟨setTask, rfl⟩⟩
    | report    => exact ⟨fun _ => Or.inl rfl, fun _ => ⟨mainTask, rfl⟩⟩
  lower := taskLower p
  upper := taskUpper p
  lower_nonneg := fun c =>
    fin2_cases (P := fun c => 0 ≤ taskLower p c)
      (real_le_of_lt p.l1_pos)
      (le_refl 0)
      c
  upper_pos := fun c =>
    fin2_cases (P := fun c => ∀ u, taskUpper p c = some u → 0 < u)
      (fun u hu => by
        injection hu with h
        rw [← h]
        exact lt_of_lt_of_le p.l1_pos p.l1_le_l2)
      (fun u hu => by
        injection hu with h
        rw [← h]
        exact p.a_pos)
      c
  lower_le_upper := fun c =>
    fin2_cases (P := fun c => ∀ u, taskUpper p c = some u → taskLower p c ≤ u)
      (fun u hu => by
        injection hu with h
        rw [← h]
        exact p.l1_le_l2)
      (fun u hu => by
        injection hu with h
        rw [← h]
        exact real_le_of_lt p.a_pos)
      c

/-! ### Report event filtering and trace equivalence -/

/-- Subsequence of visible report events in a finite timed action list. -/
def reportEvents (es : List (TimedAction Action)) : List (TimedAction Action) :=
  es.filter (fun e => decide (e.action = .report))

/-- Number of report events in a finite timed action list. -/
def reportCount (es : List (TimedAction Action)) : Nat :=
  (reportEvents es).length

private theorem reportEvents_nil : reportEvents [] = [] := rfl

private theorem reportEvents_cons_report (e : TimedAction Action) (es : List (TimedAction Action))
    (h : e.action = .report) :
    reportEvents (e :: es) = e :: reportEvents es := by
  simp [reportEvents, h]

private theorem reportEvents_cons_ne_report (e : TimedAction Action) (es : List (TimedAction Action))
    (h : e.action ≠ .report) :
    reportEvents (e :: es) = reportEvents es := by
  simp [reportEvents, h]

theorem reportEvents_eq_timedTrace (p : Params) (es : List (TimedAction Action)) :
    reportEvents es = timedTrace (raceAutomaton p) es := by
  unfold reportEvents timedTrace
  congr 1
  funext e
  cases e with
  | mk action time => cases action <;> rfl

private theorem mem_reportEvents_of_mem {e : TimedAction Action} {es : List (TimedAction Action)}
    (hmem : e ∈ es) (hrep : e.action = .report) : e ∈ reportEvents es := by
  simp [reportEvents, hmem, hrep]

private theorem mem_of_mem_reportEvents {e : TimedAction Action} {es : List (TimedAction Action)}
    (hmem : e ∈ reportEvents es) : e ∈ es ∧ e.action = .report := by
  simpa [reportEvents] using hmem

/-! ### Transition inversion, enablement, and clock preservation lemmas -/

theorem RaceStep.inv_increment {s s' : State} (h : RaceStep s .increment s') :
    s.flag = false ∧ s' = { s with count := s.count + 1 } := by
  cases h with
  | increment hf => exact ⟨hf, rfl⟩

theorem RaceStep.inv_decrement {s s' : State} (h : RaceStep s .decrement s') :
    s.flag = true ∧ 0 < s.count ∧ s' = { s with count := s.count - 1 } := by
  cases h with
  | decrement hf hc => exact ⟨hf, hc, rfl⟩

theorem RaceStep.inv_set {s s' : State} (h : RaceStep s .set s') :
    s.flag = false ∧ s' = { s with flag := true } := by
  cases h with
  | set hf => exact ⟨hf, rfl⟩

theorem RaceStep.inv_report {s s' : State} (h : RaceStep s .report s') :
    s.flag = true ∧ s.count = 0 ∧ s.reported = false ∧ s' = { s with reported := true } := by
  cases h with
  | report hf hc hr => exact ⟨hf, hc, hr, rfl⟩

theorem taskEnabled_main_of_flag_false (p : Params) {s : State} (hf : s.flag = false) :
    taskEnabled (raceAutomaton p) s mainTask :=
  ⟨.increment, { s with count := s.count + 1 }, rfl, RaceStep.increment s hf⟩

theorem taskEnabled_set_of_flag_false (p : Params) {s : State} (hf : s.flag = false) :
    taskEnabled (raceAutomaton p) s setTask :=
  ⟨.set, { s with flag := true }, rfl, RaceStep.set s hf⟩

theorem taskEnabled_main_of_flag_true_not_reported (p : Params) {s : State}
    (hf : s.flag = true) (hr : s.reported = false) :
    taskEnabled (raceAutomaton p) s mainTask := by
  cases hc : s.count with
  | zero =>
    exact ⟨.report, { s with reported := true }, rfl, RaceStep.report s hf hc hr⟩
  | succ k =>
    have hpos : 0 < s.count := by
      rw [hc]
      exact Nat.zero_lt_succ k
    exact ⟨.decrement, { s with count := s.count - 1 }, rfl, RaceStep.decrement s hf hpos⟩

theorem no_step_of_reported {s s' : State} {a : Action}
    (h : RaceStep s a s') (hf : s.flag = true) (hc : s.count = 0) (hr : s.reported = true) :
    False := by
  cases h with
  | increment hf' =>
    rw [hf] at hf'
    cases hf'
  | decrement _ hc' =>
    rw [hc] at hc'
    exact Nat.not_lt_zero 0 hc'
  | set hf' =>
    rw [hf] at hf'
    cases hf'
  | report _ _ hr' =>
    rw [hr] at hr'
    cases hr'

/-- Any state with no enabled finite-deadline task has already set `flag`, drained
`count` to `0`, and executed `report`. -/
theorem not_hasEnabledFiniteTask_implies_terminal (p : Params) {s : State}
    (h : ¬ HasEnabledFiniteTask (raceAutomaton p) s) :
    s.flag = true ∧ s.count = 0 ∧ s.reported = true := by
  cases hf : s.flag with
  | false =>
    exact False.elim (h ⟨mainTask, p.l2, taskEnabled_main_of_flag_false p hf, rfl⟩)
  | true =>
    cases hr : s.reported with
    | false =>
      exact False.elim
        (h ⟨mainTask, p.l2, taskEnabled_main_of_flag_true_not_reported p hf hr, rfl⟩)
    | true =>
      cases hc : s.count with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ k =>
        have hpos : 0 < s.count := by
          rw [hc]
          exact Nat.zero_lt_succ k
        have hen : taskEnabled (raceAutomaton p) s mainTask :=
          ⟨.decrement, { s with count := s.count - 1 }, rfl, RaceStep.decrement s hf hpos⟩
        exact False.elim (h ⟨mainTask, p.l2, hen, rfl⟩)

/-- Executing `set` preserves the episode start clock of `mainTask`. -/
theorem step_set_preserves_main_start (p : Params)
    {cfg cfg' : Config State 2} {e : TimedAction Action}
    (hstep : Step (raceAutomaton p) cfg e cfg')
    (hact : e.action = .set)
    (hnotrep : cfg.state.reported = false) :
    cfg'.start mainTask = cfg.start mainTask := by
  have hinv_set := RaceStep.inv_set (by rw [← hact]; exact hstep.base_step)
  have hf : cfg.state.flag = false := hinv_set.1
  have hs' : cfg'.state = { cfg.state with flag := true } := hinv_set.2
  have hf' : cfg'.state.flag = true := by rw [hs']
  have hnotrep' : cfg'.state.reported = false := by rw [hs']; exact hnotrep
  have hen : taskEnabled (raceAutomaton p) cfg.state mainTask :=
    taskEnabled_main_of_flag_false p hf
  have hen' : taskEnabled (raceAutomaton p) cfg'.state mainTask :=
    taskEnabled_main_of_flag_true_not_reported p hf' hnotrep'
  have hne : (raceAutomaton p).task e.action ≠ some mainTask := by
    change actionTask e.action ≠ some mainTask
    rw [hact]
    exact some_setTask_ne_mainTask
  exact hstep.start_preserved hen hen' hne

/-! ### Repeated addition and real-arithmetic helpers -/

/-- Repeated addition `n * x` on `Real`. -/
def natMul : Nat → Real → Real
  | 0, _ => 0
  | n + 1, x => natMul n x + x

private theorem natMul_nonneg (n : Nat) {x : Real} (hx : 0 ≤ x) : 0 ≤ natMul n x := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold natMul
    have h := add_le_add ih hx
    rw [add_zero] at h
    exact h

private theorem natMul_swap (n : Nat) (x y : Real) :
    natMul n x * y = natMul n y * x := by
  induction n with
  | zero =>
    unfold natMul
    rw [zero_mul, zero_mul]
  | succ k ih =>
    unfold natMul
    rw [add_mul, add_mul, ih, mul_comm x y]

private theorem natMul_l2_le (p : Params) (n : Nat) (h : natMul n p.l1 ≤ p.a) :
    natMul n p.l2 ≤ (p.l2 / p.l1) * p.a := by
  have hl2_pos : 0 < p.l2 := lt_of_lt_of_le p.l1_pos p.l1_le_l2
  have hl2_nn : 0 ≤ p.l2 := real_le_of_lt hl2_pos
  have h1 : natMul n p.l1 * p.l2 ≤ p.a * p.l2 :=
    mul_le_mul_of_nonneg_right h hl2_nn
  have h2 : natMul n p.l2 * p.l1 ≤ p.a * p.l2 := by
    rw [natMul_swap n p.l2 p.l1]
    exact h1
  have hl1_ne : p.l1 ≠ 0 := by
    intro h0
    have hl1 := p.l1_pos
    rw [h0] at hl1
    exact lt_irrefl 0 hl1
  apply not_lt.mp
  intro hlt
  have hlt1 : ((p.l2 / p.l1) * p.a) * p.l1 < natMul n p.l2 * p.l1 :=
    mul_lt_mul_of_pos_right hlt p.l1_pos
  have hcancel : ((p.l2 / p.l1) * p.a) * p.l1 = p.a * p.l2 := by
    rw [mul_assoc, mul_comm p.a p.l1, ← mul_assoc, div_mul_cancel₀ p.l2 hl1_ne, mul_comm]
  rw [hcancel] at hlt1
  exact lt_irrefl _ (lt_of_lt_of_le hlt1 h2)

private theorem deadline_eq (p : Params) :
    (p.a + (p.l2 / p.l1) * p.a) + p.l2 = reportDeadline p := by
  unfold reportDeadline
  rw [add_assoc, add_comm ((p.l2 / p.l1) * p.a) p.l2, ← add_assoc]

private theorem a_le_deadline (p : Params) : p.a ≤ reportDeadline p := by
  have hl2_nn : 0 ≤ p.l2 := real_le_of_lt (lt_of_lt_of_le p.l1_pos p.l1_le_l2)
  have hdiv_nn : 0 ≤ (p.l2 / p.l1) * p.a :=
    natMul_l2_le p 0 (real_le_of_lt p.a_pos)
  have h1 : p.a ≤ p.a + p.l2 := by
    have h0 := add_le_add (le_refl p.a) hl2_nn
    rw [add_zero] at h0
    exact h0
  have h2 : p.a + p.l2 ≤ p.a + p.l2 + (p.l2 / p.l1) * p.a := by
    have h0 := add_le_add (le_refl (p.a + p.l2)) hdiv_nn
    rw [add_zero] at h0
    exact h0
  exact le_trans h1 h2

private theorem zero_le_deadline (p : Params) : 0 ≤ reportDeadline p :=
  le_trans (real_le_of_lt p.a_pos) (a_le_deadline p)

/-! ### Prefix invariant and step preservation -/

/-- Inductive prefix invariant for timed configurations of the Race automaton. -/
structure PrefixInv (p : Params) (cfg : Config State 2) : Prop where
  time_nonneg : 0 ≤ cfg.time
  time_le_deadline : cfg.time ≤ reportDeadline p
  start_le_time : ∀ c, taskEnabled (raceAutomaton p) cfg.state c → cfg.start c ≤ cfg.time
  reported_imp : cfg.state.reported = true → cfg.state.flag = true ∧ cfg.state.count = 0
  before_set_count : cfg.state.flag = false → natMul cfg.state.count p.l1 ≤ cfg.start mainTask
  before_set_origin : cfg.state.flag = false → cfg.start setTask = 0
  after_set_bound : cfg.state.flag = true → cfg.state.reported = false →
    cfg.start mainTask + natMul cfg.state.count p.l2 ≤ p.a + (p.l2 / p.l1) * p.a

theorem initial_prefixInv (p : Params) {cfg : Config State 2}
    (hinit : Initial (raceAutomaton p) cfg) :
    PrefixInv p cfg := by
  have hs : cfg.state = initState := hinit.1
  have hf : cfg.state.flag = false := by rw [hs]; rfl
  have hc : cfg.state.count = 0 := by rw [hs]; rfl
  refine
    { time_nonneg := by rw [hinit.2.1]
      time_le_deadline := by rw [hinit.2.1]; exact zero_le_deadline p
      start_le_time := initial_start_le_time hinit
      reported_imp := fun hrep => by
        rw [hs] at hrep
        cases hrep
      before_set_count := fun _ => by
        have hstart : cfg.start mainTask = 0 :=
          hinit.2.2 mainTask (taskEnabled_main_of_flag_false p hf)
        rw [hc, hstart]
        exact le_refl 0
      before_set_origin := fun _ =>
        hinit.2.2 setTask (taskEnabled_set_of_flag_false p hf)
      after_set_bound := fun hflag => by
        rw [hs] at hflag
        cases hflag }

theorem step_report_time_le_deadline (p : Params)
    {cfg cfg' : Config State 2} {e : TimedAction Action}
    (hinv : PrefixInv p cfg)
    (hstep : Step (raceAutomaton p) cfg e cfg')
    (hact : e.action = .report) :
    e.time ≤ reportDeadline p := by
  have hinv_rep := RaceStep.inv_report (by rw [← hact]; exact hstep.base_step)
  have hf : cfg.state.flag = true := hinv_rep.1
  have hc : cfg.state.count = 0 := hinv_rep.2.1
  have hr : cfg.state.reported = false := hinv_rep.2.2.1
  have htask : (raceAutomaton p).task e.action = some mainTask := by
    change actionTask e.action = some mainTask
    rw [hact]
    rfl
  have hub : e.time ≤ cfg.start mainTask + p.l2 :=
    hstep.upper_bound_self htask rfl
  have hab : cfg.start mainTask + natMul cfg.state.count p.l2 ≤ p.a + (p.l2 / p.l1) * p.a :=
    hinv.after_set_bound hf hr
  rw [hc] at hab
  have hstart : cfg.start mainTask ≤ p.a + (p.l2 / p.l1) * p.a := by
    unfold natMul at hab
    rw [add_zero] at hab
    exact hab
  have h1 : cfg.start mainTask + p.l2 ≤ (p.a + (p.l2 / p.l1) * p.a) + p.l2 :=
    add_le_add hstart (le_refl p.l2)
  rw [deadline_eq p] at h1
  exact le_trans hub h1

theorem step_prefixInv (p : Params)
    {cfg cfg' : Config State 2} {e : TimedAction Action}
    (hinv : PrefixInv p cfg)
    (hstep : Step (raceAutomaton p) cfg e cfg') :
    PrefixInv p cfg' := by
  have htime_nn : 0 ≤ cfg'.time := le_trans hinv.time_nonneg hstep.time_le
  have hstart_le : ∀ c, taskEnabled (raceAutomaton p) cfg'.state c → cfg'.start c ≤ cfg'.time :=
    hstep.start_le_time hinv.start_le_time
  cases hact : e.action with
  | increment =>
    have hinv_inc := RaceStep.inv_increment (by rw [← hact]; exact hstep.base_step)
    have hf : cfg.state.flag = false := hinv_inc.1
    have hs' : cfg'.state = { cfg.state with count := cfg.state.count + 1 } := hinv_inc.2
    have hf' : cfg'.state.flag = false := by rw [hs']; exact hf
    have hcnt' : cfg'.state.count = cfg.state.count + 1 := by rw [hs']
    have htask : (raceAutomaton p).task e.action = some mainTask := by
      change actionTask e.action = some mainTask
      rw [hact]
      rfl
    have hub_set : e.time ≤ cfg.start setTask + p.a :=
      hstep.upper_bound setTask p.a (taskEnabled_set_of_flag_false p hf) rfl
    have hset0 : cfg.start setTask = 0 := hinv.before_set_origin hf
    have he_le_a : e.time ≤ p.a := by
      rw [hset0, zero_add] at hub_set
      exact hub_set
    have htime_dl : cfg'.time ≤ reportDeadline p := by
      rw [hstep.time_eq]
      exact le_trans he_le_a (a_le_deadline p)
    refine
      { time_nonneg := htime_nn
        time_le_deadline := htime_dl
        start_le_time := hstart_le
        reported_imp := fun hrep' => by
          have hrep : cfg.state.reported = true := by
            rw [hs'] at hrep'
            exact hrep'
          have hf1 := (hinv.reported_imp hrep).1
          rw [hf] at hf1
          cases hf1
        before_set_count := fun _ => by
          have hstart' : cfg'.start mainTask = e.time :=
            hstep.start_after_self htask (taskEnabled_main_of_flag_false p hf')
          have hlb : cfg.start mainTask + p.l1 ≤ e.time :=
            hstep.lower_bound mainTask htask
          have hprev : natMul cfg.state.count p.l1 ≤ cfg.start mainTask :=
            hinv.before_set_count hf
          rw [hcnt', hstart']
          exact le_trans (add_le_add hprev (le_refl p.l1)) hlb
        before_set_origin := fun _ => by
          have hne : (raceAutomaton p).task e.action ≠ some setTask := by
            rw [htask]
            exact some_mainTask_ne_setTask
          have hpres : cfg'.start setTask = cfg.start setTask :=
            hstep.start_preserved
              (taskEnabled_set_of_flag_false p hf)
              (taskEnabled_set_of_flag_false p hf')
              hne
          rw [hpres, hset0]
        after_set_bound := fun hflag' => by
          rw [hf'] at hflag'
          cases hflag' }
  | set =>
    have hinv_set := RaceStep.inv_set (by rw [← hact]; exact hstep.base_step)
    have hf : cfg.state.flag = false := hinv_set.1
    have hs' : cfg'.state = { cfg.state with flag := true } := hinv_set.2
    have hf' : cfg'.state.flag = true := by rw [hs']
    have hcnt' : cfg'.state.count = cfg.state.count := by rw [hs']
    have hnotrep : cfg.state.reported = false := by
      cases hrep : cfg.state.reported with
      | false => rfl
      | true =>
        have hf1 := (hinv.reported_imp hrep).1
        rw [hf] at hf1
        cases hf1
    have htask : (raceAutomaton p).task e.action = some setTask := by
      change actionTask e.action = some setTask
      rw [hact]
      rfl
    have hub_set : e.time ≤ cfg.start setTask + p.a :=
      hstep.upper_bound_self htask rfl
    have hset0 : cfg.start setTask = 0 := hinv.before_set_origin hf
    have he_le_a : e.time ≤ p.a := by
      rw [hset0, zero_add] at hub_set
      exact hub_set
    have htime_dl : cfg'.time ≤ reportDeadline p := by
      rw [hstep.time_eq]
      exact le_trans he_le_a (a_le_deadline p)
    refine
      { time_nonneg := htime_nn
        time_le_deadline := htime_dl
        start_le_time := hstart_le
        reported_imp := fun hrep' => by
          have hrep : cfg.state.reported = true := by
            rw [hs'] at hrep'
            exact hrep'
          rw [hnotrep] at hrep
          cases hrep
        before_set_count := fun hflag' => by
          rw [hf'] at hflag'
          cases hflag'
        before_set_origin := fun hflag' => by
          rw [hf'] at hflag'
          cases hflag'
        after_set_bound := fun _ _ => by
          have hpres : cfg'.start mainTask = cfg.start mainTask :=
            step_set_preserves_main_start p hstep hact hnotrep
          have hstart_le_t : cfg.start mainTask ≤ cfg.time :=
            hinv.start_le_time mainTask (taskEnabled_main_of_flag_false p hf)
          have hstart_le_a : cfg.start mainTask ≤ p.a :=
            le_trans (le_trans hstart_le_t hstep.time_ge) he_le_a
          have hcnt_le_a : natMul cfg.state.count p.l1 ≤ p.a :=
            le_trans (hinv.before_set_count hf) hstart_le_a
          have hcnt_l2 : natMul cfg.state.count p.l2 ≤ (p.l2 / p.l1) * p.a :=
            natMul_l2_le p cfg.state.count hcnt_le_a
          rw [hpres, hcnt']
          exact add_le_add hstart_le_a hcnt_l2 }
  | decrement =>
    have hinv_dec := RaceStep.inv_decrement (by rw [← hact]; exact hstep.base_step)
    have hf : cfg.state.flag = true := hinv_dec.1
    have hc : 0 < cfg.state.count := hinv_dec.2.1
    have hs' : cfg'.state = { cfg.state with count := cfg.state.count - 1 } := hinv_dec.2.2
    have hf' : cfg'.state.flag = true := by rw [hs']; exact hf
    have hnotrep : cfg.state.reported = false := by
      cases hrep : cfg.state.reported with
      | false => rfl
      | true =>
        have hc0 := (hinv.reported_imp hrep).2
        rw [hc0] at hc
        exact False.elim (Nat.not_lt_zero 0 hc)
    have hnotrep' : cfg'.state.reported = false := by rw [hs']; exact hnotrep
    have htask : (raceAutomaton p).task e.action = some mainTask := by
      change actionTask e.action = some mainTask
      rw [hact]
      rfl
    have hub : e.time ≤ cfg.start mainTask + p.l2 :=
      hstep.upper_bound_self htask rfl
    cases hcnt : cfg.state.count with
    | zero =>
      rw [hcnt] at hc
      exact False.elim (Nat.not_lt_zero 0 hc)
    | succ k =>
      have hcnt' : cfg'.state.count = k := by simp [hs', hcnt]
      have hab : cfg.start mainTask + natMul (k + 1) p.l2 ≤ p.a + (p.l2 / p.l1) * p.a := by
        have h0 := hinv.after_set_bound hf hnotrep
        rw [hcnt] at h0
        exact h0
      have hl2_nn : 0 ≤ p.l2 := real_le_of_lt (lt_of_lt_of_le p.l1_pos p.l1_le_l2)
      have hnn_k : 0 ≤ natMul k p.l2 := natMul_nonneg k hl2_nn
      have hle_sum : cfg.start mainTask + p.l2 ≤ cfg.start mainTask + natMul (k + 1) p.l2 := by
        have h0 : 0 + p.l2 ≤ natMul k p.l2 + p.l2 := add_le_add hnn_k (le_refl p.l2)
        rw [zero_add] at h0
        exact add_le_add (le_refl (cfg.start mainTask)) h0
      have he_le_ab : e.time ≤ p.a + (p.l2 / p.l1) * p.a :=
        le_trans hub (le_trans hle_sum hab)
      have htime_dl : cfg'.time ≤ reportDeadline p := by
        rw [hstep.time_eq]
        have hadd : p.a + (p.l2 / p.l1) * p.a ≤ (p.a + (p.l2 / p.l1) * p.a) + p.l2 := by
          have h0 := add_le_add (le_refl (p.a + (p.l2 / p.l1) * p.a)) hl2_nn
          rw [add_zero] at h0
          exact h0
        rw [deadline_eq p] at hadd
        exact le_trans he_le_ab hadd
      refine
        { time_nonneg := htime_nn
          time_le_deadline := htime_dl
          start_le_time := hstart_le
          reported_imp := fun hrep' => by
            rw [hnotrep'] at hrep'
            cases hrep'
          before_set_count := fun hflag' => by
            rw [hf'] at hflag'
            cases hflag'
          before_set_origin := fun hflag' => by
            rw [hf'] at hflag'
            cases hflag'
          after_set_bound := fun _ _ => by
            have hen' : taskEnabled (raceAutomaton p) cfg'.state mainTask :=
              taskEnabled_main_of_flag_true_not_reported p hf' hnotrep'
            have hstart' : cfg'.start mainTask = e.time :=
              hstep.start_after_self htask hen'
            have hstep_sum : e.time + natMul k p.l2 ≤
                (cfg.start mainTask + p.l2) + natMul k p.l2 :=
              add_le_add hub (le_refl (natMul k p.l2))
            have hrearr : (cfg.start mainTask + p.l2) + natMul k p.l2 =
                cfg.start mainTask + natMul (k + 1) p.l2 := by
              change _ = cfg.start mainTask + (natMul k p.l2 + p.l2)
              rw [add_assoc, add_comm p.l2 (natMul k p.l2)]
            rw [hstart', hcnt']
            rw [hrearr] at hstep_sum
            exact le_trans hstep_sum hab }
  | report =>
    have hinv_rep := RaceStep.inv_report (by rw [← hact]; exact hstep.base_step)
    have hf : cfg.state.flag = true := hinv_rep.1
    have hc : cfg.state.count = 0 := hinv_rep.2.1
    have hs' : cfg'.state = { cfg.state with reported := true } := hinv_rep.2.2.2
    have hf' : cfg'.state.flag = true := by rw [hs']; exact hf
    have hc' : cfg'.state.count = 0 := by rw [hs']; exact hc
    have hrep' : cfg'.state.reported = true := by rw [hs']
    have htime_dl : cfg'.time ≤ reportDeadline p := by
      rw [hstep.time_eq]
      exact step_report_time_le_deadline p hinv hstep hact
    refine
      { time_nonneg := htime_nn
        time_le_deadline := htime_dl
        start_le_time := hstart_le
        reported_imp := fun _ => ⟨hf', hc'⟩
        before_set_count := fun hflag' => by
          rw [hf'] at hflag'
          cases hflag'
        before_set_origin := fun hflag' => by
          rw [hf'] at hflag'
          cases hflag'
        after_set_bound := fun _ hnotrep' => by
          rw [hrep'] at hnotrep'
          cases hnotrep' }

/-! ### Execution induction and finite-run safety/timing results -/

theorem timedExecution_summary (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hexec : TimedExecution (raceAutomaton p) cfg es cfg') :
    PrefixInv p cfg →
      PrefixInv p cfg' ∧
      (cfg.state.reported = true → es = [] ∧ cfg' = cfg) ∧
      (cfg.state.reported = false → cfg'.state.reported = false → reportEvents es = []) ∧
      (cfg.state.reported = false → cfg'.state.reported = true →
        ∃ e, reportEvents es = [e] ∧ e.action = .report ∧ 0 ≤ e.time ∧ e.time ≤ reportDeadline p) := by
  induction hexec with
  | nil cfg =>
    intro hinv
    refine ⟨hinv, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, ?_⟩
    intro hfalse htrue
    rw [hfalse] at htrue
    cases htrue
  | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
    intro hinv
    have hinv₁ : PrefixInv p cfg₁ := step_prefixInv p hinv hstep
    have hih := ih hinv₁
    have hinv₂ : PrefixInv p cfg₂ := hih.1
    have ih_rep := hih.2.1
    have ih_ff := hih.2.2.1
    have ih_ft := hih.2.2.2
    refine ⟨hinv₂, ?_, ?_, ?_⟩
    · intro hrep
      have hfc := hinv.reported_imp hrep
      exact False.elim (no_step_of_reported hstep.base_step hfc.1 hfc.2 hrep)
    · intro hnotrep hnotrep₂
      cases hact : e.action with
      | increment =>
        have hinv_inc := RaceStep.inv_increment (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_inc.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ff hnotrep₁ hnotrep₂
      | decrement =>
        have hinv_dec := RaceStep.inv_decrement (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_dec.2.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ff hnotrep₁ hnotrep₂
      | set =>
        have hinv_set := RaceStep.inv_set (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_set.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ff hnotrep₁ hnotrep₂
      | report =>
        have hinv_rep := RaceStep.inv_report (by rw [← hact]; exact hstep.base_step)
        have hrep₁ : cfg₁.state.reported = true := by rw [hinv_rep.2.2.2]
        have hstop := ih_rep hrep₁
        rw [hstop.2] at hnotrep₂
        rw [hrep₁] at hnotrep₂
        cases hnotrep₂
    · intro hnotrep hrep₂
      cases hact : e.action with
      | increment =>
        have hinv_inc := RaceStep.inv_increment (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_inc.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ft hnotrep₁ hrep₂
      | decrement =>
        have hinv_dec := RaceStep.inv_decrement (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_dec.2.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ft hnotrep₁ hrep₂
      | set =>
        have hinv_set := RaceStep.inv_set (by rw [← hact]; exact hstep.base_step)
        have hnotrep₁ : cfg₁.state.reported = false := by
          rw [hinv_set.2]
          exact hnotrep
        have hne : e.action ≠ .report := by rw [hact]; intro h; cases h
        rw [reportEvents_cons_ne_report e es hne]
        exact ih_ft hnotrep₁ hrep₂
      | report =>
        have hinv_rep := RaceStep.inv_report (by rw [← hact]; exact hstep.base_step)
        have hrep₁ : cfg₁.state.reported = true := by rw [hinv_rep.2.2.2]
        have hstop := ih_rep hrep₁
        have hle : e.time ≤ reportDeadline p := step_report_time_le_deadline p hinv hstep hact
        have hnn : 0 ≤ e.time := le_trans hinv.time_nonneg hstep.time_ge
        refine ⟨e, ?_, hact, hnn, hle⟩
        rw [hstop.1, reportEvents_cons_report e [] hact, reportEvents_nil]

theorem finiteRun_prefixInv (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg') :
    PrefixInv p cfg' :=
  (timedExecution_summary p hrun.2 (initial_prefixInv p hrun.1)).1

/-- Uniform time bound: every finite timed run ends at time `≤ reportDeadline p`. -/
theorem finiteRun_time_le_deadline (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg') :
    cfg'.time ≤ reportDeadline p :=
  (finiteRun_prefixInv p hrun).time_le_deadline

/-- Characterization of `report` events on any finite run by the final `reported` bit. -/
theorem finiteRun_report_characterization (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg') :
    (cfg'.state.reported = false → reportEvents es = []) ∧
    (cfg'.state.reported = true →
      ∃ e, reportEvents es = [e] ∧ e.action = .report ∧ 0 ≤ e.time ∧ e.time ≤ reportDeadline p) := by
  have hsum := timedExecution_summary p hrun.2 (initial_prefixInv p hrun.1)
  have hnotrep₀ : cfg.state.reported = false := by
    rw [hrun.1.1]
    rfl
  exact ⟨hsum.2.2.1 hnotrep₀, hsum.2.2.2 hnotrep₀⟩

/-- Standalone at-most-once safety for `report` on all finite runs. -/
theorem finiteRun_report_at_most_once (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg') :
    reportCount es ≤ 1 := by
  have hchar := finiteRun_report_characterization p hrun
  cases hrep : cfg'.state.reported with
  | false =>
    unfold reportCount
    rw [hchar.1 hrep]
    exact Nat.zero_le 1
  | true =>
    cases hchar.2 hrep with
    | intro e he =>
      unfold reportCount
      rw [he.1]
      exact Nat.le_refl 1

/-- Standalone timing safety statement: every `report` event in any finite run
occurs in `[0, reportDeadline p]`. -/
theorem finiteRun_report_time_le_deadline (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg')
    {e : TimedAction Action} (hmem : e ∈ es) (hrep : e.action = .report) :
    0 ≤ e.time ∧ e.time ≤ reportDeadline p := by
  have hchar := finiteRun_report_characterization p hrun
  have hmem_rep : e ∈ reportEvents es := mem_reportEvents_of_mem hmem hrep
  cases hfin : cfg'.state.reported with
  | false =>
    rw [hchar.1 hfin] at hmem_rep
    exact nomatch hmem_rep
  | true =>
    cases hchar.2 hfin with
    | intro er her =>
      rw [her.1] at hmem_rep
      have heq : e = er := List.mem_singleton.mp hmem_rep
      rw [heq]
      exact ⟨her.2.2.1, her.2.2.2⟩

/-! ### Finite admissible exact-once bounded report result -/

/-- Every finite admissible run of Race performs `report` exactly once and no later
than `reportDeadline p = a + l2 + (l2 / l1) * a`. -/
theorem finiteAdmissible_report_exact_once_bounded (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hadm : FiniteAdmissible (raceAutomaton p) cfg es cfg') :
    ∃ e,
      reportEvents es = [e] ∧
      timedTrace (raceAutomaton p) es = [e] ∧
      reportCount es = 1 ∧
      e ∈ es ∧
      e.action = .report ∧
      0 ≤ e.time ∧
      e.time ≤ reportDeadline p := by
  have hterm := not_hasEnabledFiniteTask_implies_terminal p hadm.2
  have hchar := finiteRun_report_characterization p hadm.1
  cases hchar.2 hterm.2.2 with
  | intro e he =>
    have htrace : timedTrace (raceAutomaton p) es = [e] := by
      rw [← reportEvents_eq_timedTrace p es]
      exact he.1
    have hcount : reportCount es = 1 := by
      unfold reportCount
      rw [he.1]
      rfl
    have hmem : e ∈ es := by
      have hmr : e ∈ reportEvents es := by
        rw [he.1]
        exact List.Mem.head []
      exact (mem_of_mem_reportEvents hmr).1
    exact ⟨e, he.1, htrace, hcount, hmem, he.2.1, he.2.2.1, he.2.2.2⟩

/-! ### Infinite run time bound and impossibility of admissible infinite runs -/

/-- Uniform time bound on all infinite timed runs of Race. -/
theorem infiniteRun_time_le_deadline (p : Params)
    (r : InfiniteRun (raceAutomaton p)) (k : Nat) :
    (r.cfg k).time ≤ reportDeadline p :=
  finiteRun_time_le_deadline p (r.prefix_finiteRun k)

/-- No infinite timed run of Race is admissible (time cannot diverge past `reportDeadline p`). -/
theorem no_admissible_infinite_run (p : Params)
    (r : InfiniteRun (raceAutomaton p)) :
    ¬ r.Admissible := by
  intro hadm
  exact (r.admissible_iff_not_bounded).mp hadm
    ⟨reportDeadline p, infiniteRun_time_le_deadline p r⟩

end DistributedAlgorithms.IOA.MMTRace
