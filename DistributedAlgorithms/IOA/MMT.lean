import Mathlib.Basic.Real.Basic
import DistributedAlgorithms.IOA

/-! MMT (Merritt-Modugno-Tuttle) timed I/O automata, following Lynch,
*Distributed Algorithms*, §23.1. -/
namespace DistributedAlgorithms.IOA.MMT

/-- An MMT automaton over a base I/O automaton with `n` tasks indexed by `Fin n`.
Each local (output or internal) action belongs to a unique task, no input or
absent action is mapped, and each task carries `[lower, upper]` bounds with
`0 ≤ lower` and finite `upper` positive and at least `lower`. -/
structure Automaton (State Action : Type) (n : Nat) where
  base : IOA.Automaton State Action
  task : Action → Option (Fin n)
  task_local :
    ∀ a, (∃ c, task a = some c) ↔ (base.role a = .output ∨ base.role a = .internal)
  lower : Fin n → Real
  upper : Fin n → Option Real
  lower_nonneg : ∀ c, 0 ≤ lower c
  upper_pos : ∀ c u, upper c = some u → 0 < u
  lower_le_upper : ∀ c u, upper c = some u → lower c ≤ u

theorem task_none_of_input {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {a : Action}
    (h : M.base.role a = .input) : M.task a = none := by
  cases ht : M.task a with
  | none => rfl
  | some c =>
    have hloc := (M.task_local a).mp ⟨c, ht⟩
    cases hloc with
    | inl ho => rw [h] at ho; exact False.elim (IOA.Role.noConfusion ho)
    | inr hi => rw [h] at hi; exact False.elim (IOA.Role.noConfusion hi)

theorem task_none_of_absent {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {a : Action}
    (h : M.base.role a = .absent) : M.task a = none := by
  cases ht : M.task a with
  | none => rfl
  | some c =>
    have hloc := (M.task_local a).mp ⟨c, ht⟩
    cases hloc with
    | inl ho => rw [h] at ho; exact False.elim (IOA.Role.noConfusion ho)
    | inr hi => rw [h] at hi; exact False.elim (IOA.Role.noConfusion hi)

theorem role_local_of_task {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {a : Action} {c : Fin n}
    (h : M.task a = some c) : M.base.role a = .output ∨ M.base.role a = .internal :=
  (M.task_local a).mp ⟨c, h⟩

theorem task_exists_of_local {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {a : Action}
    (h : M.base.role a = .output ∨ M.base.role a = .internal) : ∃ c, M.task a = some c :=
  (M.task_local a).mpr h

/-- A task is enabled in a base state iff some action in that task has an outgoing step. -/
def taskEnabled {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (s : State) (c : Fin n) : Prop :=
  ∃ a s', M.task a = some c ∧ M.base.step s a s'

/-- Whether some task with a finite upper bound is enabled in `s`. -/
def HasEnabledFiniteTask {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (s : State) : Prop :=
  ∃ c u, taskEnabled M s c ∧ M.upper c = some u

theorem taskEnabled_of_step {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {s s' : State} {a : Action} {c : Fin n}
    (hstep : M.base.step s a s') (htask : M.task a = some c) :
    taskEnabled M s c :=
  ⟨a, s', htask, hstep⟩

/-- A timed configuration records the base state, current real time, and each task's
current episode start time (irrelevant when the task is disabled). -/
structure Config (State : Type) (n : Nat) where
  state : State
  time : Real
  start : Fin n → Real

/-- Canonical initial timed configuration for a base state. -/
def Config.mkInitial {State : Type} (s : State) (n : Nat) : Config State n where
  state := s
  time := 0
  start := fun _ => 0

/-- Initial timed configurations start at time `0` with every initially enabled task
beginning its episode at `0`. -/
def Initial {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (cfg : Config State n) : Prop :=
  M.base.initial cfg.state ∧
  cfg.time = 0 ∧
  ∀ c, taskEnabled M cfg.state c → cfg.start c = 0

theorem initial_mkInitial {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {s : State} (h : M.base.initial s) :
    Initial M (Config.mkInitial s n) :=
  ⟨h, rfl, fun _ _ => rfl⟩

theorem initialized {State Action : Type} {n : Nat}
    (M : Automaton State Action n) : ∃ cfg, Initial M cfg := by
  cases M.base.initialized with
  | intro s hs => exact ⟨Config.mkInitial s n, initial_mkInitial M hs⟩

theorem initial_start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg : Config State n}
    (h : Initial M cfg) :
    ∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time := by
  intro c hen
  rw [h.2.1, h.2.2 c hen]

/-- An action paired with its real occurrence time. -/
structure TimedAction (Action : Type) where
  action : Action
  time : Real

/-- Single timed transition predicate for an MMT automaton. -/
structure Step {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (e : TimedAction Action) (cfg' : Config State n) : Prop where
  base_step : M.base.step cfg.state e.action cfg'.state
  time_ge : cfg.time ≤ e.time
  time_eq : cfg'.time = e.time
  lower_bound : ∀ c, M.task e.action = some c → cfg.start c + M.lower c ≤ e.time
  upper_bound : ∀ c u, taskEnabled M cfg.state c → M.upper c = some u →
    e.time ≤ cfg.start c + u
  start_reset : ∀ c, taskEnabled M cfg'.state c →
    (¬ taskEnabled M cfg.state c ∨ M.task e.action = some c) →
    cfg'.start c = e.time
  start_preserve : ∀ c, taskEnabled M cfg.state c → taskEnabled M cfg'.state c →
    M.task e.action ≠ some c →
    cfg'.start c = cfg.start c

theorem Step.time_le {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : Step M cfg e cfg') : cfg.time ≤ cfg'.time := by
  rw [h.time_eq]
  exact h.time_ge

theorem Step.upper_bound_self {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} {u : Real}
    (h : Step M cfg e cfg') (htask : M.task e.action = some c)
    (hupper : M.upper c = some u) : e.time ≤ cfg.start c + u :=
  h.upper_bound c u ⟨e.action, cfg'.state, htask, h.base_step⟩ hupper

theorem Step.bounds_self {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} {u : Real}
    (h : Step M cfg e cfg') (htask : M.task e.action = some c)
    (hupper : M.upper c = some u) :
    cfg.start c + M.lower c ≤ e.time ∧ e.time ≤ cfg.start c + u :=
  ⟨h.lower_bound c htask, h.upper_bound_self htask hupper⟩

theorem Step.upper_bound_on_input {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} {u : Real}
    (h : Step M cfg e cfg') (_ : M.base.role e.action = .input)
    (hen : taskEnabled M cfg.state c) (hupper : M.upper c = some u) :
    e.time ≤ cfg.start c + u :=
  h.upper_bound c u hen hupper

theorem Step.start_newly_enabled {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} (h : Step M cfg e cfg')
    (hnot : ¬ taskEnabled M cfg.state c) (hen' : taskEnabled M cfg'.state c) :
    cfg'.start c = e.time :=
  h.start_reset c hen' (Or.inl hnot)

theorem Step.start_after_self {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} (h : Step M cfg e cfg')
    (htask : M.task e.action = some c) (hen' : taskEnabled M cfg'.state c) :
    cfg'.start c = e.time :=
  h.start_reset c hen' (Or.inr htask)

theorem Step.start_preserved {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    {c : Fin n} (h : Step M cfg e cfg')
    (hen : taskEnabled M cfg.state c) (hen' : taskEnabled M cfg'.state c)
    (hne : M.task e.action ≠ some c) :
    cfg'.start c = cfg.start c :=
  h.start_preserve c hen hen' hne

theorem Step.next_lower_after_self {State Action : Type} {n : Nat}
    {M : Automaton State Action n}
    {cfg cfg₁ cfg₂ : Config State n} {e₁ e₂ : TimedAction Action} {c : Fin n}
    (h₁ : Step M cfg e₁ cfg₁) (h₂ : Step M cfg₁ e₂ cfg₂)
    (htask₁ : M.task e₁.action = some c) (htask₂ : M.task e₂.action = some c) :
    e₁.time + M.lower c ≤ e₂.time := by
  have hen₁ : taskEnabled M cfg₁.state c := ⟨e₂.action, cfg₂.state, htask₂, h₂.base_step⟩
  have hstart : cfg₁.start c = e₁.time := h₁.start_after_self htask₁ hen₁
  have hlb : cfg₁.start c + M.lower c ≤ e₂.time := h₂.lower_bound c htask₂
  rw [hstart] at hlb
  exact hlb

theorem Step.lower_after_newly_enabled {State Action : Type} {n : Nat}
    {M : Automaton State Action n}
    {cfg cfg₁ cfg₂ : Config State n} {e₁ e₂ : TimedAction Action} {c : Fin n}
    (h₁ : Step M cfg e₁ cfg₁) (h₂ : Step M cfg₁ e₂ cfg₂)
    (hnot : ¬ taskEnabled M cfg.state c) (htask₂ : M.task e₂.action = some c) :
    e₁.time + M.lower c ≤ e₂.time := by
  have hen₁ : taskEnabled M cfg₁.state c := ⟨e₂.action, cfg₂.state, htask₂, h₂.base_step⟩
  have hstart : cfg₁.start c = e₁.time := h₁.start_newly_enabled hnot hen₁
  have hlb : cfg₁.start c + M.lower c ≤ e₂.time := h₂.lower_bound c htask₂
  rw [hstart] at hlb
  exact hlb

theorem Step.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : Step M cfg e cfg')
    (hinv : ∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time) :
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time := by
  intro c hen'
  rw [h.time_eq]
  cases Classical.em (taskEnabled M cfg.state c) with
  | inr hnot =>
    rw [h.start_newly_enabled hnot hen']
  | inl hen =>
    cases Classical.em (M.task e.action = some c) with
    | inl hact =>
      rw [h.start_after_self hact hen']
    | inr hne =>
      rw [h.start_preserved hen hen' hne]
      exact le_trans (hinv c hen) h.time_ge

/-- Independent finite (possibly empty) timed execution prefix with occurrence times. -/
inductive TimedExecution {State Action : Type} {n : Nat}
    (M : Automaton State Action n) :
    Config State n → List (TimedAction Action) → Config State n → Prop where
  | nil (cfg : Config State n) : TimedExecution M cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config State n} {e : TimedAction Action}
      {es : List (TimedAction Action)} :
      Step M cfg e cfg₁ →
      TimedExecution M cfg₁ es cfg₂ →
      TimedExecution M cfg (e :: es) cfg₂

/-- Forget occurrence times from a finite list of timed actions. -/
def untime {Action : Type} (es : List (TimedAction Action)) : List Action :=
  es.map TimedAction.action

/-- Filter out internal (and absent) actions while retaining occurrence times. -/
def timedTrace {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (es : List (TimedAction Action)) :
    List (TimedAction Action) :=
  es.filter (fun e => IOA.external M.base e.action)

theorem TimedExecution.single {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : Step M cfg e cfg') : TimedExecution M cfg [e] cfg' :=
  TimedExecution.cons h (TimedExecution.nil cfg')

theorem TimedExecution.append {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₁ cfg₂ cfg₃ : Config State n}
    {es₁ es₂ : List (TimedAction Action)} :
    TimedExecution M cfg₁ es₁ cfg₂ →
    TimedExecution M cfg₂ es₂ cfg₃ →
    TimedExecution M cfg₁ (es₁ ++ es₂) cfg₃
  | .nil _, h₂ => h₂
  | .cons hstep hrest, h₂ => TimedExecution.cons hstep (TimedExecution.append hrest h₂)

theorem TimedExecution.time_mono {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    TimedExecution M cfg es cfg' → cfg.time ≤ cfg'.time
  | .nil cfg => le_refl cfg.time
  | .cons hstep hrest => le_trans hstep.time_le (TimedExecution.time_mono hrest)

theorem TimedExecution.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    TimedExecution M cfg es cfg' →
    (∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time) →
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time
  | .nil _, hinv => hinv
  | .cons hstep hrest, hinv => TimedExecution.start_le_time hrest (hstep.start_le_time hinv)

/-- Finite untimed projection to `IOA.Execution`. -/
theorem TimedExecution.untimed {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    TimedExecution M cfg es cfg' →
    IOA.Execution M.base cfg.state (untime es) cfg'.state
  | .nil cfg => IOA.Execution.nil cfg.state
  | .cons hstep hrest => IOA.Execution.cons hstep.base_step (TimedExecution.untimed hrest)

theorem timedTrace_cons_internal {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (e : TimedAction Action) (es : List (TimedAction Action))
    (h : M.base.role e.action = .internal) :
    timedTrace M (e :: es) = timedTrace M es := by
  unfold timedTrace
  have hex : IOA.external M.base e.action = false := by
    unfold IOA.external
    rw [h]
    rfl
  simp [hex]

theorem timedTrace_cons_external {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (e : TimedAction Action) (es : List (TimedAction Action))
    (h : M.base.role e.action = .input ∨ M.base.role e.action = .output) :
    timedTrace M (e :: es) = e :: timedTrace M es := by
  unfold timedTrace
  have hex : IOA.external M.base e.action = true := by
    unfold IOA.external
    cases h with
    | inl hi => rw [hi]; rfl
    | inr ho => rw [ho]; rfl
  simp [hex]

theorem untime_timedTrace {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (es : List (TimedAction Action)) :
    untime (timedTrace M es) = IOA.trace M.base (untime es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold timedTrace IOA.trace untime at ih ⊢
    cases h : IOA.external M.base e.action with
    | false => simp [h, ih]
    | true => simp [h, ih]

/-- A finite timed prefix beginning from an initial configuration. -/
def FiniteRun {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (es : List (TimedAction Action)) (cfg' : Config State n) : Prop :=
  Initial M cfg ∧ TimedExecution M cfg es cfg'

/-- A finite timed prefix is admissible iff no finite-upper task is enabled at its end. -/
def FiniteAdmissible {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (es : List (TimedAction Action)) (cfg' : Config State n) : Prop :=
  FiniteRun M cfg es cfg' ∧ ¬ HasEnabledFiniteTask M cfg'.state

theorem FiniteRun.untimed {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : FiniteRun M cfg es cfg') :
    M.base.initial cfg.state ∧ IOA.Execution M.base cfg.state (untime es) cfg'.state :=
  ⟨h.1.1, h.2.untimed⟩

theorem FiniteRun.time_nonneg {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : FiniteRun M cfg es cfg') : 0 ≤ cfg'.time := by
  have hle := h.2.time_mono
  rw [h.1.2.1] at hle
  exact hle

theorem FiniteRun.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : FiniteRun M cfg es cfg') :
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time :=
  h.2.start_le_time (initial_start_le_time h.1)

/-- Finite terminal equivalence: a finite run is admissible iff every task enabled in
its last state has an unbounded (`none`) upper bound. -/
theorem finiteAdmissible_iff_all_enabled_unbounded {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (hrun : FiniteRun M cfg es cfg') :
    FiniteAdmissible M cfg es cfg' ↔
      ∀ c, taskEnabled M cfg'.state c → M.upper c = none := by
  constructor
  · intro hadm c hen
    cases hu : M.upper c with
    | none => rfl
    | some u => exact False.elim (hadm.2 ⟨c, u, hen, hu⟩)
  · intro hall
    refine ⟨hrun, ?_⟩
    intro hfin
    cases hfin with
    | intro c hc =>
      cases hc with
      | intro u hcu =>
        have hnone : M.upper c = none := hall c hcu.1
        rw [hcu.2] at hnone
        cases hnone

/-- Semantic finite terminal equivalence: a finite run is admissible iff time can
advance arbitrarily far beyond `cfg'.time` without breaching any enabled finite deadline. -/
theorem finiteAdmissible_iff_unbounded_idling {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (hrun : FiniteRun M cfg es cfg') :
    FiniteAdmissible M cfg es cfg' ↔
      ∀ T : Real, cfg'.time ≤ T →
        ∀ c u, taskEnabled M cfg'.state c → M.upper c = some u →
          T ≤ cfg'.start c + u := by
  constructor
  · intro hadm T _ c u hen hu
    exact False.elim (hadm.2 ⟨c, u, hen, hu⟩)
  · intro hidle
    refine ⟨hrun, ?_⟩
    intro hfin
    cases hfin with
    | intro c hc =>
      cases hc with
      | intro u hcu =>
        have hlt : cfg'.start c + u < cfg'.start c + u + 1 := by
          have h0 : cfg'.start c + u + 0 < cfg'.start c + u + 1 :=
            add_lt_add_of_le_of_lt (le_refl (cfg'.start c + u)) zero_lt_one
          rw [add_zero] at h0
          exact h0
        cases le_total cfg'.time (cfg'.start c + u + 1) with
        | inl hle =>
          have hub := hidle (cfg'.start c + u + 1) hle c u hcu.1 hcu.2
          exact lt_irrefl _ (lt_of_lt_of_le hlt hub)
        | inr hge =>
          have hub := hidle cfg'.time (le_refl cfg'.time) c u hcu.1 hcu.2
          exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le hlt hge) hub)

/-- A `Nat`-indexed infinite timed run of an MMT automaton. -/
structure InfiniteRun {State Action : Type} {n : Nat}
    (M : Automaton State Action n) where
  cfg : Nat → Config State n
  event : Nat → TimedAction Action
  initial_ok : Initial M (cfg 0)
  step_ok : ∀ k, Step M (cfg k) (event k) (cfg (k + 1))

/-- Infinite admissibility requires time divergence (unbounded elapsed times),
not merely infinitely many events. -/
def InfiniteRun.Admissible {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) : Prop :=
  ∀ B : Real, ∃ k : Nat, B < (r.cfg k).time

def InfiniteRun.prefixFrom {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    Nat → Nat → List (TimedAction Action)
  | _, 0 => []
  | k, len + 1 => r.event k :: r.prefixFrom (k + 1) len

def InfiniteRun.prefixEvents {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) (m : Nat) :
    List (TimedAction Action) :=
  r.prefixFrom 0 m

theorem InfiniteRun.prefixFrom_exec {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    ∀ (len k : Nat), TimedExecution M (r.cfg k) (r.prefixFrom k len) (r.cfg (k + len))
  | 0, k => TimedExecution.nil (r.cfg k)
  | len + 1, k => by
    have h1 : Step M (r.cfg k) (r.event k) (r.cfg (k + 1)) := r.step_ok k
    have h2 : TimedExecution M (r.cfg (k + 1)) (r.prefixFrom (k + 1) len) (r.cfg (k + 1 + len)) :=
      r.prefixFrom_exec len (k + 1)
    rw [Nat.succ_add k len] at h2
    exact TimedExecution.cons h1 h2

theorem InfiniteRun.prefix_finiteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) (m : Nat) :
    FiniteRun M (r.cfg 0) (r.prefixEvents m) (r.cfg m) := by
  refine ⟨r.initial_ok, ?_⟩
  have hex := r.prefixFrom_exec m 0
  rw [Nat.zero_add m] at hex
  exact hex

theorem InfiniteRun.prefix_untimed {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) (m : Nat) :
    IOA.Execution M.base (r.cfg 0).state (untime (r.prefixEvents m)) (r.cfg m).state :=
  (r.prefix_finiteRun m).2.untimed

theorem InfiniteRun.time_mono {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M)
    {i j : Nat} (h : i ≤ j) : (r.cfg i).time ≤ (r.cfg j).time := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    exact le_trans ih (r.step_ok m).time_le

theorem InfiniteRun.time_nonneg {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) (k : Nat) :
    0 ≤ (r.cfg k).time :=
  FiniteRun.time_nonneg (r.prefix_finiteRun k)

theorem InfiniteRun.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) (k : Nat) :
    ∀ c, taskEnabled M (r.cfg k).state c → (r.cfg k).start c ≤ (r.cfg k).time :=
  FiniteRun.start_le_time (r.prefix_finiteRun k)

/-- Infinite divergence equivalence: admissibility iff timestamps have no upper bound. -/
theorem InfiniteRun.admissible_iff_not_bounded {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    r.Admissible ↔ ¬ ∃ B : Real, ∀ k : Nat, (r.cfg k).time ≤ B := by
  constructor
  · intro hadm hbdd
    cases hbdd with
    | intro B hB =>
      cases hadm B with
      | intro k hk => exact lt_irrefl _ (lt_of_lt_of_le hk (hB k))
  · intro hunbdd B
    apply Classical.byContradiction
    intro hno
    apply hunbdd
    refine ⟨B, fun k => ?_⟩
    exact not_lt.mp (fun hlt => hno ⟨k, hlt⟩)

/-- Infinite divergence equivalence in terms of event occurrence times. -/
theorem InfiniteRun.admissible_iff_events_divergent {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    r.Admissible ↔ ∀ B : Real, ∃ k : Nat, B < (r.event k).time := by
  constructor
  · intro hadm B
    cases hadm B with
    | intro k hk => exact ⟨k, lt_of_lt_of_le hk (r.step_ok k).time_ge⟩
  · intro hev B
    cases hev B with
    | intro k hk =>
      refine ⟨k + 1, ?_⟩
      rw [(r.step_ok k).time_eq]
      exact hk

/-- Infinite divergence equivalence in terms of eventually exceeding every bound. -/
theorem InfiniteRun.admissible_iff_eventually_gt {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    r.Admissible ↔ ∀ B : Real, ∃ k : Nat, ∀ j, k ≤ j → B < (r.cfg j).time := by
  constructor
  · intro hadm B
    cases hadm B with
    | intro k hk => exact ⟨k, fun j hkj => lt_of_lt_of_le hk (r.time_mono hkj)⟩
  · intro hev B
    cases hev B with
    | intro k hk => exact ⟨k, hk k (Nat.le_refl k)⟩

/-- Persistence of episode start time: if task `c` stays enabled across `[i, k]` and
does not fire on `[i, k)`, its episode start time at `k` equals its start time at `i`. -/
theorem InfiniteRun.start_persist {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M)
    (c : Fin n) {i k : Nat} (hik : i ≤ k)
    (hen : ∀ j, i ≤ j → j ≤ k → taskEnabled M (r.cfg j).state c)
    (hno : ∀ j, i ≤ j → j < k → M.task (r.event j).action ≠ some c) :
    (r.cfg k).start c = (r.cfg i).start c := by
  induction hik with
  | refl => rfl
  | @step m him ih =>
    have hprev : (r.cfg m).start c = (r.cfg i).start c :=
      ih (fun j hij hjm => hen j hij (Nat.le_succ_of_le hjm))
         (fun j hij hjm => hno j hij (Nat.lt_succ_of_lt hjm))
    have hpres : (r.cfg (m + 1)).start c = (r.cfg m).start c :=
      (r.step_ok m).start_preserved
        (hen m him (Nat.le_succ m))
        (hen (m + 1) (Nat.le_succ_of_le him) (Nat.le_refl (m + 1)))
        (hno m him (Nat.lt_succ_self m))
    exact Eq.trans hpres hprev

/-- Derived liveness for MMT automata: on a time-divergent infinite run, any task with
a finite upper bound that remains continuously enabled from `k₀` onward must eventually fire. -/
theorem InfiniteRun.eventually_fires_of_continuously_enabled {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M)
    (hadm : r.Admissible)
    (c : Fin n) (u : Real) (hupper : M.upper c = some u)
    (k₀ : Nat) (hcont : ∀ k, k₀ ≤ k → taskEnabled M (r.cfg k).state c) :
    ∃ k, k₀ ≤ k ∧ M.task (r.event k).action = some c := by
  apply Classical.byContradiction
  intro hnone
  have hno : ∀ k, k₀ ≤ k → M.task (r.event k).action ≠ some c :=
    fun k hk hfire => hnone ⟨k, hk, hfire⟩
  cases hadm ((r.cfg k₀).start c + u) with
  | intro m hm =>
    let j : Nat := k₀ + m
    have hkj : k₀ ≤ j := Nat.le_add_right k₀ m
    have hmj : m ≤ j + 1 := Nat.le_succ_of_le (Nat.le_add_left m k₀)
    have hpersist : (r.cfg j).start c = (r.cfg k₀).start c :=
      r.start_persist c hkj
        (fun i hi _ => hcont i hi)
        (fun i hi _ => hno i hi)
    have hstep := r.step_ok j
    have hub : (r.event j).time ≤ (r.cfg j).start c + u :=
      hstep.upper_bound c u (hcont j hkj) hupper
    have hub' : (r.event j).time ≤ (r.cfg k₀).start c + u := by
      rw [← hpersist]
      exact hub
    have htime : (r.cfg k₀).start c + u < (r.event j).time := by
      rw [← hstep.time_eq]
      exact lt_of_lt_of_le hm (r.time_mono hmj)
    exact lt_irrefl _ (lt_of_lt_of_le htime hub')

/-- Corollary (weak fairness of finite-upper tasks): on an admissible infinite run,
from any index `k₀`, a finite-upper task either eventually fires or eventually becomes disabled. -/
theorem InfiniteRun.eventually_fires_or_disabled {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M)
    (hadm : r.Admissible)
    (c : Fin n) (u : Real) (hupper : M.upper c = some u)
    (k₀ : Nat) :
    (∃ k, k₀ ≤ k ∧ M.task (r.event k).action = some c) ∨
    (∃ k, k₀ ≤ k ∧ ¬ taskEnabled M (r.cfg k).state c) := by
  cases Classical.em (∀ k, k₀ ≤ k → taskEnabled M (r.cfg k).state c) with
  | inl hcont =>
    exact Or.inl (r.eventually_fires_of_continuously_enabled hadm c u hupper k₀ hcont)
  | inr hnot =>
    refine Or.inr ?_
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro k hk
    apply Classical.byContradiction
    intro hdis
    exact hnone ⟨k, hk, hdis⟩

end DistributedAlgorithms.IOA.MMT
