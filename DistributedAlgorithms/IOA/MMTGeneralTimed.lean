import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import DistributedAlgorithms.IOA
import DistributedAlgorithms.IOA.MMT
import DistributedAlgorithms.IOA.GeneralTimed

/-! Translation of MMT timed I/O automata into general timed automata with
explicit `first`/`last` task clocks, following Lynch, *Distributed Algorithms*,
§23.2. -/

namespace DistributedAlgorithms.IOA.MMTGeneralTimed

/-! ### Option-Real addition and explicit clock states -/

/-- Add a finite real offset to an optional upper bound (`none` denotes `∞`). -/
def addOpt (t : Real) : Option Real → Option Real
  | none => none
  | some u => some (t + u)

theorem addOpt_zero (x : Option Real) : addOpt 0 x = x := by
  cases x with
  | none => rfl
  | some u =>
    change some (0 + u) = some u
    congr 1
    linarith

theorem addOpt_eq_some_iff (t : Real) (x : Option Real) (v : Real) :
    addOpt t x = some v ↔ ∃ u, x = some u ∧ v = t + u := by
  cases x with
  | none =>
    constructor
    · intro h
      cases h
    · intro h
      obtain ⟨_, hu, _⟩ := h
      cases hu
  | some u =>
    constructor
    · intro h
      cases h
      exact ⟨u, rfl, rfl⟩
    · intro h
      obtain ⟨u', hu', hv⟩ := h
      cases hu'
      rw [hv]
      rfl

/-- Explicit clock state for the §23.2 translation of an MMT automaton:
base state, current real time `now`, and per-task `first`/`last` bounds
(`none` denotes `∞`; disabled tasks take canonical `first = 0`, `last = none`). -/
structure ClockState (State : Type) (n : Nat) where
  state : State
  now : Real
  first : Fin n → Real
  last : Fin n → Option Real

theorem ClockState.ext {State : Type} {n : Nat}
    {s₁ s₂ : ClockState State n}
    (hstate : s₁.state = s₂.state)
    (hnow : s₁.now = s₂.now)
    (hfirst : s₁.first = s₂.first)
    (hlast : s₁.last = s₂.last) : s₁ = s₂ := by
  cases s₁
  cases s₂
  cases hstate
  cases hnow
  cases hfirst
  cases hlast
  rfl

theorem timedAction_ext {Action : Type} {e₁ e₂ : MMT.TimedAction Action}
    (ha : e₁.action = e₂.action) (ht : e₁.time = e₂.time) : e₁ = e₂ := by
  cases e₁
  cases e₂
  cases ha
  cases ht
  rfl

open Classical in
/-- Canonical initial clock state for a base state `s`: enabled tasks start with
their `[lower, upper]` bounds at time `0`, disabled tasks with `0` and `none`. -/
noncomputable def mkInitial {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (s : State) : ClockState State n where
  state := s
  now := 0
  first := fun c => if MMT.taskEnabled M s c then M.lower c else 0
  last := fun c => if MMT.taskEnabled M s c then M.upper c else none

/-- Initial clock-state predicate for the translated general timed automaton. -/
def InitialState {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (s : ClockState State n) : Prop :=
  M.base.initial s.state ∧
  s.now = 0 ∧
  (∀ c, MMT.taskEnabled M s.state c → s.first c = M.lower c ∧ s.last c = M.upper c) ∧
  (∀ c, ¬ MMT.taskEnabled M s.state c → s.first c = 0 ∧ s.last c = none)

theorem initialState_mkInitial {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) {s : State} (hs : M.base.initial s) :
    InitialState M (mkInitial M s) := by
  refine ⟨hs, rfl, ?_, ?_⟩
  · intro c hen
    dsimp [mkInitial]
    exact ⟨ite_eq_left hen, ite_eq_left hen⟩
  · intro c hdis
    dsimp [mkInitial]
    exact ⟨ite_eq_right hdis, ite_eq_right hdis⟩

/-- Discrete transition of the translated general timed automaton:
respects `first` and current `last` deadlines, resets newly enabled or firing
still-enabled tasks to `now + bounds`, preserves continuing nonfiring tasks,
and cancels disabled tasks to canonical `0` / `none`. -/
structure DiscreteStep {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (s : ClockState State n) (a : Action) (s' : ClockState State n) : Prop where
  base_step : M.base.step s.state a s'.state
  now_eq : s'.now = s.now
  first_guard : ∀ c, M.task a = some c → s.first c ≤ s.now
  last_guard : ∀ c u, s.last c = some u → s.now ≤ u
  reset : ∀ c, MMT.taskEnabled M s'.state c →
    (¬ MMT.taskEnabled M s.state c ∨ M.task a = some c) →
    s'.first c = s.now + M.lower c ∧ s'.last c = addOpt s.now (M.upper c)
  preserve : ∀ c, MMT.taskEnabled M s.state c → MMT.taskEnabled M s'.state c →
    M.task a ≠ some c →
    s'.first c = s.first c ∧ s'.last c = s.last c
  cancel : ∀ c, ¬ MMT.taskEnabled M s'.state c →
    s'.first c = 0 ∧ s'.last c = none

/-- Time-passage transition of the translated general timed automaton:
holds base state and task clocks fixed, advances `now` by `d > 0`, and obeys
every finite deadline at the endpoint `s.now + d`. -/
structure DelayStep {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (s : ClockState State n) (d : Real) (s' : ClockState State n) : Prop where
  pos : 0 < d
  state_eq : s'.state = s.state
  now_eq : s'.now = s.now + d
  first_eq : s'.first = s.first
  last_eq : s'.last = s.last
  last_guard : ∀ c u, s.last c = some u → s.now + d ≤ u

theorem DelayStep.add {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s t u : ClockState State n} {d e : Real}
    (h₁ : DelayStep M s d t) (h₂ : DelayStep M t e u) :
    DelayStep M s (d + e) u where
  pos := by linarith [h₁.pos, h₂.pos]
  state_eq := h₂.state_eq.trans h₁.state_eq
  now_eq := by linarith [h₁.now_eq, h₂.now_eq]
  first_eq := h₂.first_eq.trans h₁.first_eq
  last_eq := h₂.last_eq.trans h₁.last_eq
  last_guard := by
    intro c lim hlast
    have hlast_t : t.last c = some lim := by
      rw [h₁.last_eq]
      exact hlast
    have hlim := h₂.last_guard c lim hlast_t
    linarith [h₁.now_eq, hlim]

theorem DelayStep.split {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s t : ClockState State n} {d e : Real}
    (h : DelayStep M s d t) (he : 0 < e) (hed : e < d) :
    ∃ u, DelayStep M s e u ∧ DelayStep M u (d - e) t := by
  let u : ClockState State n :=
    { state := s.state, now := s.now + e, first := s.first, last := s.last }
  refine ⟨u, ?_, ?_⟩
  · exact
      { pos := he
        state_eq := rfl
        now_eq := rfl
        first_eq := rfl
        last_eq := rfl
        last_guard := by
          intro c lim hlast
          have hlim := h.last_guard c lim hlast
          linarith }
  · exact
      { pos := by linarith
        state_eq := h.state_eq
        now_eq := by dsimp [u]; linarith [h.now_eq]
        first_eq := h.first_eq
        last_eq := h.last_eq
        last_guard := by
          intro c lim hlast
          have hlim := h.last_guard c lim hlast
          dsimp [u]
          linarith }

/-- The §23.2 general timed automaton `gen(M)` translated from an MMT automaton `M`. -/
def toGeneralTimed {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) :
    GeneralTimed.Automaton (ClockState State n) Action where
  role := M.base.role
  initial := InitialState M
  initialized := by
    obtain ⟨s, hs⟩ := M.base.initialized
    exact ⟨mkInitial M s, initialState_mkInitial M hs⟩
  discrete := DiscreteStep M
  discrete_labeled := fun h => M.base.step_labeled h.base_step
  delay := DelayStep M
  delay_pos := fun h => h.pos
  delay_add := DelayStep.add
  delay_split := DelayStep.split

theorem gtaExecution_single {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {ev : GeneralTimed.Event Act}
    (h : GeneralTimed.Step A s ev t) :
    GeneralTimed.Execution A s [ev] t :=
  GeneralTimed.Execution.cons h (GeneralTimed.Execution.nil t)

theorem gtaExecution_append {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t u : S} {xs ys : List (GeneralTimed.Event Act)} :
    GeneralTimed.Execution A s xs t →
    GeneralTimed.Execution A t ys u →
    GeneralTimed.Execution A s (xs ++ ys) u
  | .nil _, h₂ => h₂
  | .cons hstep hrest, h₂ => GeneralTimed.Execution.cons hstep (gtaExecution_append hrest h₂)

/-! ### Well-timed invariant and config encoding/decoding -/

/-- Reachable clock-state invariant for `toGeneralTimed M`: enabled tasks have
consistent `first`/`last` bounds derived from an episode start `≤ now`, disabled
tasks carry canonical `0`/`none`, and no finite deadline is currently exceeded. -/
structure WellTimed {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (s : ClockState State n) : Prop where
  last_consistent : ∀ c, MMT.taskEnabled M s.state c →
    s.last c = addOpt (s.first c - M.lower c) (M.upper c)
  start_le_now : ∀ c, MMT.taskEnabled M s.state c →
    s.first c - M.lower c ≤ s.now
  disabled_canon : ∀ c, ¬ MMT.taskEnabled M s.state c →
    s.first c = 0 ∧ s.last c = none
  deadline_ok : ∀ c u, s.last c = some u → s.now ≤ u

theorem InitialState.wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hinit : InitialState M s) : WellTimed M s where
  last_consistent := by
    intro c hen
    obtain ⟨hf, hl⟩ := hinit.2.2.1 c hen
    rw [hf, hl]
    have hsub : M.lower c - M.lower c = 0 := by linarith
    rw [hsub, addOpt_zero]
  start_le_now := by
    intro c hen
    obtain ⟨hf, _⟩ := hinit.2.2.1 c hen
    linarith [hf, hinit.2.1]
  disabled_canon := hinit.2.2.2
  deadline_ok := by
    intro c u hlast
    by_cases hen : MMT.taskEnabled M s.state c
    · obtain ⟨_, hl⟩ := hinit.2.2.1 c hen
      rw [hl] at hlast
      have hpos := M.upper_pos c u hlast
      linarith [hinit.2.1, hpos]
    · obtain ⟨_, hl⟩ := hinit.2.2.2 c hen
      rw [hl] at hlast
      cases hlast

theorem DiscreteStep.preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s s' : ClockState State n} {a : Action}
    (hwt : WellTimed M s) (hstep : DiscreteStep M s a s') :
    WellTimed M s' where
  last_consistent := by
    intro c hen'
    by_cases hcase : ¬ MMT.taskEnabled M s.state c ∨ M.task a = some c
    · obtain ⟨hf, hl⟩ := hstep.reset c hen' hcase
      rw [hf, hl]
      have hsub : s.now + M.lower c - M.lower c = s.now := by linarith
      rw [hsub]
    · have hen : MMT.taskEnabled M s.state c := by
        by_cases h : MMT.taskEnabled M s.state c
        · exact h
        · exact False.elim (hcase (Or.inl h))
      have hne : M.task a ≠ some c := fun heq => hcase (Or.inr heq)
      obtain ⟨hf, hl⟩ := hstep.preserve c hen hen' hne
      rw [hf, hl]
      exact hwt.last_consistent c hen
  start_le_now := by
    intro c hen'
    by_cases hcase : ¬ MMT.taskEnabled M s.state c ∨ M.task a = some c
    · obtain ⟨hf, _⟩ := hstep.reset c hen' hcase
      linarith [hf, hstep.now_eq]
    · have hen : MMT.taskEnabled M s.state c := by
        by_cases h : MMT.taskEnabled M s.state c
        · exact h
        · exact False.elim (hcase (Or.inl h))
      have hne : M.task a ≠ some c := fun heq => hcase (Or.inr heq)
      obtain ⟨hf, _⟩ := hstep.preserve c hen hen' hne
      have hle := hwt.start_le_now c hen
      linarith [hf, hstep.now_eq, hle]
  disabled_canon := hstep.cancel
  deadline_ok := by
    intro c u hlast
    by_cases hen' : MMT.taskEnabled M s'.state c
    · by_cases hcase : ¬ MMT.taskEnabled M s.state c ∨ M.task a = some c
      · obtain ⟨_, hl⟩ := hstep.reset c hen' hcase
        rw [hl] at hlast
        obtain ⟨u', hu', hsum⟩ := (addOpt_eq_some_iff s.now (M.upper c) u).mp hlast
        have hpos := M.upper_pos c u' hu'
        linarith [hstep.now_eq, hsum, hpos]
      · have hen : MMT.taskEnabled M s.state c := by
          by_cases h : MMT.taskEnabled M s.state c
          · exact h
          · exact False.elim (hcase (Or.inl h))
        have hne : M.task a ≠ some c := fun heq => hcase (Or.inr heq)
        obtain ⟨_, hl⟩ := hstep.preserve c hen hen' hne
        rw [hl] at hlast
        have hle := hstep.last_guard c u hlast
        linarith [hstep.now_eq, hle]
    · obtain ⟨_, hl⟩ := hstep.cancel c hen'
      rw [hl] at hlast
      cases hlast

theorem DelayStep.preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s s' : ClockState State n} {d : Real}
    (hwt : WellTimed M s) (hstep : DelayStep M s d s') :
    WellTimed M s' where
  last_consistent := by
    intro c hen'
    rw [hstep.state_eq] at hen'
    rw [hstep.last_eq, hstep.first_eq]
    exact hwt.last_consistent c hen'
  start_le_now := by
    intro c hen'
    rw [hstep.state_eq] at hen'
    rw [hstep.first_eq]
    have hle := hwt.start_le_now c hen'
    linarith [hstep.pos, hstep.now_eq, hle]
  disabled_canon := by
    intro c hdis'
    rw [hstep.state_eq] at hdis'
    rw [hstep.first_eq, hstep.last_eq]
    exact hwt.disabled_canon c hdis'
  deadline_ok := by
    intro c u hlast
    rw [hstep.last_eq] at hlast
    have hle := hstep.last_guard c u hlast
    linarith [hstep.now_eq, hle]

theorem gtaExecution_preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s s' : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hwt : WellTimed M s)
    (hexec : GeneralTimed.Execution (toGeneralTimed M) s events s') :
    WellTimed M s' := by
  induction hexec with
  | nil _ => exact hwt
  | @cons s t u ev tail hstep hrest ih =>
    cases ev with
    | act a => exact ih (DiscreteStep.preserves_wellTimed hwt hstep)
    | wait d => exact ih (DelayStep.preserves_wellTimed hwt hstep)

theorem finiteRun_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ s' : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events s') :
    WellTimed M s' :=
  gtaExecution_preserves_wellTimed (InitialState.wellTimed hrun.1) hrun.2

open Classical in
/-- Encode an `MMT.Config` as a `ClockState` at the same time `cfg.time`,
with canonical `0`/`none` for disabled tasks. -/
noncomputable def encodeConfig {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) :
    ClockState State n where
  state := cfg.state
  now := cfg.time
  first := fun c => if MMT.taskEnabled M cfg.state c then cfg.start c + M.lower c else 0
  last := fun c => if MMT.taskEnabled M cfg.state c then addOpt (cfg.start c) (M.upper c) else none

theorem encodeConfig_first_enabled {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) {c : Fin n}
    (hen : MMT.taskEnabled M cfg.state c) :
    (encodeConfig M cfg).first c = cfg.start c + M.lower c := by
  dsimp [encodeConfig]
  exact ite_eq_left hen

theorem encodeConfig_first_disabled {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) {c : Fin n}
    (hdis : ¬ MMT.taskEnabled M cfg.state c) :
    (encodeConfig M cfg).first c = 0 := by
  dsimp [encodeConfig]
  exact ite_eq_right hdis

theorem encodeConfig_last_enabled {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) {c : Fin n}
    (hen : MMT.taskEnabled M cfg.state c) :
    (encodeConfig M cfg).last c = addOpt (cfg.start c) (M.upper c) := by
  dsimp [encodeConfig]
  exact ite_eq_left hen

theorem encodeConfig_last_disabled {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) {c : Fin n}
    (hdis : ¬ MMT.taskEnabled M cfg.state c) :
    (encodeConfig M cfg).last c = none := by
  dsimp [encodeConfig]
  exact ite_eq_right hdis

/-- Decode a `ClockState` back to an `MMT.Config` by subtracting each task's
finite lower bound from `first`. Disabled task entries are irrelevant on the MMT side. -/
def decodeConfig {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (s : ClockState State n) :
    MMT.Config State n where
  state := s.state
  time := s.now
  start := fun c => s.first c - M.lower c

/-- Exact clock-state correspondence between an MMT configuration `cfg` and a
clock state `s` at the same time (zero trailing delay). -/
def ClockRel {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (cfg : MMT.Config State n) (s : ClockState State n) : Prop :=
  s.state = cfg.state ∧
  s.now = cfg.time ∧
  (∀ c, MMT.taskEnabled M cfg.state c →
    s.first c = cfg.start c + M.lower c ∧ s.last c = addOpt (cfg.start c) (M.upper c)) ∧
  (∀ c, ¬ MMT.taskEnabled M cfg.state c →
    s.first c = 0 ∧ s.last c = none)

theorem clockRel_encodeConfig {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) :
    ClockRel M cfg (encodeConfig M cfg) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro c hen
    exact ⟨encodeConfig_first_enabled M cfg hen, encodeConfig_last_enabled M cfg hen⟩
  · intro c hdis
    exact ⟨encodeConfig_first_disabled M cfg hdis, encodeConfig_last_disabled M cfg hdis⟩

theorem clockRel_iff_eq_encodeConfig {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n} :
    ClockRel M cfg s ↔ s = encodeConfig M cfg := by
  constructor
  · intro hrel
    apply ClockState.ext hrel.1 hrel.2.1
    · funext c
      by_cases hen : MMT.taskEnabled M cfg.state c
      · rw [encodeConfig_first_enabled M cfg hen]
        exact (hrel.2.2.1 c hen).1
      · rw [encodeConfig_first_disabled M cfg hen]
        exact (hrel.2.2.2 c hen).1
    · funext c
      by_cases hen : MMT.taskEnabled M cfg.state c
      · rw [encodeConfig_last_enabled M cfg hen]
        exact (hrel.2.2.1 c hen).2
      · rw [encodeConfig_last_disabled M cfg hen]
        exact (hrel.2.2.2 c hen).2
  · intro heq
    rw [heq]
    exact clockRel_encodeConfig M cfg

theorem clockRel_decodeConfig {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hwt : WellTimed M s) :
    ClockRel M (decodeConfig M s) s := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro c hen
    constructor
    · dsimp [decodeConfig]
      linarith
    · exact hwt.last_consistent c hen
  · intro c hdis
    exact hwt.disabled_canon c hdis

theorem initialState_of_mmt_initial {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n}
    (hinit : MMT.Initial M cfg) (hrel : ClockRel M cfg s) :
    InitialState M s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrel.1]; exact hinit.1
  · rw [hrel.2.1]; exact hinit.2.1
  · intro c hen
    rw [hrel.1] at hen
    obtain ⟨hf, hl⟩ := hrel.2.2.1 c hen
    have hstart := hinit.2.2 c hen
    rw [hf, hl, hstart, addOpt_zero]
    exact ⟨by linarith, rfl⟩
  · intro c hdis
    rw [hrel.1] at hdis
    exact hrel.2.2.2 c hdis

theorem mmt_initial_of_initialState {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n}
    (hinit : InitialState M s) (hrel : ClockRel M cfg s) :
    MMT.Initial M cfg := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrel.1]; exact hinit.1
  · rw [← hrel.2.1]; exact hinit.2.1
  · intro c hen
    have hen_s : MMT.taskEnabled M s.state c := by rw [hrel.1]; exact hen
    have hf_init := (hinit.2.2.1 c hen_s).1
    have hf_rel := (hrel.2.2.1 c hen).1
    linarith

theorem InitialState.decode_initial {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hinit : InitialState M s) :
    MMT.Initial M (decodeConfig M s) :=
  mmt_initial_of_initialState hinit (clockRel_decodeConfig (InitialState.wellTimed hinit))

/-! ### Explicit waiting relation and same-episode idling -/

/-- Zero or one positive delay step between clock states. -/
def WaitRel {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (s s' : ClockState State n) : Prop :=
  s' = s ∨ ∃ d, DelayStep M s d s'

theorem WaitRel.refl {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (s : ClockState State n) :
    WaitRel M s s :=
  Or.inl rfl

theorem WaitRel.of_delay {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {d : Real}
    (h : DelayStep M s d s') : WaitRel M s s' :=
  Or.inr ⟨d, h⟩

theorem WaitRel.trans {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s t u : ClockState State n}
    (h₁ : WaitRel M s t) (h₂ : WaitRel M t u) : WaitRel M s u := by
  cases h₁ with
  | inl heq₁ =>
    rw [heq₁] at h₂
    exact h₂
  | inr hd₁ =>
    obtain ⟨d, hdelay₁⟩ := hd₁
    cases h₂ with
    | inl heq₂ =>
      rw [heq₂]
      exact Or.inr ⟨d, hdelay₁⟩
    | inr hd₂ =>
      obtain ⟨e, hdelay₂⟩ := hd₂
      exact Or.inr ⟨d + e, DelayStep.add hdelay₁ hdelay₂⟩

theorem WaitRel.state_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (h : WaitRel M s s') : s'.state = s.state := by
  cases h with
  | inl heq => rw [heq]
  | inr hd => obtain ⟨_, hdelay⟩ := hd; exact hdelay.state_eq

theorem WaitRel.now_le {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (h : WaitRel M s s') : s.now ≤ s'.now := by
  cases h with
  | inl heq => rw [heq]
  | inr hd => obtain ⟨_, hdelay⟩ := hd; linarith [hdelay.pos, hdelay.now_eq]

theorem WaitRel.first_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (h : WaitRel M s s') : s'.first = s.first := by
  cases h with
  | inl heq => rw [heq]
  | inr hd => obtain ⟨_, hdelay⟩ := hd; exact hdelay.first_eq

theorem WaitRel.last_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (h : WaitRel M s s') : s'.last = s.last := by
  cases h with
  | inl heq => rw [heq]
  | inr hd => obtain ⟨_, hdelay⟩ := hd; exact hdelay.last_eq

theorem WaitRel.preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (hwt : WellTimed M s) (h : WaitRel M s s') : WellTimed M s' := by
  cases h with
  | inl heq => rw [heq]; exact hwt
  | inr hd => obtain ⟨_, hdelay⟩ := hd; exact DelayStep.preserves_wellTimed hwt hdelay

theorem waitRel_iff_explicit {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n}
    (hwt : WellTimed M s) :
    WaitRel M s s' ↔
      s'.state = s.state ∧
      s.now ≤ s'.now ∧
      s'.first = s.first ∧
      s'.last = s.last ∧
      (∀ c u, s.last c = some u → s'.now ≤ u) := by
  constructor
  · intro h
    refine ⟨h.state_eq, h.now_le, h.first_eq, h.last_eq, ?_⟩
    intro c u hlast
    cases h with
    | inl heq =>
      rw [heq]
      exact hwt.deadline_ok c u hlast
    | inr hd =>
      obtain ⟨_, hdelay⟩ := hd
      have hle := hdelay.last_guard c u hlast
      linarith [hdelay.now_eq, hle]
  · intro h
    obtain ⟨hst, hle, hf, hl, hdl⟩ := h
    by_cases hlt : s.now < s'.now
    · refine Or.inr ⟨s'.now - s.now, ?_⟩
      exact
        { pos := by linarith
          state_eq := hst
          now_eq := by linarith
          first_eq := hf
          last_eq := hl
          last_guard := by
            intro c u hlast
            have hu := hdl c u hlast
            linarith }
    · left
      exact ClockState.ext hst (by linarith) hf hl

/-- Same-episode idling predicate: `s` is obtained from the clock encoding of `cfg`
by zero or more time-passage steps with no intervening discrete actions. -/
def SameEpisodeIdle {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (cfg : MMT.Config State n) (s : ClockState State n) : Prop :=
  WaitRel M (encodeConfig M cfg) s

theorem ClockRel.toSameEpisodeIdle {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n}
    (hrel : ClockRel M cfg s) : SameEpisodeIdle M cfg s := by
  rw [SameEpisodeIdle, clockRel_iff_eq_encodeConfig.mp hrel]
  exact WaitRel.refl _

theorem SameEpisodeIdle.trans_waitRel {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s t : ClockState State n}
    (hidle : SameEpisodeIdle M cfg s) (hwait : WaitRel M s t) :
    SameEpisodeIdle M cfg t :=
  WaitRel.trans hidle hwait

theorem SameEpisodeIdle.state_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n}
    (hidle : SameEpisodeIdle M cfg s) : s.state = cfg.state :=
  WaitRel.state_eq hidle

theorem SameEpisodeIdle.time_le {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s : ClockState State n}
    (hidle : SameEpisodeIdle M cfg s) : cfg.time ≤ s.now :=
  WaitRel.now_le hidle

open Classical in
/-- Clock state obtained from `cfg` by idling in the same episode to time `T`. -/
noncomputable def idleState {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) (T : Real) :
    ClockState State n :=
  { encodeConfig M cfg with now := T }

theorem sameEpisodeIdle_idleState {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {cfg : MMT.Config State n} {T : Real}
    (hle : cfg.time ≤ T)
    (hub : ∀ c u, MMT.taskEnabled M cfg.state c → M.upper c = some u →
      T ≤ cfg.start c + u) :
    SameEpisodeIdle M cfg (idleState M cfg T) := by
  by_cases hlt : cfg.time < T
  · refine Or.inr ⟨T - cfg.time, ?_⟩
    exact
      { pos := by linarith
        state_eq := rfl
        now_eq := by dsimp [idleState, encodeConfig]; linarith
        first_eq := rfl
        last_eq := rfl
        last_guard := by
          intro c lim hlast
          by_cases hen : MMT.taskEnabled M cfg.state c
          · rw [encodeConfig_last_enabled M cfg hen] at hlast
            obtain ⟨u, hu, hsum⟩ := (addOpt_eq_some_iff (cfg.start c) (M.upper c) lim).mp hlast
            have hT := hub c u hen hu
            dsimp [encodeConfig]
            linarith
          · rw [encodeConfig_last_disabled M cfg hen] at hlast
            cases hlast }
  · left
    have heq : T = cfg.time := by linarith
    rw [heq]
    rfl

/-! ### Single-step correspondence -/

open Classical in
/-- GTA event sequence for a single MMT step `e` starting from time `t₀`:
a wait of duration `e.time - t₀` if positive, followed by `.act e.action`. -/
noncomputable def stepEvents {Action : Type} (t₀ : Real) (e : MMT.TimedAction Action) :
    List (GeneralTimed.Event Action) :=
  if t₀ < e.time then [.wait (e.time - t₀), .act e.action] else [.act e.action]

theorem stepEvents_of_lt {Action : Type} {t₀ : Real} {e : MMT.TimedAction Action}
    (h : t₀ < e.time) :
    stepEvents t₀ e = [.wait (e.time - t₀), .act e.action] := by
  dsimp [stepEvents]
  exact ite_eq_left h

theorem stepEvents_of_not_lt {Action : Type} {t₀ : Real} {e : MMT.TimedAction Action}
    (h : ¬ t₀ < e.time) :
    stepEvents t₀ e = [.act e.action] := by
  dsimp [stepEvents]
  exact ite_eq_right h

/-- Single MMT step iff waiting in the same episode to `e.time` followed by
a discrete step of `e.action`. -/
theorem step_iff_waitRel_discrete {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    {cfg cfg' : MMT.Config State n} {s s' : ClockState State n}
    {e : MMT.TimedAction Action}
    (hrel : ClockRel M cfg s) (hrel' : ClockRel M cfg' s') :
    MMT.Step M cfg e cfg' ↔
      ∃ sMid, WaitRel M s sMid ∧ sMid.now = e.time ∧ DiscreteStep M sMid e.action s' := by
  constructor
  · intro hstep
    let sMid : ClockState State n := { s with now := e.time }
    have hwait : WaitRel M s sMid := by
      by_cases hlt : cfg.time < e.time
      · refine Or.inr ⟨e.time - cfg.time, ?_⟩
        exact
          { pos := by linarith
            state_eq := rfl
            now_eq := by dsimp [sMid]; linarith [hrel.2.1]
            first_eq := rfl
            last_eq := rfl
            last_guard := by
              intro c lim hlast
              by_cases hen : MMT.taskEnabled M cfg.state c
              · have hl := (hrel.2.2.1 c hen).2
                rw [hl] at hlast
                obtain ⟨u, hu, hsum⟩ :=
                  (addOpt_eq_some_iff (cfg.start c) (M.upper c) lim).mp hlast
                have hub := hstep.upper_bound c u hen hu
                linarith [hrel.2.1, hsum, hub]
              · have hl := (hrel.2.2.2 c hen).2
                rw [hl] at hlast
                cases hlast }
      · left
        have heq : e.time = s.now := by linarith [hstep.time_ge, hrel.2.1]
        exact ClockState.ext rfl heq rfl rfl
    have hdisc : DiscreteStep M sMid e.action s' :=
      { base_step := by
          dsimp [sMid]
          rw [hrel.1, hrel'.1]
          exact hstep.base_step
        now_eq := by
          dsimp [sMid]
          rw [hrel'.2.1, hstep.time_eq]
        first_guard := by
          intro c htask
          have hen : MMT.taskEnabled M cfg.state c :=
            MMT.taskEnabled_of_step M hstep.base_step htask
          dsimp [sMid]
          rw [(hrel.2.2.1 c hen).1]
          exact hstep.lower_bound c htask
        last_guard := by
          intro c lim hlast
          dsimp [sMid] at hlast ⊢
          by_cases hen : MMT.taskEnabled M cfg.state c
          · rw [(hrel.2.2.1 c hen).2] at hlast
            obtain ⟨u, hu, hsum⟩ :=
              (addOpt_eq_some_iff (cfg.start c) (M.upper c) lim).mp hlast
            rw [hsum]
            exact hstep.upper_bound c u hen hu
          · rw [(hrel.2.2.2 c hen).2] at hlast
            cases hlast
        reset := by
          intro c hen' hcase
          dsimp [sMid] at hcase ⊢
          rw [hrel'.1] at hen'
          rw [hrel.1] at hcase
          obtain ⟨hf', hl'⟩ := hrel'.2.2.1 c hen'
          have hst := hstep.start_reset c hen' hcase
          rw [hf', hl', hst]
          exact ⟨rfl, rfl⟩
        preserve := by
          intro c hen hen' hne
          dsimp [sMid] at hen ⊢
          rw [hrel.1] at hen
          rw [hrel'.1] at hen'
          obtain ⟨hf, hl⟩ := hrel.2.2.1 c hen
          obtain ⟨hf', hl'⟩ := hrel'.2.2.1 c hen'
          have hst := hstep.start_preserve c hen hen' hne
          rw [hf, hl, hf', hl', hst]
          exact ⟨rfl, rfl⟩
        cancel := by
          intro c hdis'
          rw [hrel'.1] at hdis'
          exact hrel'.2.2.2 c hdis' }
    exact ⟨sMid, hwait, rfl, hdisc⟩
  · intro h
    obtain ⟨sMid, hwait, hmid_now, hdisc⟩ := h
    have hmid_st : sMid.state = cfg.state := hwait.state_eq.trans hrel.1
    have hmid_first : sMid.first = s.first := hwait.first_eq
    have hmid_last : sMid.last = s.last := hwait.last_eq
    exact
      { base_step := by
          rw [← hmid_st, ← hrel'.1]
          exact hdisc.base_step
        time_ge := by
          have hle := hwait.now_le
          linarith [hrel.2.1, hmid_now, hle]
        time_eq := by
          rw [← hrel'.2.1, hdisc.now_eq, hmid_now]
        lower_bound := by
          intro c htask
          have hb : M.base.step cfg.state e.action cfg'.state := by
            rw [← hmid_st, ← hrel'.1]
            exact hdisc.base_step
          have hen : MMT.taskEnabled M cfg.state c :=
            MMT.taskEnabled_of_step M hb htask
          have hfg := hdisc.first_guard c htask
          rw [hmid_first, (hrel.2.2.1 c hen).1, hmid_now] at hfg
          exact hfg
        upper_bound := by
          intro c u hen hu
          have hlast : sMid.last c = some (cfg.start c + u) := by
            rw [hmid_last, (hrel.2.2.1 c hen).2, hu]
            rfl
          have hlg := hdisc.last_guard c (cfg.start c + u) hlast
          rw [hmid_now] at hlg
          exact hlg
        start_reset := by
          intro c hen' hcase
          have hen'_s : MMT.taskEnabled M s'.state c := by rw [hrel'.1]; exact hen'
          have hcase_mid : ¬ MMT.taskEnabled M sMid.state c ∨ M.task e.action = some c := by
            rw [hmid_st]; exact hcase
          have hf_disc := (hdisc.reset c hen'_s hcase_mid).1
          have hf_rel' := (hrel'.2.2.1 c hen').1
          linarith [hf_disc, hf_rel', hmid_now]
        start_preserve := by
          intro c hen hen' hne
          have hen_mid : MMT.taskEnabled M sMid.state c := by rw [hmid_st]; exact hen
          have hen'_s : MMT.taskEnabled M s'.state c := by rw [hrel'.1]; exact hen'
          have hf_disc := (hdisc.preserve c hen_mid hen'_s hne).1
          have hf_rel := (hrel.2.2.1 c hen).1
          have hf_rel' := (hrel'.2.2.1 c hen').1
          rw [hmid_first] at hf_disc
          linarith [hf_disc, hf_rel, hf_rel'] }

/-- Single MMT step iff a wait of positive gap `e.time - cfg.time` (when `cfg.time < e.time`)
followed by `.act e.action`. -/
theorem step_iff_stepEvents {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    {cfg cfg' : MMT.Config State n} {s s' : ClockState State n}
    {e : MMT.TimedAction Action}
    (hrel : ClockRel M cfg s) (hrel' : ClockRel M cfg' s') :
    MMT.Step M cfg e cfg' ↔
      cfg.time ≤ e.time ∧ cfg'.time = e.time ∧
        GeneralTimed.Execution (toGeneralTimed M) s (stepEvents cfg.time e) s' := by
  constructor
  · intro hstep
    obtain ⟨sMid, hwait, hmid_now, hdisc⟩ := (step_iff_waitRel_discrete M hrel hrel').mp hstep
    refine ⟨hstep.time_ge, hstep.time_eq, ?_⟩
    by_cases hlt : cfg.time < e.time
    · rw [stepEvents_of_lt hlt]
      cases hwait with
      | inl heq =>
        rw [heq] at hmid_now
        linarith [hrel.2.1, hmid_now, hlt]
      | inr hd =>
        obtain ⟨d, hdelay⟩ := hd
        have hd_eq : d = e.time - cfg.time := by linarith [hdelay.now_eq, hrel.2.1, hmid_now]
        rw [hd_eq] at hdelay
        exact GeneralTimed.Execution.cons hdelay (gtaExecution_single hdisc)
    · rw [stepEvents_of_not_lt hlt]
      cases hwait with
      | inl heq =>
        rw [heq] at hdisc
        exact gtaExecution_single hdisc
      | inr hd =>
        obtain ⟨d, hdelay⟩ := hd
        linarith [hdelay.pos, hdelay.now_eq, hrel.2.1, hmid_now, hstep.time_ge, hlt]
  · intro h
    obtain ⟨hle, hteq, hexec⟩ := h
    apply (step_iff_waitRel_discrete M hrel hrel').mpr
    by_cases hlt : cfg.time < e.time
    · rw [stepEvents_of_lt hlt] at hexec
      cases hexec with
      | cons hdelay hrest =>
        cases hrest with
        | cons hdisc hnil =>
          cases hnil
          refine ⟨_, WaitRel.of_delay hdelay, ?_, hdisc⟩
          linarith [hdelay.now_eq, hrel.2.1]
    · rw [stepEvents_of_not_lt hlt] at hexec
      cases hexec with
      | cons hdisc hnil =>
        cases hnil
        refine ⟨s, WaitRel.refl s, ?_, hdisc⟩
        linarith [hrel.2.1, hle, hlt]

theorem mmt_step_to_gta_execution {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg cfg' : MMT.Config State n} {s s' : ClockState State n}
    {e : MMT.TimedAction Action}
    (hstep : MMT.Step M cfg e cfg')
    (hrel : ClockRel M cfg s) (hrel' : ClockRel M cfg' s') :
    GeneralTimed.Execution (toGeneralTimed M) s (stepEvents cfg.time e) s' :=
  ((step_iff_stepEvents M hrel hrel').mp hstep).2.2

/-! ### Timed-action extraction, lifting, and finite correspondence -/

/-- Extract all discrete actions (including internal actions) paired with their
elapsed occurrence times, preserving equal-time action order. -/
def extractTimedActions {Action : Type} (now : Real) :
    List (GeneralTimed.Event Action) → List (MMT.TimedAction Action)
  | [] => []
  | .wait d :: tail => extractTimedActions (now + d) tail
  | .act a :: tail => ⟨a, now⟩ :: extractTimedActions now tail

/-- Final elapsed time after executing `events` starting from `now`. -/
def finalTime {Action : Type} (now : Real) :
    List (GeneralTimed.Event Action) → Real
  | [] => now
  | .wait d :: tail => finalTime (now + d) tail
  | .act _ :: tail => finalTime now tail

theorem finalTime_append {Action : Type} (now : Real)
    (xs ys : List (GeneralTimed.Event Action)) :
    finalTime now (xs ++ ys) = finalTime (finalTime now xs) ys := by
  induction xs generalizing now with
  | nil => rfl
  | cons ev tail ih =>
    cases ev with
    | wait d => simpa [finalTime] using ih (now + d)
    | act a => simpa [finalTime] using ih now

theorem extractTimedActions_append {Action : Type} (now : Real)
    (xs ys : List (GeneralTimed.Event Action)) :
    extractTimedActions now (xs ++ ys) =
      extractTimedActions now xs ++ extractTimedActions (finalTime now xs) ys := by
  induction xs generalizing now with
  | nil => rfl
  | cons ev tail ih =>
    cases ev with
    | wait d => simpa [extractTimedActions, finalTime] using ih (now + d)
    | act a => simpa [extractTimedActions, finalTime] using ih now

/-- Observable timed-trace compatibility: `GeneralTimed.observe` filters
`extractTimedActions` to external actions and records `finalTime`. -/
theorem observe_eq_timedTrace {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (now : Real)
    (events : List (GeneralTimed.Event Action)) :
    GeneralTimed.observe (toGeneralTimed M).role now events =
      ((MMT.timedTrace M (extractTimedActions now events)).map (fun e => (e.action, e.time)),
        finalTime now events) := by
  induction events generalizing now with
  | nil => rfl
  | cons ev tail ih =>
    cases ev with
    | wait d =>
      simpa [GeneralTimed.observe, extractTimedActions, finalTime] using ih (now + d)
    | act a =>
      have hih := ih now
      cases h : IOA.external M.base a with
      | true =>
        have hv : GeneralTimed.visible (toGeneralTimed M).role a = true := h
        simp [GeneralTimed.observe, extractTimedActions, finalTime, MMT.timedTrace, hih, hv, h]
      | false =>
        have hv : GeneralTimed.visible (toGeneralTimed M).role a = false := h
        simp [GeneralTimed.observe, extractTimedActions, finalTime, MMT.timedTrace, hih, hv, h]

theorem gtaExecution_now_eq_finalTime {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s s' : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hexec : GeneralTimed.Execution (toGeneralTimed M) s events s') :
    s'.now = finalTime s.now events := by
  induction hexec with
  | nil _ => rfl
  | @cons s t u ev tail hstep hrest ih =>
    cases ev with
    | act a =>
      dsimp [finalTime]
      rw [← hstep.now_eq]
      exact ih
    | wait d =>
      dsimp [finalTime]
      rw [← hstep.now_eq]
      exact ih

theorem extractTimedActions_stepEvents {Action : Type} {t₀ : Real}
    {e : MMT.TimedAction Action} (hle : t₀ ≤ e.time) :
    extractTimedActions t₀ (stepEvents t₀ e) = [e] := by
  by_cases hlt : t₀ < e.time
  · rw [stepEvents_of_lt hlt]
    dsimp [extractTimedActions]
    congr 1
    exact timedAction_ext rfl (by linarith)
  · rw [stepEvents_of_not_lt hlt]
    dsimp [extractTimedActions]
    congr 1
    exact timedAction_ext rfl (by linarith)

theorem finalTime_stepEvents {Action : Type} {t₀ : Real}
    {e : MMT.TimedAction Action} (hle : t₀ ≤ e.time) :
    finalTime t₀ (stepEvents t₀ e) = e.time := by
  by_cases hlt : t₀ < e.time
  · rw [stepEvents_of_lt hlt]
    dsimp [finalTime]
    linarith
  · rw [stepEvents_of_not_lt hlt]
    dsimp [finalTime]
    linarith

/-- Canonical GTA event list lifting a sequence of MMT timed actions from `t₀`. -/
noncomputable def liftEvents {Action : Type} (t₀ : Real) :
    List (MMT.TimedAction Action) → List (GeneralTimed.Event Action)
  | [] => []
  | e :: es => stepEvents t₀ e ++ liftEvents e.time es

open Classical in
/-- Optional trailing delay event list from `t₀` to `t₁`. -/
noncomputable def trailingEvents {Action : Type} (t₀ t₁ : Real) :
    List (GeneralTimed.Event Action) :=
  if t₀ < t₁ then [.wait (t₁ - t₀)] else []

theorem trailingEvents_of_lt {Action : Type} {t₀ t₁ : Real} (h : t₀ < t₁) :
    trailingEvents (Action := Action) t₀ t₁ = [.wait (t₁ - t₀)] := by
  dsimp [trailingEvents]
  exact ite_eq_left h

theorem trailingEvents_of_not_lt {Action : Type} {t₀ t₁ : Real} (h : ¬ t₀ < t₁) :
    trailingEvents (Action := Action) t₀ t₁ = [] := by
  dsimp [trailingEvents]
  exact ite_eq_right h

theorem extractTimedActions_trailingEvents {Action : Type} (t₀ t₁ : Real) :
    extractTimedActions t₀ (trailingEvents (Action := Action) t₀ t₁) = [] := by
  by_cases hlt : t₀ < t₁
  · rw [trailingEvents_of_lt hlt]; rfl
  · rw [trailingEvents_of_not_lt hlt]; rfl

theorem finalTime_trailingEvents {Action : Type} {t₀ t₁ : Real} (hle : t₀ ≤ t₁) :
    finalTime t₀ (trailingEvents (Action := Action) t₀ t₁) = t₁ := by
  by_cases hlt : t₀ < t₁
  · rw [trailingEvents_of_lt hlt]
    dsimp [finalTime]
    linarith
  · rw [trailingEvents_of_not_lt hlt]
    dsimp [finalTime]
    linarith

/-- Forward finite lifting: every MMT timed execution lifts to a GTA execution
along `liftEvents cfg.time es`. -/
theorem mmt_to_gta_execution {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg cfg' : MMT.Config State n} {s s' : ClockState State n}
    {es : List (MMT.TimedAction Action)}
    (hexec : MMT.TimedExecution M cfg es cfg')
    (hrel : ClockRel M cfg s) (hrel' : ClockRel M cfg' s') :
    GeneralTimed.Execution (toGeneralTimed M) s (liftEvents cfg.time es) s' := by
  induction hexec generalizing s s' with
  | nil cfg =>
    have heq : s = s' := by
      rw [clockRel_iff_eq_encodeConfig.mp hrel, clockRel_iff_eq_encodeConfig.mp hrel']
    rw [heq]
    exact GeneralTimed.Execution.nil s'
  | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
    have hrel₁ : ClockRel M cfg₁ (encodeConfig M cfg₁) := clockRel_encodeConfig M cfg₁
    have hfirst : GeneralTimed.Execution (toGeneralTimed M) s
        (stepEvents cfg.time e) (encodeConfig M cfg₁) :=
      mmt_step_to_gta_execution hstep hrel hrel₁
    have htail : GeneralTimed.Execution (toGeneralTimed M) (encodeConfig M cfg₁)
        (liftEvents cfg₁.time es) s' :=
      ih hrel₁ hrel'
    dsimp [liftEvents]
    rw [← hstep.time_eq]
    exact gtaExecution_append hfirst htail

theorem extractTimedActions_liftEvents {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hexec : MMT.TimedExecution M cfg es cfg') :
    extractTimedActions cfg.time (liftEvents cfg.time es) = es := by
  induction hexec with
  | nil _ => rfl
  | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
    dsimp [liftEvents]
    rw [extractTimedActions_append, extractTimedActions_stepEvents hstep.time_ge,
      finalTime_stepEvents hstep.time_ge, ← hstep.time_eq, ih]
    rfl

theorem finalTime_liftEvents {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hexec : MMT.TimedExecution M cfg es cfg') :
    finalTime cfg.time (liftEvents cfg.time es) = cfg'.time := by
  induction hexec with
  | nil _ => rfl
  | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
    dsimp [liftEvents]
    rw [finalTime_append, finalTime_stepEvents hstep.time_ge, ← hstep.time_eq]
    exact ih

theorem mmt_to_gta_finiteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hrun : MMT.FiniteRun M cfg₀ es cfg') :
    GeneralTimed.FiniteRun (toGeneralTimed M)
      (encodeConfig M cfg₀) (liftEvents 0 es) (encodeConfig M cfg') := by
  refine ⟨initialState_of_mmt_initial hrun.1 (clockRel_encodeConfig M cfg₀), ?_⟩
  rw [← hrun.1.2.1]
  exact mmt_to_gta_execution hrun.2 (clockRel_encodeConfig M cfg₀) (clockRel_encodeConfig M cfg')

/-- Lift an MMT execution together with a (possibly zero) trailing same-episode wait. -/
theorem mmt_and_idle_to_gta_execution {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg cfg' : MMT.Config State n} {sFinal : ClockState State n}
    {es : List (MMT.TimedAction Action)}
    (hexec : MMT.TimedExecution M cfg es cfg')
    (hidle : SameEpisodeIdle M cfg' sFinal) :
    GeneralTimed.Execution (toGeneralTimed M)
      (encodeConfig M cfg)
      (liftEvents cfg.time es ++ trailingEvents cfg'.time sFinal.now)
      sFinal ∧
    extractTimedActions cfg.time
      (liftEvents cfg.time es ++ trailingEvents cfg'.time sFinal.now) = es ∧
    finalTime cfg.time
      (liftEvents cfg.time es ++ trailingEvents cfg'.time sFinal.now) = sFinal.now := by
  have h1 : GeneralTimed.Execution (toGeneralTimed M)
      (encodeConfig M cfg) (liftEvents cfg.time es) (encodeConfig M cfg') :=
    mmt_to_gta_execution hexec (clockRel_encodeConfig M cfg) (clockRel_encodeConfig M cfg')
  have h2 : GeneralTimed.Execution (toGeneralTimed M)
      (encodeConfig M cfg') (trailingEvents cfg'.time sFinal.now) sFinal := by
    cases hidle with
    | inl heq =>
      rw [heq]
      have hnlt : ¬ cfg'.time < (encodeConfig M cfg').now := by
        dsimp [encodeConfig]
        linarith
      rw [trailingEvents_of_not_lt hnlt]
      exact GeneralTimed.Execution.nil _
    | inr hd =>
      obtain ⟨d, hdelay⟩ := hd
      have hlt : cfg'.time < sFinal.now := by
        have hnow := hdelay.now_eq
        dsimp [encodeConfig] at hnow
        linarith [hdelay.pos, hnow]
      rw [trailingEvents_of_lt hlt]
      have hd_eq : sFinal.now - cfg'.time = d := by
        have hnow := hdelay.now_eq
        dsimp [encodeConfig] at hnow
        linarith
      rw [hd_eq]
      exact gtaExecution_single hdelay
  refine ⟨gtaExecution_append h1 h2, ?_, ?_⟩
  · rw [extractTimedActions_append, extractTimedActions_liftEvents hexec,
      finalTime_liftEvents hexec, extractTimedActions_trailingEvents, List.append_nil]
  · rw [finalTime_append, finalTime_liftEvents hexec,
      finalTime_trailingEvents hidle.time_le]

theorem mmt_and_idle_to_gta_finiteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {sFinal : ClockState State n}
    {es : List (MMT.TimedAction Action)}
    (hrun : MMT.FiniteRun M cfg₀ es cfg')
    (hidle : SameEpisodeIdle M cfg' sFinal) :
    GeneralTimed.FiniteRun (toGeneralTimed M)
      (encodeConfig M cfg₀)
      (liftEvents 0 es ++ trailingEvents cfg'.time sFinal.now)
      sFinal ∧
    extractTimedActions 0
      (liftEvents 0 es ++ trailingEvents cfg'.time sFinal.now) = es ∧
    finalTime 0
      (liftEvents 0 es ++ trailingEvents cfg'.time sFinal.now) = sFinal.now := by
  obtain ⟨hexec, hext, hfin⟩ := mmt_and_idle_to_gta_execution hrun.2 hidle
  rw [hrun.1.2.1] at hexec hext hfin
  exact ⟨⟨initialState_of_mmt_initial hrun.1 (clockRel_encodeConfig M cfg₀), hexec⟩, hext, hfin⟩

/-- Backward finite translation from an arbitrary GTA execution starting at a
well-timed state idling in the same episode as `cfg`. -/
theorem gta_to_mmt_execution_from_idle {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg : MMT.Config State n} {s sFinal : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hwt : WellTimed M s)
    (hidle : SameEpisodeIdle M cfg s)
    (hexec : GeneralTimed.Execution (toGeneralTimed M) s events sFinal) :
    ∃ cfgFinal,
      MMT.TimedExecution M cfg (extractTimedActions s.now events) cfgFinal ∧
      SameEpisodeIdle M cfgFinal sFinal := by
  induction hexec generalizing cfg with
  | nil s =>
    exact ⟨cfg, MMT.TimedExecution.nil cfg, hidle⟩
  | @cons s t u ev tail hstep hrest ih =>
    cases ev with
    | wait d =>
      have hwt_t : WellTimed M t := DelayStep.preserves_wellTimed hwt hstep
      have hidle_t : SameEpisodeIdle M cfg t :=
        SameEpisodeIdle.trans_waitRel hidle (WaitRel.of_delay hstep)
      obtain ⟨cfgFinal, hmmt, hidleFinal⟩ := ih hwt_t hidle_t
      refine ⟨cfgFinal, ?_, hidleFinal⟩
      dsimp [extractTimedActions]
      rw [hstep.now_eq] at hmmt
      exact hmmt
    | act a =>
      have hwt_t : WellTimed M t := DiscreteStep.preserves_wellTimed hwt hstep
      let cfg₁ : MMT.Config State n := decodeConfig M t
      have hrel₁ : ClockRel M cfg₁ t := clockRel_decodeConfig hwt_t
      have hstepMMT : MMT.Step M cfg ⟨a, s.now⟩ cfg₁ :=
        (step_iff_waitRel_discrete M (clockRel_encodeConfig M cfg) hrel₁).mpr
          ⟨s, hidle, rfl, hstep⟩
      have hidle₁ : SameEpisodeIdle M cfg₁ t := ClockRel.toSameEpisodeIdle hrel₁
      obtain ⟨cfgFinal, hmmt, hidleFinal⟩ := ih hwt_t hidle₁
      refine ⟨cfgFinal, ?_, hidleFinal⟩
      dsimp [extractTimedActions]
      rw [hstep.now_eq] at hmmt
      exact MMT.TimedExecution.cons hstepMMT hmmt

/-- Backward translation from an arbitrary GTA execution starting at a well-timed state `s`. -/
theorem gta_to_mmt_execution {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s sFinal : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hwt : WellTimed M s)
    (hexec : GeneralTimed.Execution (toGeneralTimed M) s events sFinal) :
    ∃ cfgFinal,
      MMT.TimedExecution M (decodeConfig M s) (extractTimedActions s.now events) cfgFinal ∧
      SameEpisodeIdle M cfgFinal sFinal :=
  gta_to_mmt_execution_from_idle hwt
    (ClockRel.toSameEpisodeIdle (clockRel_decodeConfig hwt)) hexec

/-- Backward translation of an arbitrary finite GTA run to an MMT finite run
plus a (possibly zero) trailing same-episode wait. -/
theorem gta_to_mmt_finiteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sFinal : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sFinal) :
    ∃ cfg₀ cfgFinal,
      MMT.FiniteRun M cfg₀ (extractTimedActions 0 events) cfgFinal ∧
      SameEpisodeIdle M cfgFinal sFinal := by
  have hwt₀ : WellTimed M s₀ := InitialState.wellTimed hrun.1
  obtain ⟨cfgFinal, hmmt, hidle⟩ := gta_to_mmt_execution hwt₀ hrun.2
  rw [hrun.1.2.1] at hmmt
  exact ⟨decodeConfig M s₀, cfgFinal, ⟨InitialState.decode_initial hrun.1, hmmt⟩, hidle⟩

/-- Bidirectional finite correspondence between arbitrary GTA runs of `toGeneralTimed M`
and MMT finite runs followed by a same-episode trailing wait. -/
theorem finite_correspondence {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (es : List (MMT.TimedAction Action)) (T : Real) :
    (∃ s₀ events sFinal,
      GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sFinal ∧
      extractTimedActions 0 events = es ∧
      sFinal.now = T) ↔
    (∃ cfg₀ cfgFinal sFinal,
      MMT.FiniteRun M cfg₀ es cfgFinal ∧
      SameEpisodeIdle M cfgFinal sFinal ∧
      sFinal.now = T) := by
  constructor
  · intro h
    obtain ⟨s₀, events, sFinal, hrun, hext, hnow⟩ := h
    obtain ⟨cfg₀, cfgFinal, hmmt, hidle⟩ := gta_to_mmt_finiteRun hrun
    rw [hext] at hmmt
    exact ⟨cfg₀, cfgFinal, sFinal, hmmt, hidle, hnow⟩
  · intro h
    obtain ⟨cfg₀, cfgFinal, sFinal, hrun, hidle, hnow⟩ := h
    obtain ⟨hgta, hext, _⟩ := mmt_and_idle_to_gta_finiteRun hrun hidle
    exact ⟨encodeConfig M cfg₀, liftEvents 0 es ++ trailingEvents cfgFinal.time sFinal.now,
      sFinal, hgta, hext, hnow⟩

/-! ### Unbounded idling, admissibility, and wait-only infinite runs from the tail -/

theorem WellTimed.last_none_of_no_finite_task {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hwt : WellTimed M s) (hnoFin : ¬ MMT.HasEnabledFiniteTask M s.state) :
    ∀ c, s.last c = none := by
  intro c
  by_cases hen : MMT.taskEnabled M s.state c
  · rw [hwt.last_consistent c hen]
    cases hu : M.upper c with
    | none => rfl
    | some u => exact False.elim (hnoFin ⟨c, u, hen, hu⟩)
  · exact (hwt.disabled_canon c hen).2

/-- Unbounded same-episode idling from `cfg` is possible iff no enabled task has
a finite upper bound. -/
theorem unbounded_sameEpisodeIdle_iff_no_enabled_finite_task {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (cfg : MMT.Config State n) :
    (∀ T : Real, cfg.time ≤ T → ∃ s, SameEpisodeIdle M cfg s ∧ s.now = T) ↔
      ¬ MMT.HasEnabledFiniteTask M cfg.state := by
  constructor
  · intro hunb hfin
    obtain ⟨c, u, hen, hu⟩ := hfin
    by_cases hle : cfg.time ≤ cfg.start c + u
    · obtain ⟨s, hidle, hnow⟩ := hunb (cfg.start c + u + 1) (by linarith)
      cases hidle with
      | inl heq =>
        rw [heq] at hnow
        dsimp [encodeConfig] at hnow
        linarith
      | inr hd =>
        obtain ⟨d, hdelay⟩ := hd
        have hlast : (encodeConfig M cfg).last c = some (cfg.start c + u) := by
          rw [encodeConfig_last_enabled M cfg hen, hu]
          rfl
        have hlg := hdelay.last_guard c (cfg.start c + u) hlast
        linarith [hdelay.now_eq, hnow, hlg]
    · obtain ⟨s, hidle, hnow⟩ := hunb (cfg.time + 1) (by linarith)
      cases hidle with
      | inl heq =>
        rw [heq] at hnow
        dsimp [encodeConfig] at hnow
        linarith
      | inr hd =>
        obtain ⟨d, hdelay⟩ := hd
        have hlast : (encodeConfig M cfg).last c = some (cfg.start c + u) := by
          rw [encodeConfig_last_enabled M cfg hen, hu]
          rfl
        have hlg := hdelay.last_guard c (cfg.start c + u) hlast
        linarith [hdelay.now_eq, hnow, hlg, hle]
  · intro hnoFin T hle
    refine ⟨idleState M cfg T, sameEpisodeIdle_idleState hle ?_, rfl⟩
    intro c u hen hu
    exact False.elim (hnoFin ⟨c, u, hen, hu⟩)

/-- A well-timed clock state admits arbitrary positive delays iff no enabled task
has a finite upper bound. -/
theorem unbounded_delay_iff_no_enabled_finite_task {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hwt : WellTimed M s) :
    (∀ d : Real, 0 < d → ∃ s', DelayStep M s d s') ↔
      ¬ MMT.HasEnabledFiniteTask M s.state := by
  constructor
  · intro hunb hfin
    obtain ⟨c, u, hen, hu⟩ := hfin
    have hlast : s.last c = some (s.first c - M.lower c + u) := by
      rw [hwt.last_consistent c hen, hu]
      rfl
    let lim : Real := s.first c - M.lower c + u
    by_cases hle : s.now ≤ lim
    · obtain ⟨_, hdelay⟩ := hunb (lim - s.now + 1) (by linarith)
      have hlg := hdelay.last_guard c lim hlast
      linarith
    · obtain ⟨_, hdelay⟩ := hunb 1 (by linarith)
      have hlg := hdelay.last_guard c lim hlast
      linarith
  · intro hnoFin d hpos
    have hnone := hwt.last_none_of_no_finite_task hnoFin
    refine ⟨{ s with now := s.now + d }, ?_⟩
    exact
      { pos := hpos
        state_eq := rfl
        now_eq := rfl
        first_eq := rfl
        last_eq := rfl
        last_guard := by
          intro c u hlast
          rw [hnone c] at hlast
          cases hlast }

theorem finiteAdmissible_iff_unbounded_sameEpisodeIdle {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hrun : MMT.FiniteRun M cfg₀ es cfg') :
    MMT.FiniteAdmissible M cfg₀ es cfg' ↔
      ∀ T : Real, cfg'.time ≤ T → ∃ s, SameEpisodeIdle M cfg' s ∧ s.now = T := by
  constructor
  · intro hadm
    exact (unbounded_sameEpisodeIdle_iff_no_enabled_finite_task M cfg').mpr hadm.2
  · intro hunb
    exact ⟨hrun, (unbounded_sameEpisodeIdle_iff_no_enabled_finite_task M cfg').mp hunb⟩

/-- Extract a step-indexed state sequence witnessing any finite GTA execution. -/
theorem gtaExecution_exists_states {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s₀ sTail : S} {events : List (GeneralTimed.Event Act)}
    (hexec : GeneralTimed.Execution A s₀ events sTail) :
    ∃ states : Nat → S,
      states 0 = s₀ ∧
      states events.length = sTail ∧
      ∀ (k : Nat) (hk : k < events.length),
        GeneralTimed.Step A (states k) (events[k]'hk) (states (k + 1)) := by
  induction hexec with
  | nil s =>
    refine ⟨fun _ => s, rfl, rfl, ?_⟩
    intro k hk
    exact False.elim (Nat.not_lt_zero k hk)
  | @cons s t u ev tail hstep hrest ih =>
    obtain ⟨states', h0', hlen', hsteps'⟩ := ih
    let states : Nat → S := fun
      | 0 => s
      | k + 1 => states' k
    refine ⟨states, rfl, hlen', ?_⟩
    intro k hk
    cases k with
    | zero =>
      dsimp [states]
      rw [h0']
      exact hstep
    | succ k' =>
      dsimp [states]
      exact hsteps' k' (Nat.lt_of_succ_lt_succ hk)

/-- Partial sums of a wait-duration sequence. -/
def partialSum (dur : Nat → Real) : Nat → Real
  | 0 => 0
  | k + 1 => partialSum dur k + dur k

/-- Clock state after `m` wait steps of durations `dur 0, ..., dur (m - 1)` from `sTail`. -/
def idleTailState {State : Type} {n : Nat}
    (sTail : ClockState State n) (dur : Nat → Real) (m : Nat) : ClockState State n :=
  { sTail with now := sTail.now + partialSum dur m }

theorem idleTailState_zero {State : Type} {n : Nat}
    (sTail : ClockState State n) (dur : Nat → Real) :
    idleTailState sTail dur 0 = sTail :=
  ClockState.ext rfl (by dsimp [idleTailState, partialSum]; linarith) rfl rfl

theorem idleTailState_delayStep {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {sTail : ClockState State n}
    (hwt : WellTimed M sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) (m : Nat) :
    DelayStep M (idleTailState sTail dur m) (dur m) (idleTailState sTail dur (m + 1)) where
  pos := hpos m
  state_eq := rfl
  now_eq := by dsimp [idleTailState, partialSum]; linarith
  first_eq := rfl
  last_eq := rfl
  last_guard := by
    intro c u hlast
    dsimp [idleTailState] at hlast
    rw [hwt.last_none_of_no_finite_task hnoFin c] at hlast
    cases hlast

/-- Append a wait-only tail of positive durations `dur` to any finite GTA run
whose final state has no enabled finite-upper task, producing an `InfiniteRun`. -/
noncomputable def extendByWaits {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) :
    GeneralTimed.InfiniteRun (toGeneralTimed M) :=
  let hstates := gtaExecution_exists_states hrun.2
  let states := Classical.choose hstates
  let hspec := Classical.choose_spec hstates
  let N := events.length
  { state := fun k =>
      if k < N then states k else idleTailState sTail dur (k - N)
    event := fun k =>
      if hk : k < N then events[k]'hk else .wait (dur (k - N))
    initial := by
      by_cases h0 : 0 < N
      · have hstart : states 0 = s₀ := hspec.1
        rw [ite_eq_left h0, hstart]
        exact hrun.1
      · rw [ite_eq_right h0]
        have hN : N = 0 := by omega
        have hsub : 0 - N = 0 := by omega
        rw [hsub, idleTailState_zero]
        have heq : sTail = s₀ := by
          have h1 : states 0 = s₀ := hspec.1
          have h2 : states N = sTail := hspec.2.1
          rw [hN] at h2
          rw [← h2, h1]
        rw [heq]
        exact hrun.1
    step := by
      intro k
      have hwtTail : WellTimed M sTail := finiteRun_wellTimed hrun
      by_cases hk : k < N
      · rw [ite_eq_left hk, dite_eq_left hk]
        by_cases hk1 : k + 1 < N
        · rw [ite_eq_left hk1]
          exact hspec.2.2 k hk
        · rw [ite_eq_right hk1]
          have hEqN : k + 1 = N := by omega
          have hsub : k + 1 - N = 0 := by omega
          have hend : states N = sTail := hspec.2.1
          rw [hsub, idleTailState_zero, ← hend, ← hEqN]
          exact hspec.2.2 k hk
      · have hk1 : ¬ k + 1 < N := by omega
        rw [ite_eq_right hk, dite_eq_right hk, ite_eq_right hk1]
        have hsub : k + 1 - N = (k - N) + 1 := by omega
        rw [hsub]
        exact idleTailState_delayStep hwtTail hnoFin dur hpos (k - N) }

theorem infiniteRun_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (k : Nat) :
    WellTimed M (r.state k) := by
  induction k with
  | zero => exact InitialState.wellTimed r.initial
  | succ k ih =>
    have hstep := r.step k
    cases he : r.event k with
    | act a =>
      rw [he] at hstep
      exact DiscreteStep.preserves_wellTimed ih hstep
    | wait d =>
      rw [he] at hstep
      exact DelayStep.preserves_wellTimed ih hstep

theorem infiniteRun_now_eq_elapsed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (k : Nat) :
    (r.state k).now = GeneralTimed.elapsed r.event k := by
  induction k with
  | zero => exact r.initial.2.1
  | succ k ih =>
    have hstep := r.step k
    cases he : r.event k with
    | act a =>
      rw [he] at hstep
      have hdisc : DiscreteStep M (r.state k) a (r.state (k + 1)) := hstep
      dsimp [GeneralTimed.elapsed]
      rw [he]
      dsimp [GeneralTimed.Event.duration]
      linarith [hdisc.now_eq, ih]
    | wait d =>
      rw [he] at hstep
      have hdelay : DelayStep M (r.state k) d (r.state (k + 1)) := hstep
      dsimp [GeneralTimed.elapsed]
      rw [he]
      dsimp [GeneralTimed.Event.duration]
      linarith [hdelay.now_eq, ih]

theorem extendByWaits_prefix {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k)
    {k : Nat} (hk : k < events.length) :
    (extendByWaits hrun hnoFin dur hpos).event k = events[k]'hk := by
  dsimp [extendByWaits]
  exact dite_eq_left hk

theorem extendByWaits_tail {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) (m : Nat) :
    (extendByWaits hrun hnoFin dur hpos).event (events.length + m) = .wait (dur m) := by
  have hnk : ¬ events.length + m < events.length := by omega
  have hsub : events.length + m - events.length = m := by omega
  dsimp [extendByWaits]
  rw [dite_eq_right hnk, hsub]

theorem extendByWaits_state_tail {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) (m : Nat) :
    (extendByWaits hrun hnoFin dur hpos).state (events.length + m) =
      idleTailState sTail dur m := by
  have hnk : ¬ events.length + m < events.length := by omega
  have hsub : events.length + m - events.length = m := by omega
  dsimp [extendByWaits]
  rw [ite_eq_right hnk, hsub]

theorem extendByWaits_elapsed_tail {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) (m : Nat) :
    GeneralTimed.elapsed (extendByWaits hrun hnoFin dur hpos).event (events.length + m) =
      sTail.now + partialSum dur m := by
  rw [← infiniteRun_now_eq_elapsed, extendByWaits_state_tail]
  rfl

/-- `extendByWaits` yields an admissible (time-divergent) infinite GTA run iff
the appended wait durations have unbounded partial sums. -/
theorem extendByWaits_admissible_iff {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sTail : ClockState State n}
    {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sTail)
    (hnoFin : ¬ MMT.HasEnabledFiniteTask M sTail.state)
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k) :
    (extendByWaits hrun hnoFin dur hpos).Admissible ↔
      ∀ B : Real, ∃ m : Nat, B < partialSum dur m := by
  let r := extendByWaits hrun hnoFin dur hpos
  constructor
  · intro hadm B
    obtain ⟨k, hk⟩ := hadm (sTail.now + B)
    by_cases hle : k ≤ events.length
    · have hmono : GeneralTimed.elapsed r.event k ≤ GeneralTimed.elapsed r.event events.length :=
        r.elapsed_mono hle
      have hN : GeneralTimed.elapsed r.event events.length = sTail.now := by
        have h0 := extendByWaits_elapsed_tail hrun hnoFin dur hpos 0
        have hadd : events.length + 0 = events.length := by omega
        rw [hadd] at h0
        dsimp [partialSum] at h0
        linarith
      refine ⟨0, ?_⟩
      dsimp [partialSum]
      linarith
    · have hm : events.length + (k - events.length) = k := by omega
      have hel := extendByWaits_elapsed_tail hrun hnoFin dur hpos (k - events.length)
      rw [hm] at hel
      refine ⟨k - events.length, ?_⟩
      linarith
  · intro hunb bound
    obtain ⟨m, hm⟩ := hunb (bound - sTail.now)
    refine ⟨events.length + m, ?_⟩
    rw [extendByWaits_elapsed_tail]
    linarith

/-- Extract the finite prefix of length `m` starting at step `k` from an infinite
event sequence. -/
def prefixFrom {Action : Type} (event : Nat → GeneralTimed.Event Action) :
    Nat → Nat → List (GeneralTimed.Event Action)
  | _, 0 => []
  | k, m + 1 => event k :: prefixFrom event (k + 1) m

theorem prefixFrom_execution {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (k m : Nat) :
    GeneralTimed.Execution A (r.state k) (prefixFrom r.event k m) (r.state (k + m)) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero]
    exact GeneralTimed.Execution.nil (r.state k)
  | succ m ih =>
    have hrest : GeneralTimed.Execution A (r.state (k + 1))
        (prefixFrom r.event (k + 1) m) (r.state (k + (m + 1))) := by
      have heq : k + 1 + m = k + (m + 1) := by omega
      rw [← heq]
      exact ih (k + 1)
    exact GeneralTimed.Execution.cons (r.step k) hrest

theorem prefixFrom_eq_list {Action : Type}
    (events : List (GeneralTimed.Event Action))
    (event : Nat → GeneralTimed.Event Action)
    (heq : ∀ (k : Nat) (hk : k < events.length), event k = events[k]'hk) :
    prefixFrom event 0 events.length = events := by
  suffices ∀ (l : List (GeneralTimed.Event Action)) (k : Nat)
      (h : ∀ (j : Nat) (hj : j < l.length), event (k + j) = l[j]'hj),
      prefixFrom event k l.length = l by
    exact this events 0 (fun j hj => by simpa using heq j hj)
  intro l
  induction l with
  | nil =>
    intro _ _
    rfl
  | cons a tail ih =>
    intro k h
    dsimp [prefixFrom, List.length]
    have h0 : event k = a := by
      have := h 0 (Nat.zero_lt_succ tail.length)
      simpa using this
    rw [h0]
    congr 1
    apply ih (k + 1)
    intro j hj
    have h' := h (j + 1) (Nat.succ_lt_succ hj)
    have hadd : k + 1 + j = k + (j + 1) := by omega
    rw [hadd]
    exact h'

/-- Any finitely admissible MMT run extends, via any divergent positive wait
sequence `dur`, to an admissible wait-only-tail infinite GTA run whose prefix
extracts back to `es`. -/
theorem finiteAdmissible_to_admissible_waitOnly_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hadm : MMT.FiniteAdmissible M cfg₀ es cfg')
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k)
    (hunb : ∀ B : Real, ∃ m : Nat, B < partialSum dur m) :
    ∃ r : GeneralTimed.InfiniteRun (toGeneralTimed M),
      r.Admissible ∧
      prefixFrom r.event 0 (liftEvents 0 es).length = liftEvents 0 es ∧
      extractTimedActions 0 (prefixFrom r.event 0 (liftEvents 0 es).length) = es ∧
      (∀ m, r.event ((liftEvents 0 es).length + m) = .wait (dur m)) ∧
      SameEpisodeIdle M cfg' (r.state (liftEvents 0 es).length) := by
  have hgta := mmt_to_gta_finiteRun hadm.1
  have hnoFin : ¬ MMT.HasEnabledFiniteTask M (encodeConfig M cfg').state := hadm.2
  let r := extendByWaits hgta hnoFin dur hpos
  have hpref : prefixFrom r.event 0 (liftEvents 0 es).length = liftEvents 0 es :=
    prefixFrom_eq_list (liftEvents 0 es) r.event
      (fun k hk => extendByWaits_prefix hgta hnoFin dur hpos hk)
  refine ⟨r, (extendByWaits_admissible_iff hgta hnoFin dur hpos).mpr hunb, hpref, ?_, ?_, ?_⟩
  · rw [hpref, ← hadm.1.1.2.1]
    exact extractTimedActions_liftEvents hadm.1.2
  · exact extendByWaits_tail hgta hnoFin dur hpos
  · have hst := extendByWaits_state_tail hgta hnoFin dur hpos 0
    have hadd : (liftEvents 0 es).length + 0 = (liftEvents 0 es).length := by omega
    rw [hadd, idleTailState_zero] at hst
    rw [hst]
    exact ClockRel.toSameEpisodeIdle (clockRel_encodeConfig M cfg')

theorem waitOnly_tail_state_last_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (N : Nat)
    (hwaitTail : ∀ m, ∃ d, r.event (N + m) = .wait d) :
    ∀ m, (r.state (N + m)).state = (r.state N).state ∧
      (r.state (N + m)).last = (r.state N).last := by
  intro m
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨d, hd⟩ := hwaitTail m
    have hstep := r.step (N + m)
    rw [hd] at hstep
    have hdelay : DelayStep M (r.state (N + m)) d (r.state (N + m + 1)) := hstep
    have hadd : N + (m + 1) = N + m + 1 := by omega
    rw [hadd]
    exact ⟨hdelay.state_eq.trans ih.1, hdelay.last_eq.trans ih.2⟩

/-- Converse from the tail state: an admissible GTA infinite run that is
wait-only from index `N` onward must have no enabled finite-upper task at `N`. -/
theorem waitOnly_tail_admissible_no_finite_task {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (N : Nat)
    (hwaitTail : ∀ m, ∃ d, r.event (N + m) = .wait d)
    (hadm : r.Admissible) :
    ¬ MMT.HasEnabledFiniteTask M (r.state N).state := by
  intro hfin
  obtain ⟨c, u, hen, hu⟩ := hfin
  have hwtN : WellTimed M (r.state N) := infiniteRun_wellTimed r N
  have hlastN : (r.state N).last c = some ((r.state N).first c - M.lower c + u) := by
    rw [hwtN.last_consistent c hen, hu]
    rfl
  let lim : Real := (r.state N).first c - M.lower c + u
  obtain ⟨k, hk⟩ := hadm lim
  by_cases hle : k ≤ N
  · have hmono := r.elapsed_mono hle
    have hnowN := infiniteRun_now_eq_elapsed r N
    have hdl := hwtN.deadline_ok c lim hlastN
    linarith
  · have hm : N + (k - N) = k := by omega
    have hlastK : (r.state k).last c = some lim := by
      rw [← hm, (waitOnly_tail_state_last_eq r N hwaitTail (k - N)).2]
      exact hlastN
    have hwtK : WellTimed M (r.state k) := infiniteRun_wellTimed r k
    have hnowK := infiniteRun_now_eq_elapsed r k
    have hdl := hwtK.deadline_ok c lim hlastK
    linarith

/-- Any admissible GTA infinite run that becomes wait-only from index `N` onward
extracts its length-`N` prefix to a finitely admissible MMT run idling to `r.state N`. -/
theorem admissible_waitOnly_tail_to_finiteAdmissible {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (N : Nat)
    (hwaitTail : ∀ m, ∃ d, r.event (N + m) = .wait d)
    (hadm : r.Admissible) :
    ∃ cfg₀ cfgFinal,
      MMT.FiniteAdmissible M cfg₀ (extractTimedActions 0 (prefixFrom r.event 0 N)) cfgFinal ∧
      SameEpisodeIdle M cfgFinal (r.state N) := by
  have hfin : GeneralTimed.FiniteRun (toGeneralTimed M)
      (r.state 0) (prefixFrom r.event 0 N) (r.state N) := by
    refine ⟨r.initial, ?_⟩
    have hex := prefixFrom_execution r 0 N
    simpa using hex
  obtain ⟨cfg₀, cfgFinal, hrunMMT, hidle⟩ := gta_to_mmt_finiteRun hfin
  have hnoFin : ¬ MMT.HasEnabledFiniteTask M cfgFinal.state := by
    rw [← hidle.state_eq]
    exact waitOnly_tail_admissible_no_finite_task r N hwaitTail hadm
  exact ⟨cfg₀, cfgFinal, ⟨hrunMMT, hnoFin⟩, hidle⟩

end DistributedAlgorithms.IOA.MMTGeneralTimed
