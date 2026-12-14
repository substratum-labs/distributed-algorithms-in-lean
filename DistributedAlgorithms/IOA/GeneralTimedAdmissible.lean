import DistributedAlgorithms.IOA.GeneralTimedTrace
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Binary admissible timed trace projection and pasting for general timed automata,
following Lynch, *Distributed Algorithms*, §23.2.

An admissible timed trace is represented canonically by the finite, timestamp-ordered
list of visible action occurrences in each disjoint half-open unit time interval
`[n, n + 1)`. This representation preserves all visible occurrences, preserves tie order
at identical timestamps, and permits finitely many (including zero) visible actions.

Coherent witnessed executions are represented as endpoint-linked sequences of finite
executions, one per unit interval `[n, n + 1)`. We prove full equivalence between
ordinary admissible step-indexed `InfiniteRun`s and linked unit executions via
normalization (using a residual cursor and `delay_split`) and non-Zeno flattening
(using cumulative lengths and a successor cursor), and then lift finite projection and
`paste_timed_observation` coherently to the full binary admissible trace iff. -/

namespace DistributedAlgorithms.IOA.GeneralTimedAdmissible

open Classical

/-- Canonical representation of an admissible timed trace: for each `n : Nat`,
the ordered list of visible action occurrences with timestamps in `[n, n + 1)`. -/
abbrev UnitTimedTrace (Act : Type) := Nat → List (Act × Real)

/-- Componentwise projection of a unit-interval timed trace onto actions visible under `role`. -/
def projectUnitTrace {Act : Type} (role : Act → Role)
    (β : UnitTimedTrace Act) : UnitTimedTrace Act :=
  fun n => GeneralTimedTrace.projectTimedTrace role (β n)

/-- Concatenate the unit-interval traces covering `[0, 1), ..., [m - 1, m)`. -/
def concatUnitTrace {Act : Type} (β : UnitTimedTrace Act) : Nat → List (Act × Real)
  | 0 => []
  | m + 1 => concatUnitTrace β m ++ β m

/-- Well-formedness of a unit-interval timed trace for `role`: every unit bucket
`β n` is timestamp-ordered, contains only actions visible under `role`, and has all
timestamps in the half-open interval `[n, n + 1)`. -/
def WellFormedUnitTrace {Act : Type} (role : Act → Role) (β : UnitTimedTrace Act) : Prop :=
  ∀ n : Nat,
    GeneralTimedTrace.TimedOrdered (β n) ∧
    (∀ entry ∈ β n, GeneralTimed.visible role entry.1 = true) ∧
    (∀ entry ∈ β n, (n : Real) ≤ entry.2 ∧ entry.2 < ((n + 1 : Nat) : Real))

/-- A coherent sequence of endpoint-linked finite executions, where segment `n`
runs from `state n` to `state (n + 1)` over the time interval `[n, n + 1)` and
records all visible actions strictly before `n + 1`. -/
structure LinkedUnitExecution {S Act : Type} (A : GeneralTimed.Automaton S Act) where
  state : Nat → S
  events : Nat → List (GeneralTimed.Event Act)
  initial : A.initial (state 0)
  exec : ∀ n, GeneralTimed.Execution A (state n) (events n) (state (n + 1))
  endTime : ∀ n : Nat, (GeneralTimed.observe A.role (n : Real) (events n)).2 = ((n + 1 : Nat) : Real)
  strict : ∀ n : Nat, ∀ entry ∈ (GeneralTimed.observe A.role (n : Real) (events n)).1,
    entry.2 < ((n + 1 : Nat) : Real)

/-- The unit-interval visible timed trace produced by a linked unit execution. -/
def LinkedUnitExecution.trace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) : UnitTimedTrace Act :=
  fun n => (GeneralTimed.observe A.role (n : Real) (L.events n)).1

/-- A unit-interval trace is realized by some coherent linked unit execution of `A`. -/
def HasLinkedAdmissibleTrace {S Act : Type} (A : GeneralTimed.Automaton S Act)
    (β : UnitTimedTrace Act) : Prop :=
  ∃ L : LinkedUnitExecution A, L.trace = β

/-- A coherent sequence of endpoint-linked explicit finite execution paths, where
segment `n` runs from `state n` to `state (n + 1)` over the time interval `[n, n + 1)`
with explicit intermediate states and records all visible actions strictly before `n + 1`. -/
structure LinkedUnitPath {S Act : Type} (A : GeneralTimed.Automaton S Act) where
  state : Nat → S
  steps : Nat → List (GeneralTimed.Event Act × S)
  initial : A.initial (state 0)
  path : ∀ n, GeneralTimed.ExecutionPath A (state n) (steps n) (state (n + 1))
  endTime : ∀ n : Nat,
    (GeneralTimed.observe A.role (n : Real) (GeneralTimed.pathEvents (steps n))).2 =
      ((n + 1 : Nat) : Real)
  strict : ∀ n : Nat,
    ∀ entry ∈ (GeneralTimed.observe A.role (n : Real) (GeneralTimed.pathEvents (steps n))).1,
      entry.2 < ((n + 1 : Nat) : Real)

/-- Forget explicit intermediate states of a `LinkedUnitPath`, obtaining an ordinary
`LinkedUnitExecution` with identical boundary states and event lists. -/
def LinkedUnitPath.toLinkedUnitExecution {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) : LinkedUnitExecution A where
  state := L.state
  events n := GeneralTimed.pathEvents (L.steps n)
  initial := L.initial
  exec n := (L.path n).toExecution
  endTime := L.endTime
  strict := L.strict

/-- The unit-interval visible timed trace produced by a linked unit path. -/
def LinkedUnitPath.trace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) : UnitTimedTrace Act :=
  L.toLinkedUnitExecution.trace

/-! ### Elementary Helpers -/


private theorem natCast_succ_eq (n : Nat) : ((n + 1 : Nat) : Real) = (n : Real) + 1 := by
  rw [Nat.cast_add, Nat.cast_one]

private theorem natCast_lt_succ (n : Nat) : (n : Real) < ((n + 1 : Nat) : Real) := by
  rw [natCast_succ_eq]
  linarith

private def listAt {α : Type} : (l : List α) → (i : Nat) → i < l.length → α
  | a :: _, 0, _ => a
  | _ :: tail, i + 1, h => listAt tail i (Nat.lt_of_succ_lt_succ h)

private theorem listAt_eq_of_eq {α : Type} {l₁ l₂ : List α} {i₁ i₂ : Nat}
    (hl : l₁ = l₂) (hi : i₁ = i₂) (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length) :
    listAt l₁ i₁ h₁ = listAt l₂ i₂ h₂ := by
  subst hl
  subst hi
  rfl

private theorem take_succ_eq_append {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [listAt l i hi] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tail ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.take, listAt, List.cons_append]
      exact congrArg (List.cons a) (ih j (Nat.lt_of_succ_lt_succ hi))

private theorem execution_append {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t u : S} {es₁ es₂ : List (GeneralTimed.Event Act)}
    (h₁ : GeneralTimed.Execution A s es₁ t)
    (h₂ : GeneralTimed.Execution A t es₂ u) :
    GeneralTimed.Execution A s (es₁ ++ es₂) u := by
  induction h₁ with
  | nil _ => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

private theorem execution_exists_states {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) :
    ∃ st : Nat → S,
      st 0 = s ∧
      st events.length = t ∧
      ∀ i (hi : i < events.length),
        GeneralTimed.Step A (st i) (listAt events i hi) (st (i + 1)) := by
  induction run with
  | nil s =>
    refine ⟨fun _ => s, rfl, rfl, ?_⟩
    intro i hi
    cases hi
  | @cons s mid t ev tail step _ ih =>
    obtain ⟨st, h0, hend, hstep⟩ := ih
    refine ⟨fun i => match i with | 0 => s | j + 1 => st j, rfl, hend, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simpa [listAt, h0] using step
    | succ j =>
      exact hstep j (Nat.lt_of_succ_lt_succ hi)

private theorem observe_act_true {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (GeneralTimed.Event Act)) (h : GeneralTimed.visible role a = true) :
    GeneralTimed.observe role now (.act a :: tail) =
      ((a, now) :: (GeneralTimed.observe role now tail).1,
       (GeneralTimed.observe role now tail).2) := by
  simp [GeneralTimed.observe, h]

private theorem observe_act_false {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (GeneralTimed.Event Act)) (h : GeneralTimed.visible role a = false) :
    GeneralTimed.observe role now (.act a :: tail) =
      GeneralTimed.observe role now tail := by
  simp [GeneralTimed.observe, h]

private def totalDuration {Act : Type} : List (GeneralTimed.Event Act) → Real
  | [] => 0
  | ev :: tail => ev.duration + totalDuration tail

private theorem totalDuration_append {Act : Type}
    (l₁ l₂ : List (GeneralTimed.Event Act)) :
    totalDuration (l₁ ++ l₂) = totalDuration l₁ + totalDuration l₂ := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, totalDuration]
    linarith
  | cons ev tail ih =>
    simp only [List.cons_append, totalDuration, ih]
    linarith

private theorem observe_snd_eq {Act : Type} (role : Act → Role) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    (GeneralTimed.observe role now events).2 = now + totalDuration events := by
  induction events generalizing now with
  | nil =>
    simp only [GeneralTimed.observe, totalDuration]
    linarith
  | cons ev tail ih =>
    cases ev with
    | wait d =>
      simp only [GeneralTimed.observe, totalDuration, GeneralTimed.Event.duration]
      rw [ih (now + d)]
      linarith
    | act a =>
      cases hv : GeneralTimed.visible role a
      · rw [observe_act_false role now a tail hv, ih now]
        simp only [totalDuration, GeneralTimed.Event.duration]
        linarith
      · rw [observe_act_true role now a tail hv]
        dsimp only
        rw [ih now]
        simp only [totalDuration, GeneralTimed.Event.duration]
        linarith

private theorem observe_final_ge {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) (now : Real) :
    now ≤ (GeneralTimed.observe A.role now events).2 := by
  induction run generalizing now with
  | nil _ => exact le_refl now
  | @cons s mid t ev tail step _ ih =>
    cases ev with
    | wait d =>
      have hpos : 0 < d := A.delay_pos step
      have hih := ih (now + d)
      simp only [GeneralTimed.observe]
      linarith
    | act a =>
      cases hv : GeneralTimed.visible A.role a
      · rw [observe_act_false A.role now a tail hv]
        exact ih now
      · rw [observe_act_true A.role now a tail hv]
        exact ih now

private theorem observe_mem_bounds {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) (now : Real)
    {entry : Act × Real}
    (hmem : entry ∈ (GeneralTimed.observe A.role now events).1) :
    now ≤ entry.2 ∧ entry.2 ≤ (GeneralTimed.observe A.role now events).2 := by
  induction run generalizing now with
  | nil _ => cases hmem
  | @cons s mid t ev tail step tailRun ih =>
    cases ev with
    | wait d =>
      have hpos : 0 < d := A.delay_pos step
      simp only [GeneralTimed.observe] at hmem ⊢
      have hbounds := ih (now + d) hmem
      exact ⟨by linarith, hbounds.2⟩
    | act a =>
      cases hv : GeneralTimed.visible A.role a
      · rw [observe_act_false A.role now a tail hv] at hmem ⊢
        exact ih now hmem
      · rw [observe_act_true A.role now a tail hv] at hmem ⊢
        cases hmem with
        | head => exact ⟨le_refl now, observe_final_ge tailRun now⟩
        | tail _ hmem' => exact ih now hmem'

private theorem observe_append {Act : Type} (role : Act → Role) (now : Real)
    (l₁ l₂ : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe role now (l₁ ++ l₂) =
      ((GeneralTimed.observe role now l₁).1 ++
         (GeneralTimed.observe role (GeneralTimed.observe role now l₁).2 l₂).1,
       (GeneralTimed.observe role (GeneralTimed.observe role now l₁).2 l₂).2) := by
  induction l₁ generalizing now with
  | nil =>
    simp [GeneralTimed.observe]
  | cons ev tail ih =>
    cases ev with
    | wait d =>
      simp only [List.cons_append, GeneralTimed.observe]
      exact ih (now + d)
    | act a =>
      cases hv : GeneralTimed.visible role a
      · simp only [List.cons_append]
        rw [observe_act_false role now a (tail ++ l₂) hv,
            observe_act_false role now a tail hv]
        exact ih now
      · simp only [List.cons_append]
        rw [observe_act_true role now a (tail ++ l₂) hv,
            observe_act_true role now a tail hv]
        dsimp only
        rw [ih now]
        rfl

theorem LinkedUnitExecution.trace_wellFormed {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitExecution A) :
    WellFormedUnitTrace A.role L.trace := by
  intro n
  refine ⟨GeneralTimedTrace.observe_timedOrdered (L.exec n) (n : Real),
    GeneralTimedTrace.observe_all_visible A.role (n : Real) (L.events n), ?_⟩
  intro entry hmem
  exact ⟨(observe_mem_bounds (L.exec n) (n : Real) hmem).1, L.strict n entry hmem⟩

theorem projectUnitTrace_wellFormed {Act : Type} (role₁ role₂ : Act → Role)
    {β : UnitTimedTrace Act} (hwf : WellFormedUnitTrace role₁ β) :
    WellFormedUnitTrace role₂ (projectUnitTrace role₂ β) := by
  intro n
  refine ⟨List.Pairwise.filter _ (hwf n).1, ?_, ?_⟩
  · intro entry hmem
    exact (List.mem_filter.mp hmem).2
  · intro entry hmem
    exact (hwf n).2.2 entry (List.mem_filter.mp hmem).1

theorem projectTimedTrace_concatUnitTrace {Act : Type} (role : Act → Role)
    (β : UnitTimedTrace Act) (m : Nat) :
    GeneralTimedTrace.projectTimedTrace role (concatUnitTrace β m) =
      concatUnitTrace (projectUnitTrace role β) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [concatUnitTrace, GeneralTimedTrace.projectTimedTrace, List.filter_append]
    rw [← ih]
    rfl

/-! ### Bounded-Time Observations of Ordinary Infinite Runs -/

/-- Collect visible occurrences of `r` from step indices `0, ..., N - 1`
whose timestamps lie in `[lo, hi)`, preserving step order. -/
noncomputable def prefixObsInRange {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) : Nat → List (Act × Real)
  | 0 => []
  | N + 1 =>
      let prev := prefixObsInRange r lo hi N
      match r.observation N with
      | some entry =>
          if lo ≤ entry.2 ∧ entry.2 < hi then prev ++ [entry] else prev
      | none => prev

private theorem prefixObsInRange_succ {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat) :
    prefixObsInRange r lo hi (N + 1) =
      match r.observation N with
      | some entry =>
          if lo ≤ entry.2 ∧ entry.2 < hi then
            prefixObsInRange r lo hi N ++ [entry]
          else
            prefixObsInRange r lo hi N
      | none => prefixObsInRange r lo hi N := rfl

private theorem observation_some_eq {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) {k : Nat} {entry : Act × Real}
    (h : r.observation k = some entry) :
    entry.2 = GeneralTimed.elapsed r.event k ∧
      GeneralTimed.visible A.role entry.1 = true ∧
      r.event k = .act entry.1 := by
  unfold GeneralTimed.InfiniteRun.observation at h
  cases hk : r.event k with
  | wait d =>
    rw [hk] at h
    cases h
  | act a =>
    cases hv : GeneralTimed.visible A.role a
    · simp [hk, hv] at h
    · simp only [hk, hv, ite_true, Option.some.injEq] at h
      rw [← h]
      exact ⟨rfl, hv, rfl⟩

private theorem observation_wait {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) {k : Nat} {d : Real}
    (hk : r.event k = .wait d) :
    r.observation k = none := by
  simp [GeneralTimed.InfiniteRun.observation, hk]

private theorem prefixObsInRange_mem_bounds {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat)
    {entry : Act × Real} (hmem : entry ∈ prefixObsInRange r lo hi N) :
    lo ≤ entry.2 ∧ entry.2 < hi := by
  induction N with
  | zero => cases hmem
  | succ N ih =>
    rw [prefixObsInRange_succ] at hmem
    cases hobs : r.observation N with
    | none =>
      rw [hobs] at hmem
      exact ih hmem
    | some e =>
      rw [hobs] at hmem
      by_cases hcond : lo ≤ e.2 ∧ e.2 < hi
      · simp [hcond] at hmem
        rcases hmem with hprev | rfl
        · exact ih hprev
        · exact hcond
      · simp only [hcond, ite_false] at hmem
        exact ih hmem

private theorem prefixObsInRange_add_of_le_elapsed {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N d : Nat)
    (hN : hi ≤ GeneralTimed.elapsed r.event N) :
    prefixObsInRange r lo hi (N + d) = prefixObsInRange r lo hi N := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change prefixObsInRange r lo hi ((N + d) + 1) = prefixObsInRange r lo hi N
    rw [prefixObsInRange_succ]
    cases hobs : r.observation (N + d) with
    | none => exact ih
    | some entry =>
      have htime : entry.2 = GeneralTimed.elapsed r.event (N + d) :=
        (observation_some_eq r hobs).1
      have hmono : GeneralTimed.elapsed r.event N ≤ GeneralTimed.elapsed r.event (N + d) :=
        r.elapsed_mono (Nat.le_add_right N d)
      have hnot : ¬ (lo ≤ entry.2 ∧ entry.2 < hi) := by
        intro hcond
        linarith [hcond.2]
      simp only [hnot, ite_false]
      exact ih

/-- Prefix-independence: filtering visible occurrences in `[lo, hi)` produces the same
list from any prefix whose elapsed time has reached at least `hi`. -/
theorem prefixObsInRange_eq_of_le_elapsed {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) {N₁ N₂ : Nat}
    (h₁ : hi ≤ GeneralTimed.elapsed r.event N₁)
    (h₂ : hi ≤ GeneralTimed.elapsed r.event N₂) :
    prefixObsInRange r lo hi N₁ = prefixObsInRange r lo hi N₂ := by
  cases Nat.le_total N₁ N₂ with
  | inl hle =>
    have hadd : N₁ + (N₂ - N₁) = N₂ := Nat.add_sub_of_le hle
    rw [← hadd]
    exact (prefixObsInRange_add_of_le_elapsed r lo hi N₁ (N₂ - N₁) h₁).symm
  | inr hle =>
    have hadd : N₂ + (N₁ - N₂) = N₁ := Nat.add_sub_of_le hle
    rw [← hadd]
    exact prefixObsInRange_add_of_le_elapsed r lo hi N₂ (N₁ - N₂) h₂

private theorem prefixObsInRange_empty_of_lt {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (a : Nat)
    (h : ∀ j < a, ∀ entry, r.observation j = some entry → ¬ (lo ≤ entry.2 ∧ entry.2 < hi)) :
    prefixObsInRange r lo hi a = [] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [prefixObsInRange_succ]
    have hprev : prefixObsInRange r lo hi a = [] :=
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    cases hobs : r.observation a with
    | none => exact hprev
    | some entry =>
      have hnot := h a (Nat.lt_succ_self a) entry hobs
      simp only [hnot, ite_false]
      exact hprev

private theorem prefixObsInRange_split {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) {a b c : Real} (hab : a ≤ b) (hbc : b ≤ c) (N : Nat) :
    prefixObsInRange r a c N =
      prefixObsInRange r a b N ++ prefixObsInRange r b c N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prefixObsInRange_succ, prefixObsInRange_succ, prefixObsInRange_succ, ih]
    cases hobs : r.observation N with
    | none => rfl
    | some entry =>
      have htime : entry.2 = GeneralTimed.elapsed r.event N :=
        (observation_some_eq r hobs).1
      by_cases h1 : a ≤ entry.2 ∧ entry.2 < b
      · have h13 : a ≤ entry.2 ∧ entry.2 < c := ⟨h1.1, by linarith [h1.2]⟩
        have hbc_empty : prefixObsInRange r b c N = [] := by
          apply prefixObsInRange_empty_of_lt
          intro j hj e he
          have het : e.2 = GeneralTimed.elapsed r.event j := (observation_some_eq r he).1
          have hmono : GeneralTimed.elapsed r.event j ≤ GeneralTimed.elapsed r.event N :=
            r.elapsed_mono (Nat.le_of_lt hj)
          intro hcond
          linarith [h1.2, hcond.1]
        simp [h1, h13, not_le.mpr h1.2, hbc_empty]
      · by_cases h2 : b ≤ entry.2 ∧ entry.2 < c
        · have h13 : a ≤ entry.2 ∧ entry.2 < c := ⟨by linarith [h2.1], h2.2⟩
          simp [h2, h13, not_lt.mpr h2.1, List.append_assoc]
        · have h13 : ¬ (a ≤ entry.2 ∧ entry.2 < c) := by
            intro hcond
            cases lt_or_ge entry.2 b with
            | inl hlt => exact h1 ⟨hcond.1, hlt⟩
            | inr hge => exact h2 ⟨hge, hcond.2⟩
          simp [h1, h2, h13]

private theorem prefixObsInRange_filter_lt {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi₁ hi₂ : Real)
    (hle : hi₁ ≤ hi₂) (N : Nat) :
    prefixObsInRange r lo hi₁ N =
      (prefixObsInRange r lo hi₂ N).filter (fun e => if e.2 < hi₁ then true else false) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prefixObsInRange_succ, prefixObsInRange_succ, ih]
    cases hobs : r.observation N with
    | none => rfl
    | some e =>
      by_cases h1 : lo ≤ e.2 ∧ e.2 < hi₁
      · have h2 : lo ≤ e.2 ∧ e.2 < hi₂ := ⟨h1.1, by linarith [h1.2]⟩
        simp [h1, h2, List.filter_append]
      · by_cases h2 : lo ≤ e.2 ∧ e.2 < hi₂
        · have hnotlt : ¬ (e.2 < hi₁) := fun hlt => h1 ⟨h2.1, hlt⟩
          simp [h2, hnotlt, List.filter_append]
        · simp [h1, h2]

/-- The canonical unit-interval observation of an admissible `InfiniteRun`, computed
from any prefix whose elapsed time exceeds `n + 1`. -/
noncomputable def runUnitTrace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) : UnitTimedTrace Act :=
  fun n =>
    prefixObsInRange r (n : Real) ((n + 1 : Nat) : Real)
      (Classical.choose (hr ((n + 1 : Nat) : Real)))

/-- Any prefix reaching time at least `n + 1` computes `runUnitTrace r hr n`. -/
theorem runUnitTrace_eq_prefixObsInRange {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (n N : Nat)
    (hN : ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r.event N) :
    runUnitTrace r hr n = prefixObsInRange r (n : Real) ((n + 1 : Nat) : Real) N := by
  apply prefixObsInRange_eq_of_le_elapsed
  · exact le_of_lt (Classical.choose_spec (hr ((n + 1 : Nat) : Real)))
  · exact hN

/-- A unit-interval trace is realized by some admissible ordinary `InfiniteRun` of `A`. -/
def HasAdmissibleTrace {S Act : Type} (A : GeneralTimed.Automaton S Act)
    (β : UnitTimedTrace Act) : Prop :=
  ∃ (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible), runUnitTrace r hr = β

/-- For any integer horizon `m` and prefix reaching time `m`, the bounded-time
observation on `[0, m)` equals the concatenation of the first `m` unit buckets. -/
theorem prefixObsInRange_zero_nat {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (m N : Nat)
    (hN : (m : Real) ≤ GeneralTimed.elapsed r.event N) :
    prefixObsInRange r 0 (m : Real) N = concatUnitTrace (runUnitTrace r hr) m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero]
    apply prefixObsInRange_empty_of_lt
    intro _ _ entry _ hcond
    linarith [hcond.1, hcond.2]
  | succ m ih =>
    have hm_nonneg : (0 : Real) ≤ (m : Real) := by
      rw [← Nat.cast_zero]
      exact Nat.cast_le.mpr (Nat.zero_le m)
    have hm_le_succ : (m : Real) ≤ ((m + 1 : Nat) : Real) :=
      le_of_lt (natCast_lt_succ m)
    rw [prefixObsInRange_split r hm_nonneg hm_le_succ N]
    rw [ih (by linarith), ← runUnitTrace_eq_prefixObsInRange r hr m N hN]
    rfl

/-- Two admissible runs with the same unit-interval trace have identical ordered
bounded-time observations on `[0, T)` for every real horizon `T`. -/
theorem prefixObsInRange_zero_eq_of_unitTrace_eq {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    {r₁ : GeneralTimed.InfiniteRun A₁} (hr₁ : r₁.Admissible)
    {r₂ : GeneralTimed.InfiniteRun A₂} (hr₂ : r₂.Admissible)
    (heq : runUnitTrace r₁ hr₁ = runUnitTrace r₂ hr₂)
    (T : Real) {N₁ N₂ : Nat}
    (h₁ : T ≤ GeneralTimed.elapsed r₁.event N₁)
    (h₂ : T ≤ GeneralTimed.elapsed r₂.event N₂) :
    prefixObsInRange r₁ 0 T N₁ = prefixObsInRange r₂ 0 T N₂ := by
  obtain ⟨m, hm⟩ := exists_nat_gt T
  obtain ⟨M₁, hM₁⟩ := hr₁ (m : Real)
  obtain ⟨M₂, hM₂⟩ := hr₂ (m : Real)
  have hT_le_M₁ : T ≤ GeneralTimed.elapsed r₁.event M₁ := by linarith
  have hT_le_M₂ : T ≤ GeneralTimed.elapsed r₂.event M₂ := by linarith
  rw [prefixObsInRange_eq_of_le_elapsed r₁ 0 T h₁ hT_le_M₁,
      prefixObsInRange_eq_of_le_elapsed r₂ 0 T h₂ hT_le_M₂,
      prefixObsInRange_filter_lt r₁ 0 T (m : Real) (le_of_lt hm) M₁,
      prefixObsInRange_filter_lt r₂ 0 T (m : Real) (le_of_lt hm) M₂,
      prefixObsInRange_zero_nat r₁ hr₁ m M₁ (le_of_lt hM₁),
      prefixObsInRange_zero_nat r₂ hr₂ m M₂ (le_of_lt hM₂),
      heq]

/-! ### Slices of Infinite Runs -/

private def sliceEvents {Act : Type} (ev : Nat → GeneralTimed.Event Act) (a : Nat) :
    Nat → List (GeneralTimed.Event Act)
  | 0 => []
  | k + 1 => sliceEvents ev a k ++ [ev (a + k)]

private def sliceObs {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a : Nat) : Nat → List (Act × Real)
  | 0 => []
  | k + 1 =>
      let prev := sliceObs r a k
      match r.observation (a + k) with
      | some entry => prev ++ [entry]
      | none => prev

private theorem execution_sliceEvents {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a k : Nat) :
    GeneralTimed.Execution A (r.state a) (sliceEvents r.event a k) (r.state (a + k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    exact execution_append ih (.cons (r.step (a + k)) (.nil _))

private theorem observe_sliceEvents {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a k : Nat) :
    GeneralTimed.observe A.role (GeneralTimed.elapsed r.event a) (sliceEvents r.event a k) =
      (sliceObs r a k, GeneralTimed.elapsed r.event (a + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sliceEvents, sliceObs]
    rw [observe_append, ih]
    dsimp only
    cases hk : r.event (a + k) with
    | wait d =>
      have hobs : r.observation (a + k) = none := observation_wait r hk
      rw [hobs]
      simp only [GeneralTimed.observe, List.append_nil]
      apply Prod.ext
      · rfl
      · change GeneralTimed.elapsed r.event (a + k) + d =
          GeneralTimed.elapsed r.event (a + k) + (r.event (a + k)).duration
        rw [hk]
        rfl
    | act act =>
      cases hv : GeneralTimed.visible A.role act
      · have hobs : r.observation (a + k) = none := by
          simp [GeneralTimed.InfiniteRun.observation, hk, hv]
        rw [hobs]
        rw [observe_act_false A.role _ act [] hv]
        simp only [GeneralTimed.observe, List.append_nil]
        apply Prod.ext
        · rfl
        · change GeneralTimed.elapsed r.event (a + k) =
            GeneralTimed.elapsed r.event (a + k) + (r.event (a + k)).duration
          rw [hk]
          simp only [GeneralTimed.Event.duration]
          linarith
      · have hobs : r.observation (a + k) = some (act, GeneralTimed.elapsed r.event (a + k)) := by
          simp [GeneralTimed.InfiniteRun.observation, hk, hv]
        rw [hobs]
        rw [observe_act_true A.role _ act [] hv]
        simp only [GeneralTimed.observe]
        apply Prod.ext
        · rfl
        · change GeneralTimed.elapsed r.event (a + k) =
            GeneralTimed.elapsed r.event (a + k) + (r.event (a + k)).duration
          rw [hk]
          simp only [GeneralTimed.Event.duration]
          linarith

private theorem prefixObsInRange_eq_sliceObs {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (a k : Nat)
    (hbefore : ∀ j < a, ∀ entry, r.observation j = some entry →
      ¬ (lo ≤ entry.2 ∧ entry.2 < hi))
    (hinside : ∀ j, a ≤ j → j < a + k → ∀ entry, r.observation j = some entry →
      lo ≤ entry.2 ∧ entry.2 < hi) :
    prefixObsInRange r lo hi (a + k) = sliceObs r a k := by
  induction k with
  | zero =>
    exact prefixObsInRange_empty_of_lt r lo hi a hbefore
  | succ k ih =>
    change prefixObsInRange r lo hi ((a + k) + 1) = sliceObs r a (k + 1)
    rw [prefixObsInRange_succ]
    simp only [sliceObs]
    have hprev := ih (fun j h1 h2 => hinside j h1 (Nat.lt_succ_of_lt h2))
    rw [hprev]
    cases hobs : r.observation (a + k) with
    | none => rfl
    | some entry =>
      have hin := hinside (a + k) (Nat.le_add_right a k) (Nat.lt_succ_self (a + k)) entry hobs
      simp [hin]

private theorem sliceObs_mem {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) {a k j : Nat} {entry : Act × Real}
    (hj1 : a ≤ j) (hj2 : j < a + k) (hobs : r.observation j = some entry) :
    entry ∈ sliceObs r a k := by
  induction k with
  | zero =>
    exact False.elim (Nat.lt_irrefl a (Nat.lt_of_le_of_lt hj1 hj2))
  | succ k ih =>
    simp only [sliceObs]
    cases Nat.lt_or_ge j (a + k) with
    | inl hlt =>
      have hmem := ih hlt
      cases r.observation (a + k) with
      | none => exact hmem
      | some _ => exact List.mem_append.mpr (Or.inl hmem)
    | inr hge =>
      have hj_eq : j = a + k := Nat.le_antisymm (Nat.le_of_succ_le_succ hj2) hge
      rw [← hj_eq, hobs]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)

private theorem pathEvents_append {S Act : Type}
    (l₁ l₂ : List (GeneralTimed.Event Act × S)) :
    GeneralTimed.pathEvents (l₁ ++ l₂) =
      GeneralTimed.pathEvents l₁ ++ GeneralTimed.pathEvents l₂ := by
  simp [GeneralTimed.pathEvents]

private theorem pathEvents_length {S Act : Type}
    (steps : List (GeneralTimed.Event Act × S)) :
    (GeneralTimed.pathEvents steps).length = steps.length := by
  simp [GeneralTimed.pathEvents]

theorem executionPath_append {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t u : S} {l₁ l₂ : List (GeneralTimed.Event Act × S)}
    (h₁ : GeneralTimed.ExecutionPath A s l₁ t)
    (h₂ : GeneralTimed.ExecutionPath A t l₂ u) :
    GeneralTimed.ExecutionPath A s (l₁ ++ l₂) u := by
  induction h₁ with
  | nil _ => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

/-- Explicit step-and-successor-state slice of an `InfiniteRun` of length `k`
starting at step index `a`. -/
def slicePath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a : Nat) :
    Nat → List (GeneralTimed.Event Act × S)
  | 0 => []
  | k + 1 => slicePath r a k ++ [(r.event (a + k), r.state (a + k + 1))]

private theorem pathEvents_slicePath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a k : Nat) :
    GeneralTimed.pathEvents (slicePath r a k) = sliceEvents r.event a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [slicePath, sliceEvents, pathEvents_append, ih]
    rfl

theorem executionPath_slicePath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a k : Nat) :
    GeneralTimed.ExecutionPath A (r.state a) (slicePath r a k) (r.state (a + k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    exact executionPath_append ih (.cons (r.step (a + k)) (.nil _))

/-! ### Normalization: Arbitrary Admissible Infinite Runs to Linked Unit Executions -/

namespace Normalization

/-- A cursor inside an infinite run `r` at exact elapsed time `t`: either aligned at
step `idx` strictly before any discrete actions at time `t`, or partway through a
crossing delay at step `idx` with positive remaining duration `rem` to `r.state (idx + 1)`. -/
inductive RunCursor {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (t : Real) where
  | aligned (idx : Nat)
      (htime : GeneralTimed.elapsed r.event idx = t)
      (hbefore : ∀ j < idx, GeneralTimed.elapsed r.event j < t)
  | midWait (idx : Nat) (st : S) (rem : Real)
      (hpos : 0 < rem)
      (hlt : GeneralTimed.elapsed r.event idx < t)
      (hend : t + rem = GeneralTimed.elapsed r.event (idx + 1))
      (hdelay : A.delay st rem (r.state (idx + 1)))

def RunCursor.state {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} : RunCursor r t → S
  | .aligned idx _ _ => r.state idx
  | .midWait _ st _ _ _ _ _ => st

def RunCursor.idx {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} : RunCursor r t → Nat
  | .aligned idx _ _ => idx
  | .midWait idx _ _ _ _ _ _ => idx

def RunCursor.pos {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} : RunCursor r t → Nat × Option Real
  | .aligned idx _ _ => (idx, none)
  | .midWait idx _ rem _ _ _ _ => (idx, some rem)

theorem RunCursor.pos_fst {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} (c : RunCursor r t) :
    c.pos.1 = c.idx := by
  cases c <;> rfl

theorem RunCursor.elapsed_le {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} (c : RunCursor r t) :
    GeneralTimed.elapsed r.event c.idx ≤ t := by
  cases c with
  | aligned _ htime _ => exact le_of_eq htime
  | midWait _ _ _ _ hlt _ _ => exact le_of_lt hlt

theorem RunCursor.le_elapsed_succ {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real} (c : RunCursor r t) :
    t ≤ GeneralTimed.elapsed r.event (c.idx + 1) := by
  cases c with
  | aligned idx htime _ =>
    change t ≤ GeneralTimed.elapsed r.event (idx + 1)
    exact htime.ge.trans (r.elapsed_mono (Nat.le_succ idx))
  | midWait idx _ _ hpos _ hend _ =>
    change t ≤ GeneralTimed.elapsed r.event (idx + 1)
    linarith

theorem RunCursor.midWait_event_wait {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A} {t : Real}
    {idx : Nat} {rem : Real}
    (hpos : 0 < rem)
    (hlt : GeneralTimed.elapsed r.event idx < t)
    (hend : t + rem = GeneralTimed.elapsed r.event (idx + 1)) :
    ∃ d, r.event idx = .wait d ∧ rem < d := by
  cases hev : r.event idx with
  | act a =>
    have heq : GeneralTimed.elapsed r.event (idx + 1) =
        GeneralTimed.elapsed r.event idx := by
      simp only [GeneralTimed.elapsed, hev, GeneralTimed.Event.duration]
      linarith
    linarith
  | wait d =>
    refine ⟨d, rfl, ?_⟩
    have heq : GeneralTimed.elapsed r.event (idx + 1) =
        GeneralTimed.elapsed r.event idx + d := by
      simp only [GeneralTimed.elapsed, hev, GeneralTimed.Event.duration]
    linarith

def initialCursor {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) : RunCursor r ((0 : Nat) : Real) :=
  .aligned 0 (by rw [Nat.cast_zero]; rfl) (fun _ hj => False.elim (Nat.not_lt_zero _ hj))

/-- Exact source-execution walk relating a normalized finite path segment back to the
prescribed `InfiniteRun` `r`.
Coordinates `(j, none)` mark exact alignment at step index `j` with state `r.state j`;
coordinates `(j, some rem)` mark an intermediate point inside a wait at step index `j`
with positive remaining duration `rem` to `r.state (j + 1)`. -/
inductive SourceWalk {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) :
    (Nat × Option Real) → S → List (GeneralTimed.Event Act × S) →
    (Nat × Option Real) → S → Prop where
  | nil (p : Nat × Option Real) (s : S) :
      SourceWalk r p s [] p s
  | origStep {j : Nat} {pEnd : Nat × Option Real} {sEnd : S}
      {tail : List (GeneralTimed.Event Act × S)} :
      SourceWalk r (j + 1, none) (r.state (j + 1)) tail pEnd sEnd →
      SourceWalk r (j, none) (r.state j)
        ((r.event j, r.state (j + 1)) :: tail) pEnd sEnd
  | enterWaitSplit {j : Nat} {d e : Real} {u sEnd : S}
      {pEnd : Nat × Option Real} {tail : List (GeneralTimed.Event Act × S)} :
      r.event j = .wait d →
      0 < e → e < d →
      A.delay (r.state j) e u →
      A.delay u (d - e) (r.state (j + 1)) →
      SourceWalk r (j, some (d - e)) u tail pEnd sEnd →
      SourceWalk r (j, none) (r.state j)
        ((.wait e, u) :: tail) pEnd sEnd
  | contWaitSplit {j : Nat} {d rem e : Real} {s u sEnd : S}
      {pEnd : Nat × Option Real} {tail : List (GeneralTimed.Event Act × S)} :
      r.event j = .wait d →
      0 < e → e < rem → rem < d →
      A.delay s e u →
      A.delay u (rem - e) (r.state (j + 1)) →
      SourceWalk r (j, some (rem - e)) u tail pEnd sEnd →
      SourceWalk r (j, some rem) s
        ((.wait e, u) :: tail) pEnd sEnd
  | finishWait {j : Nat} {d rem : Real} {s sEnd : S}
      {pEnd : Nat × Option Real} {tail : List (GeneralTimed.Event Act × S)} :
      r.event j = .wait d →
      0 < rem → rem < d →
      A.delay s rem (r.state (j + 1)) →
      SourceWalk r (j + 1, none) (r.state (j + 1)) tail pEnd sEnd →
      SourceWalk r (j, some rem) s
        ((.wait rem, r.state (j + 1)) :: tail) pEnd sEnd

theorem SourceWalk.append {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A}
    {p₁ p₂ p₃ : Nat × Option Real} {s₁ s₂ s₃ : S}
    {l₁ l₂ : List (GeneralTimed.Event Act × S)}
    (w₁ : SourceWalk r p₁ s₁ l₁ p₂ s₂)
    (w₂ : SourceWalk r p₂ s₂ l₂ p₃ s₃) :
    SourceWalk r p₁ s₁ (l₁ ++ l₂) p₃ s₃ := by
  induction w₁ with
  | nil _ _ => exact w₂
  | origStep _ ih => exact .origStep (ih w₂)
  | enterWaitSplit hev hpos hlt hd₁ hd₂ _ ih =>
    exact .enterWaitSplit hev hpos hlt hd₁ hd₂ (ih w₂)
  | contWaitSplit hev hpos hlt hrem hd₁ hd₂ _ ih =>
    exact .contWaitSplit hev hpos hlt hrem hd₁ hd₂ (ih w₂)
  | finishWait hev hpos hrem hd _ ih =>
    exact .finishWait hev hpos hrem hd (ih w₂)

theorem SourceWalk.toExecutionPath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A}
    {p₁ p₂ : Nat × Option Real} {s₁ s₂ : S}
    {steps : List (GeneralTimed.Event Act × S)}
    (w : SourceWalk r p₁ s₁ steps p₂ s₂) :
    GeneralTimed.ExecutionPath A s₁ steps s₂ := by
  induction w with
  | nil _ s => exact .nil s
  | @origStep j _ _ _ _ ih => exact .cons (r.step j) ih
  | enterWaitSplit _ _ _ hd₁ _ _ ih => exact .cons hd₁ ih
  | contWaitSplit _ _ _ _ hd₁ _ _ ih => exact .cons hd₁ ih
  | finishWait _ _ _ hd _ ih => exact .cons hd ih

theorem SourceWalk.idx_le {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A}
    {p₁ p₂ : Nat × Option Real} {s₁ s₂ : S}
    {steps : List (GeneralTimed.Event Act × S)}
    (w : SourceWalk r p₁ s₁ steps p₂ s₂) :
    p₁.1 ≤ p₂.1 := by
  induction w with
  | nil _ _ => exact Nat.le_refl _
  | origStep _ ih => exact Nat.le_trans (Nat.le_succ _) ih
  | enterWaitSplit _ _ _ _ _ _ ih => exact ih
  | contWaitSplit _ _ _ _ _ _ _ ih => exact ih
  | finishWait _ _ _ _ _ ih => exact Nat.le_trans (Nat.le_succ _) ih

theorem SourceWalk.of_slicePath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (a k : Nat) :
    SourceWalk r (a, none) (r.state a) (slicePath r a k)
      (a + k, none) (r.state (a + k)) := by
  induction k with
  | zero => exact .nil _ _
  | succ k ih =>
    exact ih.append (.origStep (.nil _ _))

theorem SourceWalk.mem_origAct {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A}
    {p₁ p₂ : Nat × Option Real} {s₁ s₂ : S}
    {steps : List (GeneralTimed.Event Act × S)}
    (w : SourceWalk r p₁ s₁ steps p₂ s₂)
    {k : Nat} {a : Act}
    (hk1 : p₁.1 ≤ k) (hk2 : k < p₂.1) (hev : r.event k = .act a) :
    (.act a, r.state (k + 1)) ∈ steps := by
  induction w with
  | nil _ _ =>
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hk1 hk2))
  | @origStep j _ _ _ _ ih =>
    cases Nat.lt_or_ge j k with
    | inl hlt =>
      exact List.mem_cons_of_mem _ (ih hlt hk2)
    | inr hge =>
      have hjk : j = k := Nat.le_antisymm hk1 hge
      rw [hjk, hev]
      exact List.mem_cons_self
  | enterWaitSplit _ _ _ _ _ _ ih =>
    exact List.mem_cons_of_mem _ (ih hk1 hk2)
  | contWaitSplit _ _ _ _ _ _ _ ih =>
    exact List.mem_cons_of_mem _ (ih hk1 hk2)
  | @finishWait j _ _ _ _ _ _ hwait _ _ _ _ ih =>
    cases Nat.lt_or_ge j k with
    | inl hlt =>
      exact List.mem_cons_of_mem _ (ih hlt hk2)
    | inr hge =>
      have hjk : j = k := Nat.le_antisymm hk1 hge
      rw [hjk] at hwait
      rw [hwait] at hev
      cases hev

private theorem advanceAlignedPath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible)
    {t t' : Real} (hlt : t < t')
    (idx : Nat)
    (htime : GeneralTimed.elapsed r.event idx = t)
    (hbefore : ∀ j < idx, GeneralTimed.elapsed r.event j < t) :
    ∃ (c' : RunCursor r t') (steps : List (GeneralTimed.Event Act × S)),
      GeneralTimed.ExecutionPath A (r.state idx) steps c'.state ∧
      SourceWalk r (idx, none) (r.state idx) steps c'.pos c'.state ∧
      ∀ N, t' ≤ GeneralTimed.elapsed r.event N →
        GeneralTimed.observe A.role t (GeneralTimed.pathEvents steps) =
          (prefixObsInRange r t t' N, t') := by
  have hex : ∃ k, t' ≤ GeneralTimed.elapsed r.event k := by
    obtain ⟨k, hk⟩ := hr t'
    exact ⟨k, le_of_lt hk⟩
  let kEnd := Nat.find hex
  have hkEnd_ge : t' ≤ GeneralTimed.elapsed r.event kEnd :=
    Nat.find_spec hex
  have hkEnd_min : ∀ j < kEnd, GeneralTimed.elapsed r.event j < t' := by
    intro j hj
    have hnot := Nat.find_min hex hj
    cases lt_or_ge (GeneralTimed.elapsed r.event j) t' with
    | inl hltj => exact hltj
    | inr hgej => exact False.elim (hnot hgej)
  have hidx_lt : idx < kEnd := by
    cases Nat.lt_or_ge idx kEnd with
    | inl h => exact h
    | inr hge =>
      have hmono := r.elapsed_mono hge
      linarith
  have hkEnd_pos : 1 ≤ kEnd := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx_lt
  let m := kEnd - 1
  have hkEnd_eq : kEnd = m + 1 := (Nat.sub_add_cancel hkEnd_pos).symm
  rw [hkEnd_eq] at hkEnd_ge hkEnd_min hidx_lt
  have hm_ge : idx ≤ m := Nat.le_of_succ_le_succ hidx_lt
  have hm_lt : GeneralTimed.elapsed r.event m < t' := hkEnd_min m (Nat.lt_succ_self m)
  cases hstepm : r.event m with
  | act a =>
    have heq : GeneralTimed.elapsed r.event (m + 1) = GeneralTimed.elapsed r.event m := by
      simp only [GeneralTimed.elapsed, hstepm, GeneralTimed.Event.duration]
      linarith
    linarith
  | wait d =>
    have hdelaym : A.delay (r.state m) d (r.state (m + 1)) := by
      have hs := r.step m
      rw [hstepm] at hs
      exact hs
    have helap_m1 : GeneralTimed.elapsed r.event (m + 1) =
        GeneralTimed.elapsed r.event m + d := by
      simp only [GeneralTimed.elapsed, hstepm, GeneralTimed.Event.duration]
    let len := m - idx
    have hlen_eq : idx + len = m := Nat.add_sub_of_le hm_ge
    have hpref_path : GeneralTimed.ExecutionPath A (r.state idx)
        (slicePath r idx len) (r.state m) := by
      have hp := executionPath_slicePath r idx len
      rw [hlen_eq] at hp
      exact hp
    have hpref_walk : SourceWalk r (idx, none) (r.state idx)
        (slicePath r idx len) (m, none) (r.state m) := by
      have hw := SourceWalk.of_slicePath r idx len
      rw [hlen_eq] at hw
      exact hw
    have hpref_obs : GeneralTimed.observe A.role t
        (GeneralTimed.pathEvents (slicePath r idx len)) =
        (sliceObs r idx len, GeneralTimed.elapsed r.event m) := by
      rw [pathEvents_slicePath]
      have ho := observe_sliceEvents r idx len
      rw [htime, hlen_eq] at ho
      exact ho
    have hobs_eq : ∀ N, t' ≤ GeneralTimed.elapsed r.event N →
        sliceObs r idx len = prefixObsInRange r t t' N := by
      intro N hN
      have h1 : prefixObsInRange r t t' N = prefixObsInRange r t t' (m + 1) :=
        prefixObsInRange_eq_of_le_elapsed r t t' hN hkEnd_ge
      have h2 : prefixObsInRange r t t' (m + 1) = prefixObsInRange r t t' m := by
        rw [prefixObsInRange_succ, observation_wait r hstepm]
      rw [h1, h2, ← hlen_eq]
      symm
      apply prefixObsInRange_eq_sliceObs
      · intro j hj entry hentry
        have hjt := (observation_some_eq r hentry).1
        have hjlt := hbefore j hj
        intro hcond
        linarith [hcond.1]
      · intro j hj1 hj2 entry hentry
        have hjt := (observation_some_eq r hentry).1
        have hlo : t ≤ GeneralTimed.elapsed r.event j := by
          rw [← htime]
          exact r.elapsed_mono hj1
        have hjm : j < m := by rw [← hlen_eq]; exact hj2
        have hhi : GeneralTimed.elapsed r.event j < t' :=
          hkEnd_min j (Nat.lt_succ_of_lt hjm)
        exact ⟨by linarith, by linarith⟩
    cases lt_or_ge t' (GeneralTimed.elapsed r.event (m + 1)) with
    | inl hsplit =>
      let e := t' - GeneralTimed.elapsed r.event m
      have he_pos : 0 < e := by dsimp only [e]; linarith
      have he_lt : e < d := by dsimp only [e]; linarith
      obtain ⟨u, hdu₁, hdu₂⟩ := A.delay_split hdelaym he_pos he_lt
      let c' : RunCursor r t' :=
        .midWait m u (d - e) (by linarith) hm_lt (by dsimp only [e]; linarith) hdu₂
      refine ⟨c', slicePath r idx len ++ [(.wait e, u)], ?_, ?_, ?_⟩
      · exact executionPath_append hpref_path (.cons hdu₁ (.nil _))
      · exact hpref_walk.append
          (.enterWaitSplit hstepm he_pos he_lt hdu₁ hdu₂ (.nil _ _))
      · intro N hN
        rw [pathEvents_append, observe_append, hpref_obs]
        simp only [GeneralTimed.pathEvents, List.map, GeneralTimed.observe, List.append_nil]
        apply Prod.ext
        · exact hobs_eq N hN
        · dsimp only [e]
          linarith
    | inr hge =>
      have heq_end : GeneralTimed.elapsed r.event (m + 1) = t' := by linarith
      let c' : RunCursor r t' := .aligned (m + 1) heq_end hkEnd_min
      refine ⟨c', slicePath r idx len ++ [(.wait d, r.state (m + 1))], ?_, ?_, ?_⟩
      · exact executionPath_append hpref_path (.cons hdelaym (.nil _))
      · have htail_walk : SourceWalk r (m, none) (r.state m)
            [(.wait d, r.state (m + 1))] (m + 1, none) (r.state (m + 1)) := by
          rw [← hstepm]
          exact .origStep (.nil _ _)
        exact hpref_walk.append htail_walk
      · intro N hN
        rw [pathEvents_append, observe_append, hpref_obs]
        simp only [GeneralTimed.pathEvents, List.map, GeneralTimed.observe, List.append_nil]
        apply Prod.ext
        · exact hobs_eq N hN
        · linarith

theorem advanceCursorPath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible)
    {t t' : Real} (hlt : t < t') (c : RunCursor r t) :
    ∃ (c' : RunCursor r t') (steps : List (GeneralTimed.Event Act × S)),
      GeneralTimed.ExecutionPath A c.state steps c'.state ∧
      SourceWalk r c.pos c.state steps c'.pos c'.state ∧
      ∀ N, t' ≤ GeneralTimed.elapsed r.event N →
        GeneralTimed.observe A.role t (GeneralTimed.pathEvents steps) =
          (prefixObsInRange r t t' N, t') := by
  cases c with
  | aligned idx htime hbefore =>
    exact advanceAlignedPath r hr hlt idx htime hbefore
  | midWait idx st rem hpos hlt_idx hend hdelay =>
    obtain ⟨d, hwait, hrem_lt⟩ := RunCursor.midWait_event_wait hpos hlt_idx hend
    have hgap_empty : ∀ s₁ s₂ N, t ≤ s₁ → s₂ ≤ GeneralTimed.elapsed r.event (idx + 1) →
        s₂ ≤ GeneralTimed.elapsed r.event N →
        prefixObsInRange r s₁ s₂ N = [] := by
      intro s₁ s₂ N hs₁ hs₂ hN
      rw [prefixObsInRange_eq_of_le_elapsed r s₁ s₂ hN hs₂]
      apply prefixObsInRange_empty_of_lt
      intro j hj entry hentry
      have hjt := (observation_some_eq r hentry).1
      have hjle : j ≤ idx := Nat.le_of_succ_le_succ hj
      have hmono := r.elapsed_mono hjle
      intro hcond
      linarith [hcond.1]
    cases lt_or_ge t' (t + rem) with
    | inl hlt_rem =>
      let e := t' - t
      have he_pos : 0 < e := by dsimp only [e]; linarith
      have he_lt : e < rem := by dsimp only [e]; linarith
      obtain ⟨u, hdu₁, hdu₂⟩ := A.delay_split hdelay he_pos he_lt
      let c' : RunCursor r t' :=
        .midWait idx u (rem - e) (by linarith) (by linarith) (by dsimp only [e]; linarith) hdu₂
      refine ⟨c', [(.wait e, u)], .cons hdu₁ (.nil _),
        .contWaitSplit hwait he_pos he_lt hrem_lt hdu₁ hdu₂ (.nil _ _), ?_⟩
      intro N hN
      have hempty := hgap_empty t t' N (le_refl t) (by linarith) hN
      rw [hempty]
      simp only [GeneralTimed.pathEvents, List.map, GeneralTimed.observe]
      apply Prod.ext
      · rfl
      · dsimp only [e]
        linarith
    | inr hge_rem =>
      cases lt_or_ge (t + rem) t' with
      | inl hgt_rem =>
        have hbefore₁ : ∀ j < idx + 1, GeneralTimed.elapsed r.event j < t + rem := by
          intro j hj
          have hjle : j ≤ idx := Nat.le_of_succ_le_succ hj
          have hmono := r.elapsed_mono hjle
          linarith
        obtain ⟨c', tail, htail_path, htail_walk, htail_obs⟩ :=
          advanceAlignedPath r hr hgt_rem (idx + 1) hend.symm hbefore₁
        refine ⟨c', (.wait rem, r.state (idx + 1)) :: tail, .cons hdelay htail_path,
          .finishWait hwait hpos hrem_lt hdelay htail_walk, ?_⟩
        intro N hN
        change GeneralTimed.observe A.role (t + rem) (GeneralTimed.pathEvents tail) = _
        rw [htail_obs N hN]
        have hsplit := prefixObsInRange_split r (by linarith : t ≤ t + rem)
          (le_of_lt hgt_rem) N
        have hempty := hgap_empty t (t + rem) N (le_refl t) (by linarith) (by linarith)
        rw [hsplit, hempty]
        rfl
      | inr hle_rem =>
        have heq_rem : t + rem = t' := by linarith
        have hbefore₁ : ∀ j < idx + 1, GeneralTimed.elapsed r.event j < t' := by
          intro j hj
          have hjle : j ≤ idx := Nat.le_of_succ_le_succ hj
          have hmono := r.elapsed_mono hjle
          linarith
        let c' : RunCursor r t' := .aligned (idx + 1) (by linarith) hbefore₁
        refine ⟨c', [(.wait rem, r.state (idx + 1))], .cons hdelay (.nil _),
          .finishWait hwait hpos hrem_lt hdelay (.nil _ _), ?_⟩
        intro N hN
        have hempty := hgap_empty t t' N (le_refl t) (by linarith) hN
        rw [hempty]
        simp only [GeneralTimed.pathEvents, List.map, GeneralTimed.observe]
        apply Prod.ext
        · rfl
        · exact heq_rem

theorem advanceCursor {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible)
    {t t' : Real} (hlt : t < t') (c : RunCursor r t) :
    ∃ (c' : RunCursor r t') (events : List (GeneralTimed.Event Act)),
      GeneralTimed.Execution A c.state events c'.state ∧
      ∀ N, t' ≤ GeneralTimed.elapsed r.event N →
        GeneralTimed.observe A.role t events = (prefixObsInRange r t t' N, t') := by
  obtain ⟨c', steps, hpath, _, hobs⟩ := advanceCursorPath r hr hlt c
  exact ⟨c', GeneralTimed.pathEvents steps, hpath.toExecution, hobs⟩

noncomputable def cursorSeq {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (n : Nat) → RunCursor r (n : Real)
  | 0 => initialCursor r
  | n + 1 =>
      Classical.choose (advanceCursorPath r hr (natCast_lt_succ n) (cursorSeq r hr n))

private noncomputable def normSteps {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (n : Nat) :
    List (GeneralTimed.Event Act × S) :=
  Classical.choose
    (Classical.choose_spec (advanceCursorPath r hr (natCast_lt_succ n) (cursorSeq r hr n)))

private theorem normSteps_spec {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (n : Nat) :
    GeneralTimed.ExecutionPath A (cursorSeq r hr n).state (normSteps r hr n)
        (cursorSeq r hr (n + 1)).state ∧
    SourceWalk r (cursorSeq r hr n).pos (cursorSeq r hr n).state (normSteps r hr n)
        (cursorSeq r hr (n + 1)).pos (cursorSeq r hr (n + 1)).state ∧
    ∀ N, ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r.event N →
      GeneralTimed.observe A.role (n : Real) (GeneralTimed.pathEvents (normSteps r hr n)) =
        (prefixObsInRange r (n : Real) ((n + 1 : Nat) : Real) N, ((n + 1 : Nat) : Real)) :=
  Classical.choose_spec
    (Classical.choose_spec (advanceCursorPath r hr (natCast_lt_succ n) (cursorSeq r hr n)))

/-- Normalize an arbitrary admissible `InfiniteRun` into an endpoint-linked sequence
of explicit unit-duration execution paths preserving all original actions, states,
and unit-interval observations (splitting only waits that cross integer times). -/
noncomputable def normalizeRunPath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) : LinkedUnitPath A where
  state n := (cursorSeq r hr n).state
  steps n := normSteps r hr n
  initial := r.initial
  path n := (normSteps_spec r hr n).1
  endTime n := by
    have hN : ((n + 1 : Nat) : Real) ≤
        GeneralTimed.elapsed r.event (Classical.choose (hr ((n + 1 : Nat) : Real))) :=
      le_of_lt (Classical.choose_spec (hr ((n + 1 : Nat) : Real)))
    exact congrArg Prod.snd ((normSteps_spec r hr n).2.2 _ hN)
  strict n entry hmem := by
    have hN : ((n + 1 : Nat) : Real) ≤
        GeneralTimed.elapsed r.event (Classical.choose (hr ((n + 1 : Nat) : Real))) :=
      le_of_lt (Classical.choose_spec (hr ((n + 1 : Nat) : Real)))
    have hfst := congrArg Prod.fst ((normSteps_spec r hr n).2.2 _ hN)
    rw [hfst] at hmem
    exact (prefixObsInRange_mem_bounds r (n : Real) ((n + 1 : Nat) : Real) _ hmem).2

theorem normalizeRunPath_state_zero {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (normalizeRunPath r hr).state 0 = r.state 0 :=
  rfl

theorem normalizeRunPath_trace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (normalizeRunPath r hr).trace = runUnitTrace r hr := by
  funext n
  have hN : ((n + 1 : Nat) : Real) ≤
      GeneralTimed.elapsed r.event (Classical.choose (hr ((n + 1 : Nat) : Real))) :=
    le_of_lt (Classical.choose_spec (hr ((n + 1 : Nat) : Real)))
  exact congrArg Prod.fst ((normSteps_spec r hr n).2.2 _ hN)

theorem normalizeRunPath_sourceWalk {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (n : Nat) :
    SourceWalk r (cursorSeq r hr n).pos ((normalizeRunPath r hr).state n)
      ((normalizeRunPath r hr).steps n)
      (cursorSeq r hr (n + 1)).pos ((normalizeRunPath r hr).state (n + 1)) :=
  (normSteps_spec r hr n).2.1

theorem cursorSeq_pos_zero {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (cursorSeq r hr 0).pos = (0, none) :=
  rfl

theorem cursorSeq_cofinal {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (k : Nat) :
    ∃ n : Nat, k < (cursorSeq r hr n).pos.1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (GeneralTimed.elapsed r.event (k + 1))
  refine ⟨n, ?_⟩
  rw [RunCursor.pos_fst]
  cases Nat.lt_or_ge k (cursorSeq r hr n).idx with
  | inl hlt => exact hlt
  | inr hge =>
    have hsucc : (cursorSeq r hr n).idx + 1 ≤ k + 1 := Nat.succ_le_succ hge
    have hmono := r.elapsed_mono hsucc
    have hle := (cursorSeq r hr n).le_elapsed_succ
    linarith

/-- Normalize an arbitrary admissible `InfiniteRun` into an endpoint-linked sequence
of unit-duration finite executions with the exact same unit-interval observations. -/
noncomputable def normalizeRun {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) : LinkedUnitExecution A :=
  (normalizeRunPath r hr).toLinkedUnitExecution

theorem normalizeRun_trace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (normalizeRun r hr).trace = runUnitTrace r hr :=
  normalizeRunPath_trace r hr

end Normalization


/-! ### Flattening: Linked Unit Executions to Admissible Infinite Runs -/

namespace Flattening

private def cumLen (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumLen len n + len n

private theorem cumLen_mono {len : Nat → Nat} {m n : Nat} (h : m ≤ n) :
    cumLen len m ≤ cumLen len n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private def nextPos (len : Nat → Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.2 + 1 < len p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private def locate (len : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => nextPos len (locate len k)

private theorem locate_spec {len : Nat → Nat} (hlen : ∀ n, 0 < len n) (k : Nat) :
    (locate len k).2 < len (locate len k).1 ∧
    cumLen len (locate len k).1 + (locate len k).2 = k := by
  induction k with
  | zero =>
    exact ⟨hlen 0, rfl⟩
  | succ k ih =>
    obtain ⟨hoff, hsum⟩ := ih
    simp only [locate, nextPos]
    by_cases hlt : (locate len k).2 + 1 < len (locate len k).1
    · simp only [hlt, ite_true]
      exact ⟨trivial, by rw [← Nat.add_assoc, hsum]⟩
    · simp only [hlt, ite_false]
      have heq : (locate len k).2 + 1 = len (locate len k).1 :=
        Nat.le_antisymm hoff (Nat.le_of_not_lt hlt)
      refine ⟨hlen _, ?_⟩
      simp only [cumLen, Nat.add_zero]
      rw [← heq, ← Nat.add_assoc, hsum]

private theorem locate_unique {len : Nat → Nat} (hlen : ∀ n, 0 < len n)
    {k seg off : Nat} (hoff : off < len seg) (hsum : cumLen len seg + off = k) :
    locate len k = (seg, off) := by
  obtain ⟨hoff', hsum'⟩ := locate_spec hlen k
  have hseg : (locate len k).1 = seg := by
    cases Nat.lt_or_ge (locate len k).1 seg with
    | inl hlt =>
      have h1 : cumLen len (locate len k).1 + (locate len k).2 <
          cumLen len ((locate len k).1 + 1) :=
        Nat.add_lt_add_left hoff' _
      have h2 : cumLen len ((locate len k).1 + 1) ≤ cumLen len seg :=
        cumLen_mono hlt
      have h3 : cumLen len seg ≤ cumLen len seg + off := Nat.le_add_right _ _
      have hcontra : k < k := by
        calc k = cumLen len (locate len k).1 + (locate len k).2 := hsum'.symm
          _ < cumLen len ((locate len k).1 + 1) := h1
          _ ≤ cumLen len seg := h2
          _ ≤ cumLen len seg + off := h3
          _ = k := hsum
      exact False.elim (Nat.lt_irrefl k hcontra)
    | inr hge =>
      cases Nat.lt_or_ge seg (locate len k).1 with
      | inl hgt =>
        have h1 : cumLen len seg + off < cumLen len (seg + 1) :=
          Nat.add_lt_add_left hoff _
        have h2 : cumLen len (seg + 1) ≤ cumLen len (locate len k).1 :=
          cumLen_mono hgt
        have h3 : cumLen len (locate len k).1 ≤
            cumLen len (locate len k).1 + (locate len k).2 := Nat.le_add_right _ _
        have hcontra : k < k := by
          calc k = cumLen len seg + off := hsum.symm
            _ < cumLen len (seg + 1) := h1
            _ ≤ cumLen len (locate len k).1 := h2
            _ ≤ cumLen len (locate len k).1 + (locate len k).2 := h3
            _ = k := hsum'
        exact False.elim (Nat.lt_irrefl k hcontra)
      | inr hle =>
        exact Nat.le_antisymm hle hge
  have hoff_eq : (locate len k).2 = off := by
    rw [hseg] at hsum'
    exact Nat.add_left_cancel (hsum'.trans hsum.symm)
  exact Prod.ext hseg hoff_eq

private theorem linked_len_pos {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n : Nat) : 0 < (L.events n).length := by
  cases hev : L.events n with
  | nil =>
    have hend := L.endTime n
    rw [hev] at hend
    simp only [GeneralTimed.observe] at hend
    rw [natCast_succ_eq] at hend
    linarith
  | cons _ _ =>
    exact Nat.zero_lt_succ _

private noncomputable def segState {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n : Nat) : Nat → S :=
  Classical.choose (execution_exists_states (L.exec n))

private theorem segState_zero {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n : Nat) :
    segState L n 0 = L.state n :=
  (Classical.choose_spec (execution_exists_states (L.exec n))).1

private theorem segState_end {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n : Nat) :
    segState L n (L.events n).length = L.state (n + 1) :=
  (Classical.choose_spec (execution_exists_states (L.exec n))).2.1

private theorem segState_step {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n i : Nat) (hi : i < (L.events n).length) :
    GeneralTimed.Step A (segState L n i) (listAt (L.events n) i hi) (segState L n (i + 1)) :=
  (Classical.choose_spec (execution_exists_states (L.exec n))).2.2 i hi

/-- Flatten a coherent sequence of unit-duration linked executions into a single
step-indexed `InfiniteRun`. -/
noncomputable def flattenLinked {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) : GeneralTimed.InfiniteRun A where
  state k :=
    let p := locate (fun n => (L.events n).length) k
    segState L p.1 p.2
  event k :=
    let p := locate (fun n => (L.events n).length) k
    listAt (L.events p.1) p.2 (locate_spec (linked_len_pos L) k).1
  initial := by
    change A.initial (segState L 0 0)
    rw [segState_zero]
    exact L.initial
  step k := by
    dsimp only
    let len : Nat → Nat := fun n => (L.events n).length
    let p := locate len k
    have hp : p.2 < len p.1 := (locate_spec (linked_len_pos L) k).1
    have hstep : GeneralTimed.Step A (segState L p.1 p.2)
        (listAt (L.events p.1) p.2 hp) (segState L p.1 (p.2 + 1)) :=
      segState_step L p.1 p.2 hp
    have hnext : segState L (locate len (k + 1)).1 (locate len (k + 1)).2 =
        segState L p.1 (p.2 + 1) := by
      change segState L (nextPos len p).1 (nextPos len p).2 = segState L p.1 (p.2 + 1)
      simp only [nextPos]
      by_cases hlt : p.2 + 1 < len p.1
      · simp only [hlt, ite_true]
      · simp only [hlt, ite_false]
        have heq : p.2 + 1 = len p.1 := Nat.le_antisymm hp (Nat.le_of_not_lt hlt)
        rw [segState_zero, ← segState_end L p.1]
        exact congrArg (segState L p.1) heq.symm
    rw [hnext]
    exact hstep

private theorem flattenLinked_event_at {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n off : Nat) (hoff : off < (L.events n).length) :
    (flattenLinked L).event (cumLen (fun k => (L.events k).length) n + off) =
      listAt (L.events n) off hoff := by
  let len : Nat → Nat := fun k => (L.events k).length
  have hloc : locate len (cumLen len n + off) = (n, off) :=
    locate_unique (linked_len_pos L) hoff rfl
  have h1 : (locate len (cumLen len n + off)).1 = n := congrArg Prod.fst hloc
  have h2 : (locate len (cumLen len n + off)).2 = off := congrArg Prod.snd hloc
  exact listAt_eq_of_eq (congrArg L.events h1) h2 _ hoff

private theorem flattenLinked_sliceEvents {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n j : Nat) (hj : j ≤ (L.events n).length) :
    sliceEvents (flattenLinked L).event (cumLen (fun k => (L.events k).length) n) j =
      (L.events n).take j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjlt : j < (L.events n).length := hj
    simp only [sliceEvents]
    rw [ih (Nat.le_of_lt hjlt), flattenLinked_event_at L n j hjlt]
    exact (take_succ_eq_append (L.events n) j hjlt).symm

private theorem flattenLinked_sliceEvents_full {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitExecution A) (n : Nat) :
    sliceEvents (flattenLinked L).event (cumLen (fun k => (L.events k).length) n)
        (L.events n).length =
      L.events n := by
  rw [flattenLinked_sliceEvents L n (L.events n).length (Nat.le_refl _), List.take_length]

private theorem flattenLinked_elapsed_add {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n j : Nat) (hj : j ≤ (L.events n).length) :
    GeneralTimed.elapsed (flattenLinked L).event
        (cumLen (fun k => (L.events k).length) n + j) =
      GeneralTimed.elapsed (flattenLinked L).event
        (cumLen (fun k => (L.events k).length) n) +
        totalDuration ((L.events n).take j) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, List.take, totalDuration]
    linarith
  | succ j ih =>
    have hjlt : j < (L.events n).length := hj
    change GeneralTimed.elapsed (flattenLinked L).event
        ((cumLen (fun k => (L.events k).length) n + j) + 1) = _
    rw [GeneralTimed.elapsed, ih (Nat.le_of_lt hjlt),
        flattenLinked_event_at L n j hjlt,
        take_succ_eq_append (L.events n) j hjlt,
        totalDuration_append]
    simp only [totalDuration]
    linarith

theorem flattenLinked_elapsed_cumLen {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (n : Nat) :
    GeneralTimed.elapsed (flattenLinked L).event
        (cumLen (fun k => (L.events k).length) n) = (n : Real) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    rfl
  | succ n ih =>
    change GeneralTimed.elapsed (flattenLinked L).event
        (cumLen (fun k => (L.events k).length) n + (L.events n).length) = _
    rw [flattenLinked_elapsed_add L n (L.events n).length (Nat.le_refl _),
        List.take_length, ih]
    rw [← observe_snd_eq A.role (n : Real) (L.events n)]
    exact L.endTime n

/-- Concatenating unit-duration linked fragments yields an admissible (non-Zeno) run. -/
theorem flattenLinked_admissible {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) : (flattenLinked L).Admissible := by
  intro bound
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  refine ⟨cumLen (fun k => (L.events k).length) n, ?_⟩
  rw [flattenLinked_elapsed_cumLen L n]
  exact hn

private theorem flattenLinked_seg_obs {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (m : Nat) :
    sliceObs (flattenLinked L) (cumLen (fun k => (L.events k).length) m) (L.events m).length =
      L.trace m := by
  have ho := observe_sliceEvents (flattenLinked L)
    (cumLen (fun k => (L.events k).length) m) (L.events m).length
  rw [flattenLinked_elapsed_cumLen L m, flattenLinked_sliceEvents_full L m] at ho
  exact (congrArg Prod.fst ho).symm

/-- Flattening preserves every unit-interval observation exactly. -/
theorem flattenLinked_unitTrace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) :
    runUnitTrace (flattenLinked L) (flattenLinked_admissible L) = L.trace := by
  funext n
  let r := flattenLinked L
  let len : Nat → Nat := fun k => (L.events k).length
  have hN : ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r.event (cumLen len (n + 1)) := by
    rw [flattenLinked_elapsed_cumLen L (n + 1)]
  rw [runUnitTrace_eq_prefixObsInRange r (flattenLinked_admissible L) n (cumLen len (n + 1)) hN]
  change prefixObsInRange r (n : Real) ((n + 1 : Nat) : Real) (cumLen len n + len n) = L.trace n
  rw [prefixObsInRange_eq_sliceObs r (n : Real) ((n + 1 : Nat) : Real) (cumLen len n) (len n)]
  · exact flattenLinked_seg_obs L n
  · intro j hj entry hentry
    obtain ⟨hp_lt, hp_sum⟩ := locate_spec (linked_len_pos L) j
    let seg := (locate len j).1
    have hseg_lt : seg < n := by
      cases Nat.lt_or_ge seg n with
      | inl h => exact h
      | inr hge =>
        have h1 : cumLen len n ≤ cumLen len seg := cumLen_mono hge
        have h2 : cumLen len seg ≤ cumLen len seg + (locate len j).2 := Nat.le_add_right _ _
        have hcontra : j < j := by
          calc j < cumLen len n := hj
            _ ≤ cumLen len seg := h1
            _ ≤ cumLen len seg + (locate len j).2 := h2
            _ = j := hp_sum
        exact False.elim (Nat.lt_irrefl j hcontra)
    have hmem_slice : entry ∈ sliceObs r (cumLen len seg) (len seg) :=
      sliceObs_mem r (by rw [← hp_sum]; exact Nat.le_add_right _ _)
        (by rw [← hp_sum]; exact Nat.add_lt_add_left hp_lt _) hentry
    rw [flattenLinked_seg_obs L seg] at hmem_slice
    have hstrict := L.strict seg entry hmem_slice
    have hbound : ((seg + 1 : Nat) : Real) ≤ (n : Real) := Nat.cast_le.mpr hseg_lt
    intro hcond
    linarith [hcond.1]
  · intro j hj1 hj2 entry hentry
    have hmem_slice : entry ∈ sliceObs r (cumLen len n) (len n) :=
      sliceObs_mem r hj1 hj2 hentry
    rw [flattenLinked_seg_obs L n] at hmem_slice
    exact ⟨(observe_mem_bounds (L.exec n) (n : Real) hmem_slice).1,
      L.strict n entry hmem_slice⟩

/-- Flattening preserves all bounded-time observations on `[0, m)`. -/
theorem flattenLinked_boundedObs_nat {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) (m N : Nat)
    (hN : (m : Real) ≤ GeneralTimed.elapsed (flattenLinked L).event N) :
    prefixObsInRange (flattenLinked L) 0 (m : Real) N = concatUnitTrace L.trace m := by
  rw [prefixObsInRange_zero_nat (flattenLinked L) (flattenLinked_admissible L) m N hN,
      flattenLinked_unitTrace L]

private def pathStateAt {S Act : Type} (s : S)
    (steps : List (GeneralTimed.Event Act × S)) (i : Nat) : S :=
  match i with
  | 0 => s
  | j + 1 =>
    match steps with
    | [] => s
    | head :: tail => pathStateAt head.2 tail j
termination_by structural i

private theorem pathStateAt_length {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {steps : List (GeneralTimed.Event Act × S)}
    (path : GeneralTimed.ExecutionPath A s steps t) :
    pathStateAt s steps steps.length = t := by
  induction path with
  | nil _ => rfl
  | cons _ _ ih => exact ih

private theorem pathStateAt_succ_eq_snd {S Act : Type} (s : S)
    (steps : List (GeneralTimed.Event Act × S)) (i : Nat) (hi : i < steps.length) :
    pathStateAt s steps (i + 1) = (listAt steps i hi).2 := by
  induction steps generalizing s i with
  | nil => cases hi
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih head.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem pathStateAt_step {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {steps : List (GeneralTimed.Event Act × S)}
    (path : GeneralTimed.ExecutionPath A s steps t)
    (i : Nat) (hi : i < steps.length) :
    GeneralTimed.Step A (pathStateAt s steps i) (listAt steps i hi).1
      (pathStateAt s steps (i + 1)) := by
  induction path generalizing i with
  | nil _ => cases hi
  | cons step _ ih =>
    cases i with
    | zero => exact step
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem listAt_map {α β : Type} (f : α → β) (l : List α) (i : Nat)
    (hi : i < l.length) (hi' : i < (l.map f).length) :
    listAt (l.map f) i hi' = f (listAt l i hi) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tail ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem linkedPath_len_pos {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) (n : Nat) : 0 < (L.steps n).length := by
  have h := linked_len_pos L.toLinkedUnitExecution n
  simpa [LinkedUnitPath.toLinkedUnitExecution, GeneralTimed.pathEvents] using h

/-- Starting step index in `flattenLinkedPath L` for unit segment `n`. -/
def segmentStart {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) (n : Nat) : Nat :=
  cumLen (fun k => (L.steps k).length) n

theorem segmentStart_zero {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) : segmentStart L 0 = 0 :=
  rfl

theorem segmentStart_succ {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) (n : Nat) :
    segmentStart L (n + 1) = segmentStart L n + (L.steps n).length :=
  rfl

/-- Flatten a coherent sequence of explicit unit-duration linked execution paths into a
single step-indexed `InfiniteRun` preserving every boundary and intermediate state. -/
def flattenLinkedPath {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) : GeneralTimed.InfiniteRun A where
  state k :=
    let p := locate (fun n => (L.steps n).length) k
    pathStateAt (L.state p.1) (L.steps p.1) p.2
  event k :=
    let p := locate (fun n => (L.steps n).length) k
    (listAt (L.steps p.1) p.2 (locate_spec (linkedPath_len_pos L) k).1).1
  initial := L.initial
  step k := by
    dsimp only
    let len : Nat → Nat := fun n => (L.steps n).length
    let p := locate len k
    have hp : p.2 < len p.1 := (locate_spec (linkedPath_len_pos L) k).1
    have hstep : GeneralTimed.Step A (pathStateAt (L.state p.1) (L.steps p.1) p.2)
        (listAt (L.steps p.1) p.2 hp).1
        (pathStateAt (L.state p.1) (L.steps p.1) (p.2 + 1)) :=
      pathStateAt_step (L.path p.1) p.2 hp
    have hnext : pathStateAt (L.state (locate len (k + 1)).1)
        (L.steps (locate len (k + 1)).1) (locate len (k + 1)).2 =
        pathStateAt (L.state p.1) (L.steps p.1) (p.2 + 1) := by
      change pathStateAt (L.state (nextPos len p).1) (L.steps (nextPos len p).1)
          (nextPos len p).2 = pathStateAt (L.state p.1) (L.steps p.1) (p.2 + 1)
      simp only [nextPos]
      by_cases hlt : p.2 + 1 < len p.1
      · simp only [hlt, ite_true]
      · simp only [hlt, ite_false]
        have heq : p.2 + 1 = len p.1 := Nat.le_antisymm hp (Nat.le_of_not_lt hlt)
        rw [heq]
        exact (pathStateAt_length (L.path p.1)).symm
    rw [hnext]
    exact hstep

theorem flattenLinkedPath_event_eq {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) :
    (flattenLinkedPath L).event = (flattenLinked L.toLinkedUnitExecution).event := by
  funext k
  let len₁ : Nat → Nat := fun n => (L.steps n).length
  let len₂ : Nat → Nat := fun n => (L.toLinkedUnitExecution.events n).length
  have hlen : len₂ = len₁ := by
    funext n
    exact pathEvents_length (L.steps n)
  let p := locate len₁ k
  have hp : p.2 < len₁ p.1 := (locate_spec (linkedPath_len_pos L) k).1
  have hp' : p.2 < len₂ p.1 := by
    rw [hlen]
    exact hp
  have hloc : locate len₂ k = p := by
    rw [hlen]
  have h1 : (locate len₂ k).1 = p.1 := congrArg Prod.fst hloc
  have h2 : (locate len₂ k).2 = p.2 := congrArg Prod.snd hloc
  calc
    (flattenLinkedPath L).event k
        = (listAt (L.steps p.1) p.2 hp).1 := rfl
    _ = listAt (L.toLinkedUnitExecution.events p.1) p.2 hp' :=
        (listAt_map Prod.fst (L.steps p.1) p.2 hp hp').symm
    _ = (flattenLinked L.toLinkedUnitExecution).event k :=
        listAt_eq_of_eq (congrArg L.toLinkedUnitExecution.events h1.symm) h2.symm hp' _

theorem flattenLinkedPath_elapsed_segmentStart {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitPath A) (n : Nat) :
    GeneralTimed.elapsed (flattenLinkedPath L).event (segmentStart L n) = (n : Real) := by
  rw [flattenLinkedPath_event_eq L]
  have hlen : (fun k => (L.steps k).length) =
      (fun k => (L.toLinkedUnitExecution.events k).length) := by
    funext k
    exact (pathEvents_length (L.steps k)).symm
  change GeneralTimed.elapsed (flattenLinked L.toLinkedUnitExecution).event
      (cumLen (fun k => (L.steps k).length) n) = (n : Real)
  rw [hlen]
  exact flattenLinked_elapsed_cumLen L.toLinkedUnitExecution n

theorem flattenLinkedPath_admissible {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) : (flattenLinkedPath L).Admissible := by
  intro bound
  rw [flattenLinkedPath_event_eq L]
  exact flattenLinked_admissible L.toLinkedUnitExecution bound

private theorem prefixObsInRange_eq_of_event_eq {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    {r₁ r₂ : GeneralTimed.InfiniteRun A} (hev : r₁.event = r₂.event)
    (lo hi : Real) (N : Nat) :
    prefixObsInRange r₁ lo hi N = prefixObsInRange r₂ lo hi N := by
  induction N with
  | zero =>
    rw [prefixObsInRange_empty_of_lt r₁ lo hi 0 (fun _ h => False.elim (Nat.not_lt_zero _ h)),
        prefixObsInRange_empty_of_lt r₂ lo hi 0 (fun _ h => False.elim (Nat.not_lt_zero _ h))]
  | succ N ih =>
    rw [prefixObsInRange_succ, prefixObsInRange_succ, ih]
    have hobs : r₁.observation N = r₂.observation N := by
      simp only [GeneralTimed.InfiniteRun.observation, hev]
    rw [hobs]

theorem flattenLinkedPath_unitTrace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitPath A) :
    runUnitTrace (flattenLinkedPath L) (flattenLinkedPath_admissible L) = L.trace := by
  funext n
  let r₁ := flattenLinkedPath L
  let r₂ := flattenLinked L.toLinkedUnitExecution
  have hev : r₁.event = r₂.event := flattenLinkedPath_event_eq L
  let N := Classical.choose (flattenLinked_admissible L.toLinkedUnitExecution ((n + 1 : Nat) : Real))
  have hN₂ : ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r₂.event N :=
    le_of_lt (Classical.choose_spec
      (flattenLinked_admissible L.toLinkedUnitExecution ((n + 1 : Nat) : Real)))
  have hN₁ : ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r₁.event N := by
    rw [hev]
    exact hN₂
  rw [runUnitTrace_eq_prefixObsInRange r₁ (flattenLinkedPath_admissible L) n N hN₁,
      prefixObsInRange_eq_of_event_eq hev (n : Real) ((n + 1 : Nat) : Real) N,
      ← runUnitTrace_eq_prefixObsInRange r₂ (flattenLinked_admissible L.toLinkedUnitExecution) n N hN₂]
  exact congrFun (flattenLinked_unitTrace L.toLinkedUnitExecution) n

theorem flattenLinkedPath_state_segmentStart {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitPath A) (n : Nat) :
    (flattenLinkedPath L).state (segmentStart L n) = L.state n := by
  let len : Nat → Nat := fun k => (L.steps k).length
  have hloc : locate len (cumLen len n) = (n, 0) :=
    locate_unique (linkedPath_len_pos L) (linkedPath_len_pos L n) (Nat.add_zero _)
  change pathStateAt (L.state (locate len (cumLen len n)).1)
      (L.steps (locate len (cumLen len n)).1) (locate len (cumLen len n)).2 = L.state n
  rw [hloc]
  rfl

private theorem flattenLinkedPath_step_at {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitPath A)
    (n off : Nat) (hoff : off < (L.steps n).length) :
    ((flattenLinkedPath L).event (segmentStart L n + off),
     (flattenLinkedPath L).state (segmentStart L n + off + 1)) =
      listAt (L.steps n) off hoff := by
  let len : Nat → Nat := fun k => (L.steps k).length
  have hloc : locate len (cumLen len n + off) = (n, off) :=
    locate_unique (linkedPath_len_pos L) hoff rfl
  have h1 : (locate len (cumLen len n + off)).1 = n := congrArg Prod.fst hloc
  have h2 : (locate len (cumLen len n + off)).2 = off := congrArg Prod.snd hloc
  apply Prod.ext
  · change (listAt (L.steps (locate len (cumLen len n + off)).1)
        (locate len (cumLen len n + off)).2 _).1 = (listAt (L.steps n) off hoff).1
    exact congrArg Prod.fst (listAt_eq_of_eq (congrArg L.steps h1) h2 _ hoff)
  · have hsucc : locate len (cumLen len n + off + 1) = nextPos len (n, off) := by
      change nextPos len (locate len (cumLen len n + off)) = nextPos len (n, off)
      rw [hloc]
    change pathStateAt (L.state (locate len (cumLen len n + off + 1)).1)
        (L.steps (locate len (cumLen len n + off + 1)).1)
        (locate len (cumLen len n + off + 1)).2 = (listAt (L.steps n) off hoff).2
    rw [hsucc]
    simp only [nextPos]
    by_cases hlt : off + 1 < len n
    · simp only [hlt, ite_true]
      exact pathStateAt_succ_eq_snd (L.state n) (L.steps n) off hoff
    · simp only [hlt, ite_false]
      have heq : off + 1 = (L.steps n).length := Nat.le_antisymm hoff (Nat.le_of_not_lt hlt)
      change L.state (n + 1) = (listAt (L.steps n) off hoff).2
      rw [← pathStateAt_succ_eq_snd (L.state n) (L.steps n) off hoff, heq]
      exact (pathStateAt_length (L.path n)).symm

private theorem flattenLinkedPath_slicePath {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitPath A)
    (n j : Nat) (hj : j ≤ (L.steps n).length) :
    slicePath (flattenLinkedPath L) (segmentStart L n) j = (L.steps n).take j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjlt : j < (L.steps n).length := hj
    simp only [slicePath]
    rw [ih (Nat.le_of_lt hjlt), flattenLinkedPath_step_at L n j hjlt]
    exact (take_succ_eq_append (L.steps n) j hjlt).symm

theorem flattenLinkedPath_slicePath_full {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (L : LinkedUnitPath A) (n : Nat) :
    slicePath (flattenLinkedPath L) (segmentStart L n) (L.steps n).length = L.steps n := by
  rw [flattenLinkedPath_slicePath L n (L.steps n).length (Nat.le_refl _), List.take_length]

end Flattening


/-! ### Equivalence Between Ordinary Admissible Runs and Linked Unit Executions -/

/-- Ordinary admissible `InfiniteRun`s and coherent linked unit executions realize the
exact same set of canonical unit-interval timed traces. -/
theorem hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace {S Act : Type}
    {A : GeneralTimed.Automaton S Act} (β : UnitTimedTrace Act) :
    HasAdmissibleTrace A β ↔ HasLinkedAdmissibleTrace A β := by
  constructor
  · intro h
    obtain ⟨r, hr, htr⟩ := h
    exact ⟨Normalization.normalizeRun r hr,
      (Normalization.normalizeRun_trace r hr).trans htr⟩
  · intro h
    obtain ⟨L, htr⟩ := h
    exact ⟨Flattening.flattenLinked L, Flattening.flattenLinked_admissible L,
      (Flattening.flattenLinked_unitTrace L).trans htr⟩

/-- Normalizing an admissible run and flattening it back produces an admissible run
with the exact same ordered bounded-time observations on `[0, T)` for every `T : Real`. -/
theorem normalize_flatten_boundedObs {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (T : Real) {N N' : Nat}
    (hN : T ≤ GeneralTimed.elapsed r.event N)
    (hN' : T ≤ GeneralTimed.elapsed
      (Flattening.flattenLinked (Normalization.normalizeRun r hr)).event N') :
    prefixObsInRange (Flattening.flattenLinked (Normalization.normalizeRun r hr)) 0 T N' =
      prefixObsInRange r 0 T N := by
  apply prefixObsInRange_zero_eq_of_unitTrace_eq
    (Flattening.flattenLinked_admissible (Normalization.normalizeRun r hr)) hr _ T hN' hN
  rw [Flattening.flattenLinked_unitTrace, Normalization.normalizeRun_trace]

/-! ### Binary Projection and Pasting for Linked Unit Executions -/

/-- Project a coherent product linked unit execution onto the left component `A`. -/
def projectLeftLinked {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (L : LinkedUnitExecution (GeneralTimed.product A B compat)) :
    LinkedUnitExecution A where
  state n := (L.state n).1
  events n := GeneralTimed.project A (L.events n)
  initial := L.initial.1
  exec n := GeneralTimed.project_left compat (L.exec n)
  endTime n := by
    have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).1
    have hsnd := congrArg Prod.snd hproj
    rw [← hsnd]
    exact L.endTime n
  strict n entry hmem := by
    have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).1
    have hfst := congrArg Prod.fst hproj
    rw [← hfst] at hmem
    exact L.strict n entry (List.mem_filter.mp hmem).1

theorem projectLeftLinked_trace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (L : LinkedUnitExecution (GeneralTimed.product A B compat)) :
    (projectLeftLinked compat L).trace = projectUnitTrace A.role L.trace := by
  funext n
  have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).1
  exact (congrArg Prod.fst hproj).symm

/-- Project a coherent product linked unit execution onto the right component `B`. -/
def projectRightLinked {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (L : LinkedUnitExecution (GeneralTimed.product A B compat)) :
    LinkedUnitExecution B where
  state n := (L.state n).2
  events n := GeneralTimed.project B (L.events n)
  initial := L.initial.2
  exec n := GeneralTimed.project_right compat (L.exec n)
  endTime n := by
    have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).2
    have hsnd := congrArg Prod.snd hproj
    rw [← hsnd]
    exact L.endTime n
  strict n entry hmem := by
    have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).2
    have hfst := congrArg Prod.fst hproj
    rw [← hfst] at hmem
    exact L.strict n entry (List.mem_filter.mp hmem).1

theorem projectRightLinked_trace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (L : LinkedUnitExecution (GeneralTimed.product A B compat)) :
    (projectRightLinked compat L).trace = projectUnitTrace B.role L.trace := by
  funext n
  have hproj := (GeneralTimedTrace.project_product_observation compat (n : Real) (L.events n)).2
  exact (congrArg Prod.fst hproj).symm

private theorem pasteLinked_step {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (GeneralTimed.product A B compat).role β)
    (L₁ : LinkedUnitExecution A) (h₁ : L₁.trace = projectUnitTrace A.role β)
    (L₂ : LinkedUnitExecution B) (h₂ : L₂.trace = projectUnitTrace B.role β)
    (n : Nat) :
    ∃ events,
      GeneralTimed.Execution (GeneralTimed.product A B compat)
        (L₁.state n, L₂.state n) events (L₁.state (n + 1), L₂.state (n + 1)) ∧
      GeneralTimed.observe (GeneralTimed.product A B compat).role (n : Real) events =
        (β n, ((n + 1 : Nat) : Real)) := by
  have hproj₁ : GeneralTimedTrace.projectTimedTrace A.role (β n) =
      (GeneralTimed.observe A.role (n : Real) (L₁.events n)).1 :=
    (congrFun h₁ n).symm
  have hproj₂ : GeneralTimedTrace.projectTimedTrace B.role (β n) =
      (GeneralTimed.observe B.role (n : Real) (L₂.events n)).1 :=
    (congrFun h₂ n).symm
  have hfin : (GeneralTimed.observe A.role (n : Real) (L₁.events n)).2 =
      (GeneralTimed.observe B.role (n : Real) (L₂.events n)).2 :=
    (L₁.endTime n).trans (L₂.endTime n).symm
  obtain ⟨events, hexec, hobs⟩ := GeneralTimedTrace.paste_timed_observation compat
    (L₁.exec n) (L₂.exec n) (n : Real) (β n)
    (hwf n).1 (hwf n).2.1 hproj₁ hproj₂ hfin
  rw [L₁.endTime n] at hobs
  exact ⟨events, hexec, hobs⟩

/-- Coherently paste two linked unit executions `L₁` of `A` and `L₂` of `B` along
a well-formed product trace `β` by applying `paste_timed_observation` independently
at every unit interval `[n, n + 1)` between the actual paired endpoint states
`(L₁.state n, L₂.state n)` and `(L₁.state (n + 1), L₂.state (n + 1))`. -/
noncomputable def pasteLinked {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (GeneralTimed.product A B compat).role β)
    (L₁ : LinkedUnitExecution A) (h₁ : L₁.trace = projectUnitTrace A.role β)
    (L₂ : LinkedUnitExecution B) (h₂ : L₂.trace = projectUnitTrace B.role β) :
    LinkedUnitExecution (GeneralTimed.product A B compat) where
  state n := (L₁.state n, L₂.state n)
  events n := Classical.choose (pasteLinked_step compat β hwf L₁ h₁ L₂ h₂ n)
  initial := ⟨L₁.initial, L₂.initial⟩
  exec n := (Classical.choose_spec (pasteLinked_step compat β hwf L₁ h₁ L₂ h₂ n)).1
  endTime n :=
    congrArg Prod.snd (Classical.choose_spec (pasteLinked_step compat β hwf L₁ h₁ L₂ h₂ n)).2
  strict n entry hmem := by
    have hfst := congrArg Prod.fst
      (Classical.choose_spec (pasteLinked_step compat β hwf L₁ h₁ L₂ h₂ n)).2
    rw [hfst] at hmem
    exact ((hwf n).2.2 entry hmem).2

theorem pasteLinked_trace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (GeneralTimed.product A B compat).role β)
    (L₁ : LinkedUnitExecution A) (h₁ : L₁.trace = projectUnitTrace A.role β)
    (L₂ : LinkedUnitExecution B) (h₂ : L₂.trace = projectUnitTrace B.role β) :
    (pasteLinked compat β hwf L₁ h₁ L₂ h₂).trace = β := by
  funext n
  exact congrArg Prod.fst
    (Classical.choose_spec (pasteLinked_step compat β hwf L₁ h₁ L₂ h₂ n)).2

/-! ### Main Admissible Timed Trace Projection and Pasting Theorems (§23.2) -/

/-- Full binary compositionality for coherent linked unit executions. -/
theorem hasLinkedAdmissibleTrace_product_iff {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act) :
    HasLinkedAdmissibleTrace (GeneralTimed.product A B compat) β ↔
      WellFormedUnitTrace (GeneralTimed.product A B compat).role β ∧
      HasLinkedAdmissibleTrace A (projectUnitTrace A.role β) ∧
      HasLinkedAdmissibleTrace B (projectUnitTrace B.role β) := by
  constructor
  · intro h
    obtain ⟨L, rfl⟩ := h
    exact ⟨L.trace_wellFormed,
      ⟨projectLeftLinked compat L, projectLeftLinked_trace compat L⟩,
      ⟨projectRightLinked compat L, projectRightLinked_trace compat L⟩⟩
  · intro h
    obtain ⟨hwf, ⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ := h
    exact ⟨pasteLinked compat β hwf L₁ h₁ L₂ h₂,
      pasteLinked_trace compat β hwf L₁ h₁ L₂ h₂⟩

/-- Full binary compositionality for ordinary admissible `InfiniteRun`s: a unit-interval
timed trace `β` is an admissible timed trace of `product A B compat` if and only if
`β` is well-formed for the product signature and its left and right projections are
admissible timed traces of `A` and `B`, respectively. -/
theorem hasAdmissibleTrace_product_iff {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (GeneralTimed.product A B compat) β ↔
      WellFormedUnitTrace (GeneralTimed.product A B compat).role β ∧
      HasAdmissibleTrace A (projectUnitTrace A.role β) ∧
      HasAdmissibleTrace B (projectUnitTrace B.role β) := by
  rw [hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace,
      hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace,
      hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace]
  exact hasLinkedAdmissibleTrace_product_iff compat β

/-- Left projection of an admissible product `InfiniteRun`. -/
theorem project_admissible_left {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (r : GeneralTimed.InfiniteRun (GeneralTimed.product A B compat))
    (hr : r.Admissible) :
    ∃ (r₁ : GeneralTimed.InfiniteRun A) (hr₁ : r₁.Admissible),
      runUnitTrace r₁ hr₁ = projectUnitTrace A.role (runUnitTrace r hr) :=
  ((hasAdmissibleTrace_product_iff compat (runUnitTrace r hr)).mp ⟨r, hr, rfl⟩).2.1

/-- Right projection of an admissible product `InfiniteRun`. -/
theorem project_admissible_right {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    (r : GeneralTimed.InfiniteRun (GeneralTimed.product A B compat))
    (hr : r.Admissible) :
    ∃ (r₂ : GeneralTimed.InfiniteRun B) (hr₂ : r₂.Admissible),
      runUnitTrace r₂ hr₂ = projectUnitTrace B.role (runUnitTrace r hr) :=
  ((hasAdmissibleTrace_product_iff compat (runUnitTrace r hr)).mp ⟨r, hr, rfl⟩).2.2

/-- Pasting of admissible component `InfiniteRun`s into an admissible product `InfiniteRun`. -/
theorem paste_admissible {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (GeneralTimed.product A B compat).role β)
    (r₁ : GeneralTimed.InfiniteRun A) (hr₁ : r₁.Admissible)
    (h₁ : runUnitTrace r₁ hr₁ = projectUnitTrace A.role β)
    (r₂ : GeneralTimed.InfiniteRun B) (hr₂ : r₂.Admissible)
    (h₂ : runUnitTrace r₂ hr₂ = projectUnitTrace B.role β) :
    ∃ (r : GeneralTimed.InfiniteRun (GeneralTimed.product A B compat)) (hr : r.Admissible),
      runUnitTrace r hr = β :=
  (hasAdmissibleTrace_product_iff compat β).mpr ⟨hwf, ⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩

end DistributedAlgorithms.IOA.GeneralTimedAdmissible
