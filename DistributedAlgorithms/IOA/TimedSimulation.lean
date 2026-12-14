import DistributedAlgorithms.IOA.GeneralTimedAdmissible

/-! Forward simulations between general timed automata, establishing
finite timed observation inclusion and admissible timed trace inclusion,
following Lynch, *Distributed Algorithms*, §23.3.3 (Theorem 23.10). -/

namespace DistributedAlgorithms.IOA

namespace TimedSimulation

/-- A state is reachable if it is the terminal state of some finite run. -/
def Reachable {S Act : Type} (A : GeneralTimed.Automaton S Act) (s : S) : Prop :=
  ∃ s₀ events, GeneralTimed.FiniteRun A s₀ events s

end TimedSimulation

/-- A forward simulation from general timed automaton `A` to `B` on a shared
action type. The input and output signatures must match (internal and absent
roles may differ), initial states of `A` must match initial states of `B`, and
every legal step from related reachable states must be matched by a finite
execution fragment of `B` with identical relative observation at time zero. -/
structure TimedSimulation {S T Act : Type}
    (A : GeneralTimed.Automaton S Act)
    (B : GeneralTimed.Automaton T Act) where
  rel : S → T → Prop
  input_iff : ∀ a, A.role a = .input ↔ B.role a = .input
  output_iff : ∀ a, A.role a = .output ↔ B.role a = .output
  init : ∀ s, A.initial s → ∃ t, B.initial t ∧ rel s t
  step : ∀ {s s' : S} {t : T} {e : GeneralTimed.Event Act},
    TimedSimulation.Reachable A s →
    TimedSimulation.Reachable B t →
    rel s t →
    GeneralTimed.Step A s e s' →
    ∃ events t',
      GeneralTimed.Execution B t events t' ∧
      rel s' t' ∧
      GeneralTimed.observe B.role 0 events = GeneralTimed.observe A.role 0 [e]

namespace TimedSimulation

/-- Shift every timestamp in a visible timed trace by `offset`. -/
noncomputable def shiftTrace {Act : Type} (offset : Real)
    (tr : List (Act × Real)) : List (Act × Real) :=
  tr.map (fun entry => (entry.1, offset + entry.2))

/-- Translating the starting time by `offset` shifts all recorded action
timestamps and the final time by `offset`. -/
theorem observe_add {Act : Type} (role : Act → Role) (offset t : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe role (offset + t) events =
      (shiftTrace offset (GeneralTimed.observe role t events).1,
       offset + (GeneralTimed.observe role t events).2) := by
  induction events generalizing t with
  | nil =>
    simp [GeneralTimed.observe, shiftTrace]
  | cons event tail ih =>
    cases event with
    | wait d =>
      have hassoc : offset + t + d = offset + (t + d) := by linarith
      simp only [GeneralTimed.observe, hassoc]
      exact ih (t + d)
    | act a =>
      simp only [GeneralTimed.observe]
      rw [ih t]
      cases GeneralTimed.visible role a <;> simp [shiftTrace]

/-- Observation from an arbitrary time `now` is obtained by translating the
observation from time zero by `now`. -/
theorem observe_shift {Act : Type} (role : Act → Role) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe role now events =
      (shiftTrace now (GeneralTimed.observe role 0 events).1,
       now + (GeneralTimed.observe role 0 events).2) := by
  have h := observe_add role now 0 events
  have h0 : now + (0 : Real) = now := by linarith
  rwa [h0] at h

/-- Equal observations at relative time zero remain equal at any starting time. -/
theorem observe_eq_of_zero {Act : Type} {roleA roleB : Act → Role}
    {eventsA eventsB : List (GeneralTimed.Event Act)}
    (h : GeneralTimed.observe roleB 0 eventsB = GeneralTimed.observe roleA 0 eventsA)
    (now : Real) :
    GeneralTimed.observe roleB now eventsB = GeneralTimed.observe roleA now eventsA := by
  rw [observe_shift roleB now eventsB, observe_shift roleA now eventsA, h]

/-- Observation of concatenated event lists appends the visible traces and
threads the intermediate timestamp. -/
theorem observe_append {Act : Type} (role : Act → Role) (now : Real)
    (events₁ events₂ : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe role now (events₁ ++ events₂) =
      ((GeneralTimed.observe role now events₁).1 ++
         (GeneralTimed.observe role (GeneralTimed.observe role now events₁).2 events₂).1,
       (GeneralTimed.observe role (GeneralTimed.observe role now events₁).2 events₂).2) := by
  induction events₁ generalizing now with
  | nil =>
    simp [GeneralTimed.observe]
  | cons event tail ih =>
    cases event with
    | wait d =>
      simp only [List.cons_append, GeneralTimed.observe]
      exact ih (now + d)
    | act a =>
      simp only [List.cons_append, GeneralTimed.observe]
      rw [ih now]
      cases GeneralTimed.visible role a <;> simp

/-- Concatenation of endpoint-matching finite execution fragments. -/
theorem execution_append {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t u : S} {events₁ events₂ : List (GeneralTimed.Event Act)}
    (h₁ : GeneralTimed.Execution A s events₁ t)
    (h₂ : GeneralTimed.Execution A t events₂ u) :
    GeneralTimed.Execution A s (events₁ ++ events₂) u := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact GeneralTimed.Execution.cons hstep (ih h₂)

theorem Reachable.initial {S Act : Type} {A : GeneralTimed.Automaton S Act} {s : S}
    (h : A.initial s) : Reachable A s :=
  ⟨s, [], h, GeneralTimed.Execution.nil s⟩

theorem Reachable.exec {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (hr : Reachable A s) (hex : GeneralTimed.Execution A s events t) :
    Reachable A t := by
  obtain ⟨s₀, prefixEvents, hinit, hpref⟩ := hr
  exact ⟨s₀, prefixEvents ++ events, hinit, execution_append hpref hex⟩

theorem Reachable.step {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {e : GeneralTimed.Event Act}
    (hr : Reachable A s) (hstep : GeneralTimed.Step A s e t) :
    Reachable A t :=
  hr.exec (GeneralTimed.Execution.cons hstep (GeneralTimed.Execution.nil t))

/-- Lift single-step simulation to arbitrary finite execution fragments starting
at any time `now`, preserving the terminal relation and full observation. -/
theorem simulateExecution {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    {s s' : S} {events : List (GeneralTimed.Event Act)}
    (hex : GeneralTimed.Execution A s events s')
    (t : T) (hs : Reachable A s) (ht : Reachable B t) (hrel : sim.rel s t)
    (now : Real) :
    ∃ events' t',
      GeneralTimed.Execution B t events' t' ∧
      sim.rel s' t' ∧
      GeneralTimed.observe B.role now events' = GeneralTimed.observe A.role now events := by
  revert t hs ht hrel now
  induction hex with
  | nil _ =>
    intro t _ _ hrel now
    exact ⟨[], t, GeneralTimed.Execution.nil t, hrel, rfl⟩
  | cons hstep _ ih =>
    intro t hs ht hrel now
    obtain ⟨frag, t₂, hfrag, hrel₂, hobs₀⟩ := sim.step hs ht hrel hstep
    have hobs_head := observe_eq_of_zero hobs₀ now
    obtain ⟨rest, t₃, hrest, hrel₃, hobs_tail⟩ :=
      ih t₂ (hs.step hstep) (ht.exec hfrag) hrel₂ (GeneralTimed.observe B.role now frag).2
    refine ⟨frag ++ rest, t₃, execution_append hfrag hrest, hrel₃, ?_⟩
    rw [observe_append B.role now frag rest, hobs_tail, hobs_head, ← observe_append A.role now]
    rfl

/-- Finite run observation inclusion at start time zero (both visible
timestamped actions and final elapsed time). -/
theorem finiteTrace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    {s s' : S} {events : List (GeneralTimed.Event Act)}
    (hrun : GeneralTimed.FiniteRun A s events s') :
    ∃ t events' t',
      GeneralTimed.FiniteRun B t events' t' ∧
      GeneralTimed.observe B.role 0 events' = GeneralTimed.observe A.role 0 events := by
  obtain ⟨hinitA, hexA⟩ := hrun
  obtain ⟨t₀, hinitB, hrel₀⟩ := sim.init s hinitA
  obtain ⟨events', t', hexB, _, hobs⟩ :=
    sim.simulateExecution hexA t₀ (Reachable.initial hinitA) (Reachable.initial hinitB) hrel₀ 0
  exact ⟨t₀, events', t', ⟨hinitB, hexB⟩, hobs⟩

/-- Every boundary state of a linked unit execution is reachable. -/
theorem linkedState_reachable {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) :
    ∀ n, Reachable A (L.state n)
  | 0 => Reachable.initial L.initial
  | n + 1 => (linkedState_reachable L n).exec (L.exec n)

/-- Given a related reachable target state at unit boundary `n`, there exists a
target fragment matching segment `n` together with a related reachable successor. -/
theorem linkedStepExists {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A)
    (n : Nat) (st : { t : T // Reachable B t ∧ sim.rel (L.state n) t }) :
    ∃ p : List (GeneralTimed.Event Act) ×
        { t : T // Reachable B t ∧ sim.rel (L.state (n + 1)) t },
      GeneralTimed.Execution B st.1 p.1 p.2.1 ∧
      GeneralTimed.observe B.role (n : Real) p.1 =
        GeneralTimed.observe A.role (n : Real) (L.events n) := by
  obtain ⟨events', t', hexB, hrel', hobs⟩ :=
    sim.simulateExecution (L.exec n) st.1 (linkedState_reachable L n) st.2.1 st.2.2 (n : Real)
  exact ⟨(events', ⟨t', st.2.1.exec hexB, hrel'⟩), hexB, hobs⟩

/-- Recursively chosen sequence of related reachable target boundary states. -/
noncomputable def linkedTargetState {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) :
    (n : Nat) → { t : T // Reachable B t ∧ sim.rel (L.state n) t }
  | 0 =>
    let h := sim.init (L.state 0) L.initial
    ⟨Classical.choose h,
      Reachable.initial (Classical.choose_spec h).1,
      (Classical.choose_spec h).2⟩
  | n + 1 =>
    (Classical.choose (linkedStepExists sim L n (linkedTargetState sim L n))).2

/-- Target event fragment chosen for unit interval `[n, n + 1)`. -/
noncomputable def linkedTargetEvents {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) (n : Nat) :
    List (GeneralTimed.Event Act) :=
  (Classical.choose (linkedStepExists sim L n (linkedTargetState sim L n))).1

theorem linkedTarget_exec {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) (n : Nat) :
    GeneralTimed.Execution B (linkedTargetState sim L n).1 (linkedTargetEvents sim L n)
      (linkedTargetState sim L (n + 1)).1 :=
  (Classical.choose_spec (linkedStepExists sim L n (linkedTargetState sim L n))).1

theorem linkedTarget_observe {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) (n : Nat) :
    GeneralTimed.observe B.role (n : Real) (linkedTargetEvents sim L n) =
      GeneralTimed.observe A.role (n : Real) (L.events n) :=
  (Classical.choose_spec (linkedStepExists sim L n (linkedTargetState sim L n))).2

/-- Transfer a linked unit execution of `A` to a linked unit execution of `B`
with identical unit-interval observations. -/
noncomputable def transferLinkedExecution {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) :
    GeneralTimedAdmissible.LinkedUnitExecution B where
  state := fun n => (linkedTargetState sim L n).1
  events := linkedTargetEvents sim L
  initial := (Classical.choose_spec (sim.init (L.state 0) L.initial)).1
  exec := linkedTarget_exec sim L
  endTime := fun n => by
    rw [linkedTarget_observe sim L n]
    exact L.endTime n
  strict := fun n entry hmem => by
    rw [linkedTarget_observe sim L n] at hmem
    exact L.strict n entry hmem

theorem transferLinkedExecution_trace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    (L : GeneralTimedAdmissible.LinkedUnitExecution A) :
    (transferLinkedExecution sim L).trace = L.trace := by
  funext n
  exact congrArg Prod.fst (linkedTarget_observe sim L n)

/-- Admissible timed trace inclusion via linked unit executions. -/
theorem admissibleTrace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    {β : GeneralTimedAdmissible.UnitTimedTrace Act}
    (h : GeneralTimedAdmissible.HasAdmissibleTrace A β) :
    GeneralTimedAdmissible.HasAdmissibleTrace B β := by
  obtain ⟨L, htr⟩ :=
    (GeneralTimedAdmissible.hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mp h
  exact (GeneralTimedAdmissible.hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mpr
    ⟨transferLinkedExecution sim L, (transferLinkedExecution_trace sim L).trans htr⟩

end TimedSimulation

end DistributedAlgorithms.IOA
