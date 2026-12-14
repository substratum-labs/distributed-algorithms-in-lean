import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import DistributedAlgorithms.IOA

/-! General timed automata with explicit time passage, following Lynch,
*Distributed Algorithms*, §23.2.1. -/

namespace DistributedAlgorithms.IOA.GeneralTimed

/-- A discrete signature and transition system with a positive-real delay relation.
Discrete inputs need not be enabled. Delay composition and strict interpolation
constrain existing transitions without requiring time to pass in every state. -/
structure Automaton (State Action : Type) where
  role : Action → Role
  initial : State → Prop
  initialized : ∃ s, initial s
  discrete : State → Action → State → Prop
  discrete_labeled : ∀ {s a t}, discrete s a t → role a ≠ .absent
  delay : State → Real → State → Prop
  delay_pos : ∀ {s d t}, delay s d t → 0 < d
  delay_add : ∀ {s t u d e}, delay s d t → delay t e u → delay s (d + e) u
  delay_split : ∀ {s t d e}, delay s d t → 0 < e → e < d →
    ∃ u, delay s e u ∧ delay u (d - e) t

inductive Event (Action : Type) where
  | act (action : Action)
  | wait (duration : Real)

def Event.duration : Event Action → Real
  | .act _ => 0
  | .wait d => d

def Step (A : Automaton S Act) (s : S) (event : Event Act) (t : S) : Prop :=
  match event with
  | .act a => A.discrete s a t
  | .wait d => A.delay s d t

inductive Execution (A : Automaton S Act) : S → List (Event Act) → S → Prop where
  | nil (s) : Execution A s [] s
  | cons {s t u event events} :
      Step A s event t → Execution A t events u → Execution A s (event :: events) u

def FiniteRun (A : Automaton S Act) (s : S) (events : List (Event Act)) (t : S) : Prop :=
  A.initial s ∧ Execution A s events t

def visible (role : Act → Role) (a : Act) : Bool :=
  role a == .input || role a == .output

/-- Observable action timestamps, paired with the final time even when the trace is empty.
The initial time parameter also permits observation of a fragment of a longer run. -/
def observe (role : Act → Role) (now : Real) :
    List (Event Act) → List (Act × Real) × Real
  | [] => ([], now)
  | .wait d :: tail => observe role (now + d) tail
  | .act a :: tail =>
      let rest := observe role now tail
      (if visible role a then (a, now) :: rest.1 else rest.1, rest.2)

theorem Execution.combine_waits {A : Automaton S Act}
    {s t : S} {d e : Real} {events : List (Event Act)}
    (run : Execution A s (.wait d :: .wait e :: events) t) :
    Execution A s (.wait (d + e) :: events) t := by
  cases run with
  | cons first rest =>
    cases rest with
    | cons second tail => exact .cons (A.delay_add first second) tail

theorem Execution.split_wait {A : Automaton S Act}
    {s t : S} {d e : Real} {events : List (Event Act)}
    (run : Execution A s (.wait d :: events) t) (pos : 0 < e) (lt : e < d) :
    Execution A s (.wait e :: .wait (d - e) :: events) t := by
  cases run with
  | cons delay tail =>
    obtain ⟨_, first, second⟩ := A.delay_split delay pos lt
    exact .cons first (.cons second tail)

theorem observe_combine_waits (role : Act → Role) (now d e : Real)
    (events : List (Event Act)) :
    observe role now (.wait d :: .wait e :: events) =
      observe role now (.wait (d + e) :: events) := by
  simp only [observe, add_assoc]

theorem observe_split_wait (role : Act → Role) (now d e : Real)
    (events : List (Event Act)) :
    observe role now (.wait d :: events) =
      observe role now (.wait e :: .wait (d - e) :: events) := by
  rw [observe_combine_waits]
  rw [show e + (d - e) = d by linarith]

/-- An infinite execution includes a step at every index. Admissibility below is a
separate condition on elapsed time, so infinite discrete activity may be Zeno. -/
structure InfiniteRun (A : Automaton S Act) where
  state : Nat → S
  event : Nat → Event Act
  initial : A.initial (state 0)
  step : ∀ k, Step A (state k) (event k) (state (k + 1))

def elapsed (event : Nat → Event Act) : Nat → Real
  | 0 => 0
  | k + 1 => elapsed event k + (event k).duration

def InfiniteRun.Admissible {A : Automaton S Act} (r : InfiniteRun A) : Prop :=
  ∀ bound : Real, ∃ k, bound < elapsed r.event k

/-- A point of the infinite timed trace, indexed by its step in the execution.
Internal and delay steps have no observation. The visible subsequence has the
order of these indices even if it has only finitely many entries. -/
def InfiniteRun.observation {A : Automaton S Act} (r : InfiniteRun A)
    (k : Nat) : Option (Act × Real) :=
  match r.event k with
  | .act a => if visible A.role a then some (a, elapsed r.event k) else none
  | .wait _ => none

theorem InfiniteRun.elapsed_mono {A : Automaton S Act} (r : InfiniteRun A) :
    Monotone (elapsed r.event) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := r.step k
  cases hk : r.event k with
  | act a => simp [elapsed, hk, Event.duration]
  | wait d =>
    rw [hk] at h
    have pos := A.delay_pos h
    simp only [elapsed, hk, Event.duration]
    linarith

/-- Use the same discrete compatibility conditions as I/O automata. -/
def Compatible (A : Automaton S Act) (B : Automaton T Act) : Prop :=
  ∀ a, (A.role a = .output → B.role a ≠ .output) ∧
    (A.role a = .internal → B.role a = .absent) ∧
    (B.role a = .internal → A.role a = .absent)

def Participates (A : Automaton S Act) (s : S) (a : Act) (t : S) : Prop :=
  if A.role a = .absent then t = s else A.discrete s a t

/-- All components take the same delay. A component stutters only on discrete
actions outside its signature. -/
def product (A : Automaton S Act) (B : Automaton T Act) (_compat : Compatible A B) :
    Automaton (S × T) Act where
  role a := combinedRole (A.role a) (B.role a)
  initial s := A.initial s.1 ∧ B.initial s.2
  initialized := by
    obtain ⟨s, hs⟩ := A.initialized
    obtain ⟨t, ht⟩ := B.initialized
    exact ⟨(s, t), hs, ht⟩
  discrete s a t := combinedRole (A.role a) (B.role a) ≠ .absent ∧
    Participates A s.1 a t.1 ∧ Participates B s.2 a t.2
  discrete_labeled h := h.1
  delay s d t := A.delay s.1 d t.1 ∧ B.delay s.2 d t.2
  delay_pos h := A.delay_pos h.1
  delay_add h₁ h₂ := ⟨A.delay_add h₁.1 h₂.1, B.delay_add h₁.2 h₂.2⟩
  delay_split h pos lt := by
    obtain ⟨s, hs, hs'⟩ := A.delay_split h.1 pos lt
    obtain ⟨t, ht, ht'⟩ := B.delay_split h.2 pos lt
    exact ⟨(s, t), ⟨hs, ht⟩, ⟨hs', ht'⟩⟩

/-- A component's execution on a common schedule. Positions for absent discrete
actions are alignment slots, while every delay must be an actual transition. -/
def AlignedStep (A : Automaton S Act) (s : S) (event : Event Act) (t : S) : Prop :=
  match event with
  | .act a => Participates A s a t
  | .wait d => A.delay s d t

/-- A scheduled discrete label must belong to the signature; delays always belong. -/
def LabelPresent (role : Act → Role) : Event Act → Prop
  | .act a => role a ≠ .absent
  | .wait _ => True

theorem product_step_iff {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} (event : Event Act) :
    Step (product A B compat) s event t ↔
      LabelPresent (product A B compat).role event ∧
      AlignedStep A s.1 event t.1 ∧ AlignedStep B s.2 event t.2 := by
  cases event with
  | act a => rfl
  | wait d => simp [Step, AlignedStep, product, LabelPresent]

/-- Projection deletes absent discrete actions and retains every delay. -/
def project (A : Automaton S Act) : List (Event Act) → List (Event Act) :=
  List.filter fun
    | .act a => A.role a != .absent
    | .wait _ => true

theorem project_left {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} {events : List (Event Act)}
    (run : Execution (product A B compat) s events t) :
    Execution A s.1 (project A events) t.1 := by
  induction run with
  | nil => exact .nil _
  | @cons s mid t event events step _ ih =>
    have h := ((product_step_iff compat event).mp step).2.1
    cases event with
    | wait d => exact .cons h ih
    | act a =>
      by_cases ha : A.role a = .absent
      · have eq : mid.1 = s.1 := by simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha, eq] using ih
      · have localStep : A.discrete s.1 a mid.1 := by
          simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha] using (Execution.cons (event := .act a) localStep ih)

theorem project_right {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} {events : List (Event Act)}
    (run : Execution (product A B compat) s events t) :
    Execution B s.2 (project B events) t.2 := by
  induction run with
  | nil => exact .nil _
  | @cons s mid t event events step _ ih =>
    have h := ((product_step_iff compat event).mp step).2.2
    cases event with
    | wait d => exact .cons h ih
    | act a =>
      by_cases ha : B.role a = .absent
      · have eq : mid.2 = s.2 := by simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha, eq] using ih
      · have localStep : B.discrete s.2 a mid.2 := by
          simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha] using (Execution.cons (event := .act a) localStep ih)

theorem observe_project (A : Automaton S Act) (now : Real) (events : List (Event Act)) :
    observe A.role now (project A events) = observe A.role now events := by
  induction events generalizing now with
  | nil => rfl
  | cons event events ih =>
    cases event with
    | wait d => exact ih _
    | act a =>
      by_cases ha : A.role a = .absent
      · simpa [project, ha, observe, visible] using ih now
      · have hp : project A (.act a :: events) = .act a :: project A events := by
          simp [project, ha]
        rw [hp, observe, observe, ih now]

theorem Execution.uncons {A : Automaton S Act} {s t : S} {event : Event Act}
    {events : List (Event Act)} (run : Execution A s (event :: events) t) :
    ∃ mid, Step A s event mid ∧ Execution A mid events t := by
  cases run with
  | cons step tail => exact ⟨_, step, tail⟩

private theorem nil_target {A : Automaton S Act} {s t : S}
    (run : Execution A s [] t) : t = s := by
  cases run
  rfl

private theorem unproject_head {A : Automaton S Act} {s t : S} {event : Event Act}
    {events : List (Event Act)}
    (run : Execution A s (project A (event :: events)) t) :
    ∃ mid, AlignedStep A s event mid ∧ Execution A mid (project A events) t := by
  cases event with
  | wait d => exact Execution.uncons run
  | act a =>
    by_cases ha : A.role a = .absent
    · exact ⟨s, by simp [AlignedStep, Participates, ha], by simpa [project, ha] using run⟩
    · have full : Execution A s (.act a :: project A events) t := by
        simpa [project, ha] using run
      obtain ⟨mid, step, tail⟩ := full.uncons
      exact ⟨mid, by simpa [AlignedStep, Participates, ha, Step] using step, tail⟩

/-- Given a common schedule, matching component executions paste to a
product execution. A label outside both signatures cannot be inserted. -/
theorem paste {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} {events : List (Event Act)}
    (labels : ∀ a, Event.act a ∈ events → (product A B compat).role a ≠ .absent)
    (left : Execution A s.1 (project A events) t.1)
    (right : Execution B s.2 (project B events) t.2) :
    Execution (product A B compat) s events t := by
  induction events generalizing s with
  | nil =>
    change Execution A s.1 [] t.1 at left
    change Execution B s.2 [] t.2 at right
    have left_eq : t.1 = s.1 := nil_target left
    have right_eq : t.2 = s.2 := nil_target right
    rw [Prod.ext left_eq right_eq]
    exact .nil _
  | cons event events ih =>
    have valid : LabelPresent (product A B compat).role event := by
      cases event with
      | act a => exact labels a List.mem_cons_self
      | wait d => trivial
    obtain ⟨midL, stepL, tailL⟩ := unproject_head left
    obtain ⟨midR, stepR, tailR⟩ := unproject_head right
    have step : Step (product A B compat) s event (midL, midR) :=
      (product_step_iff compat event).mpr ⟨valid, stepL, stepR⟩
    exact .cons step (ih (fun a ha => labels a (List.mem_cons_of_mem _ ha)) tailL tailR)

end DistributedAlgorithms.IOA.GeneralTimed
