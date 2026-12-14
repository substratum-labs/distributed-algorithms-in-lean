import DistributedAlgorithms.IOA.GeneralTimed

/-! Explicit finite paths and wait subdivision for general timed automata. -/

namespace DistributedAlgorithms.IOA.GeneralTimed

/-- An explicit finite execution path recording each step event together with its
exact successor state (including every intermediate state and internal action). -/
inductive ExecutionPath {S Act : Type} (A : Automaton S Act) :
    S → List (Event Act × S) → S → Prop where
  | nil (s : S) : ExecutionPath A s [] s
  | cons {s mid t : S} {event : Event Act} {tail : List (Event Act × S)} :
      Step A s event mid →
      ExecutionPath A mid tail t →
      ExecutionPath A s ((event, mid) :: tail) t

/-- An initial finite execution path of `A`. -/
def FiniteRunPath {S Act : Type} (A : Automaton S Act)
    (s : S) (steps : List (Event Act × S)) (t : S) : Prop :=
  A.initial s ∧ ExecutionPath A s steps t

/-- Extract the underlying event list from an explicit execution path. -/
def pathEvents {S Act : Type} (steps : List (Event Act × S)) : List (Event Act) :=
  steps.map Prod.fst

/-- Final state reached along an explicit path starting from `s`. -/
def pathEnd {S Act : Type} (s : S) : List (Event Act × S) → S
  | [] => s
  | (_, mid) :: tail => pathEnd mid tail

/-- Pointwise projection of a product path onto the left component's states,
retaining all events so absent actions are accounted for by `PathRefines`. -/
def projectPathLeft {S T Act : Type}
    (steps : List (Event Act × (S × T))) : List (Event Act × S) :=
  steps.map fun entry => (entry.1, entry.2.1)

/-- Pointwise projection of a product path onto the right component's states,
retaining all events so absent actions are accounted for by `PathRefines`. -/
def projectPathRight {S T Act : Type}
    (steps : List (Event Act × (S × T))) : List (Event Act × T) :=
  steps.map fun entry => (entry.1, entry.2.2)

theorem ExecutionPath.uncons {S Act : Type} {A : Automaton S Act}
    {s mid t : S} {event : Event Act} {tail : List (Event Act × S)}
    (path : ExecutionPath A s ((event, mid) :: tail) t) :
    Step A s event mid ∧ ExecutionPath A mid tail t := by
  cases path with
  | cons step tailPath => exact ⟨step, tailPath⟩

theorem ExecutionPath.nil_eq {S Act : Type} {A : Automaton S Act}
    {s t : S} (path : ExecutionPath A s [] t) : t = s := by
  cases path
  rfl

theorem ExecutionPath.toExecution {S Act : Type} {A : Automaton S Act}
    {s t : S} {steps : List (Event Act × S)}
    (path : ExecutionPath A s steps t) :
    Execution A s (pathEvents steps) t := by
  induction path with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons step ih

theorem ExecutionPath.ofExecution {S Act : Type} {A : Automaton S Act}
    {s t : S} {events : List (Event Act)}
    (run : Execution A s events t) :
    ∃ steps, pathEvents steps = events ∧ ExecutionPath A s steps t := by
  induction run with
  | nil s => exact ⟨[], rfl, .nil s⟩
  | @cons s mid t event events step _ ih =>
    obtain ⟨tail, htail, tailPath⟩ := ih
    exact ⟨(event, mid) :: tail, congrArg (List.cons event) htail, .cons step tailPath⟩

theorem ExecutionPath.pathEnd_eq {S Act : Type} {A : Automaton S Act}
    {s t : S} {steps : List (Event Act × S)}
    (path : ExecutionPath A s steps t) :
    pathEnd s steps = t := by
  induction path with
  | nil _ => rfl
  | cons _ _ ih => exact ih

/-- `PathRefines A s refined orig` certifies that, starting from local state `s`,
the path `refined` refines `orig` by:
- preserving every discrete step present in `A` (both visible and internal) with its
  exact successor state;
- dropping only discrete actions absent from `A` while keeping the local state unchanged;
- keeping every original wait with identical boundaries, allowing an individual wait
  to split into smaller positive waits without ever merging separate original waits. -/
inductive PathRefines {S Act : Type} (A : Automaton S Act) :
    S → List (Event Act × S) → List (Event Act × S) → Prop where
  | nil (s : S) : PathRefines A s [] []
  | act {s mid : S} {a : Act} {refinedTail origTail : List (Event Act × S)} :
      A.role a ≠ .absent →
      PathRefines A mid refinedTail origTail →
      PathRefines A s ((.act a, mid) :: refinedTail) ((.act a, mid) :: origTail)
  | dropAbsent {s : S} {a : Act} {refinedTail orig : List (Event Act × S)} :
      A.role a = .absent →
      PathRefines A s refinedTail orig →
      PathRefines A s ((.act a, s) :: refinedTail) orig
  | waitExact {s mid : S} {d : Real} {refinedTail origTail : List (Event Act × S)} :
      0 < d →
      PathRefines A mid refinedTail origTail →
      PathRefines A s ((.wait d, mid) :: refinedTail) ((.wait d, mid) :: origTail)
  | waitSplit {s mid t : S} {d₁ d : Real} {refinedTail origTail : List (Event Act × S)} :
      0 < d₁ →
      d₁ < d →
      PathRefines A mid refinedTail ((.wait (d - d₁), t) :: origTail) →
      PathRefines A s ((.wait d₁, mid) :: refinedTail) ((.wait d, t) :: origTail)

theorem PathRefines.refl {S Act : Type} {A : Automaton S Act}
    {s t : S} {steps : List (Event Act × S)}
    (path : ExecutionPath A s steps t) :
    PathRefines A s steps steps := by
  induction path with
  | nil s => exact .nil s
  | @cons s mid t event tail step _ ih =>
    cases event with
    | act a => exact .act (A.discrete_labeled step) ih
    | wait d => exact .waitExact (A.delay_pos step) ih

theorem PathRefines.pathEnd_eq {S Act : Type} {A : Automaton S Act}
    {s : S} {refined orig : List (Event Act × S)}
    (href : PathRefines A s refined orig) :
    pathEnd s refined = pathEnd s orig := by
  induction href with
  | nil _ => rfl
  | act _ _ ih => exact ih
  | dropAbsent _ _ ih => exact ih
  | waitExact _ _ ih => exact ih
  | waitSplit _ _ _ ih => exact ih

private theorem observeActTrue {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (Event Act)) (h : visible role a = true) :
    observe role now (.act a :: tail) =
      ((a, now) :: (observe role now tail).1, (observe role now tail).2) := by
  simp [observe, h]

private theorem observeActFalse {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (Event Act)) (h : visible role a = false) :
    observe role now (.act a :: tail) = observe role now tail := by
  rcases hrest : observe role now tail with ⟨tr, fin⟩
  simp [observe, h, hrest]

/-- Path refinement preserves the component's timed observation. -/
theorem PathRefines.observe_eq {S Act : Type} {A : Automaton S Act}
    {s : S} {refined orig : List (Event Act × S)}
    (href : PathRefines A s refined orig) (now : Real) :
    observe A.role now (pathEvents refined) = observe A.role now (pathEvents orig) := by
  induction href generalizing now with
  | nil _ => rfl
  | @act s mid a refinedTail origTail _ _ ih =>
    cases hv : visible A.role a
    · change observe A.role now (.act a :: pathEvents refinedTail) =
        observe A.role now (.act a :: pathEvents origTail)
      rw [observeActFalse A.role now a _ hv,
        observeActFalse A.role now a _ hv]
      exact ih now
    · change observe A.role now (.act a :: pathEvents refinedTail) =
        observe A.role now (.act a :: pathEvents origTail)
      rw [observeActTrue A.role now a _ hv,
        observeActTrue A.role now a _ hv, ih now]
  | @dropAbsent s a refinedTail orig hAbs _ ih =>
    have hv : visible A.role a = false := by
      simp [visible, hAbs]
    change observe A.role now (.act a :: pathEvents refinedTail) =
      observe A.role now (pathEvents orig)
    rw [observeActFalse A.role now a (pathEvents refinedTail) hv]
    exact ih now
  | @waitExact s mid d refinedTail origTail _ _ ih =>
    exact ih (now + d)
  | @waitSplit s mid t d₁ d refinedTail origTail _ _ _ ih =>
    change observe A.role (now + d₁) (pathEvents refinedTail) =
      observe A.role (now + d) (pathEvents origTail)
    rw [ih (now + d₁)]
    change observe A.role ((now + d₁) + (d - d₁)) (pathEvents origTail) =
      observe A.role (now + d) (pathEvents origTail)
    rw [show (now + d₁) + (d - d₁) = now + d by linarith]

end DistributedAlgorithms.IOA.GeneralTimed
