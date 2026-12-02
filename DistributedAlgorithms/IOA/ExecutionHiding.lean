import DistributedAlgorithms.IOA.Hide
import DistributedAlgorithms.IOA.ExecutionPath

/-! Hiding output actions in finite and infinite executions
(Lynch, *Distributed Algorithms*, §8.2.2, p. 212).

`hideOutputs` takes a membership predicate and a proof that each member is an
output. Classical decidability supplies its Boolean selector for an arbitrary
subset of an arbitrary action type. Hiding keeps the same path and filters
only its observable word. -/
namespace DistributedAlgorithms.IOA

namespace Path

/-- Both execution predicates use the same start state and word of (action, poststate) pairs. -/
theorem isExecution_hide_iff (r : Path S Act) (A : Automaton S Act) (H : Act → Bool) :
    r.IsExecution (hide A H) ↔ r.IsExecution A := Iff.rfl

/-- Filtering the original observation keeps the unselected occurrences in order. -/
theorem observable_hide (r : Path S Act) (A : Automaton S Act) (H : Act → Bool) :
    r.observable (hide A H) = (r.observable A).filter (fun a => !H a) := by
  unfold observable
  rw [Word.filter_filter]
  congr 1
  funext a
  cases hr : A.role a <;> cases hh : H a <;> simp [external, hide, hr, hh]

/-- For a finite list of events, the word law recovers the list formula of `trace_hide`. -/
theorem observable_hide_of_finite (r : Path S Act) (A : Automaton S Act) (H : Act → Bool)
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    r.observable (hide A H) = Word.ofList ((trace A (xs.map Prod.fst)).filter (fun a => !H a)) := by
  rw [observable_hide, observable_of_finite r A finite, Word.filter_ofList]

end Path

/-- The traces after hiding form the image of the original traces under deletion. -/
theorem isTrace_hide_iff (A : Automaton S Act) (H : Act → Bool) (w : Word Act) :
    IsTrace (hide A H) w ↔ ∃ v, IsTrace A v ∧ v.filter (fun a => !H a) = w := by
  constructor
  · rintro ⟨r, run, rfl⟩
    exact ⟨r.observable A, ⟨r, (r.isExecution_hide_iff A H).1 run, rfl⟩,
      (r.observable_hide A H).symm⟩
  · rintro ⟨v, ⟨r, run, rfl⟩, rfl⟩
    exact ⟨r, (r.isExecution_hide_iff A H).2 run, r.observable_hide A H⟩

section Outputs

variable (A : Automaton S Act) (selected : Act → Prop) [DecidablePred selected]
variable (outputs : ∀ a, selected a → A.role a = .output)

/-- Reclassify the selected subset of outputs as internal actions (§8.2.2). -/
def hideOutputs (_outputs : ∀ a, selected a → A.role a = .output) : Automaton S Act :=
  hide A (fun a => decide (selected a))

/-- Members become internal. Every label outside the subset keeps its original role. -/
theorem hideOutputs_role (a : Act) :
    (hideOutputs A selected outputs).role a = if selected a then .internal else A.role a := by
  by_cases h : selected a
  · simp [hideOutputs, hide, h, outputs a h]
  · cases hr : A.role a <;> simp [hideOutputs, hide, h, hr]

theorem Path.isExecution_hideOutputs_iff (r : Path S Act) :
    r.IsExecution (hideOutputs A selected outputs) ↔ r.IsExecution A :=
  r.isExecution_hide_iff A _

theorem Path.observable_hideOutputs (r : Path S Act) :
    r.observable (hideOutputs A selected outputs) =
      (r.observable A).filter (fun a => !decide (selected a)) :=
  r.observable_hide A _

/-- A word is a trace after hiding outputs exactly when deleting their occurrences
from some original trace gives that word. -/
theorem isTrace_hideOutputs_iff (w : Word Act) :
    IsTrace (hideOutputs A selected outputs) w ↔
      ∃ v, IsTrace A v ∧ v.filter (fun a => !decide (selected a)) = w :=
  isTrace_hide_iff A _ w

end Outputs
end DistributedAlgorithms.IOA
