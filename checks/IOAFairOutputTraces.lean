import DistributedAlgorithms.IOA.FairOutputTraces

/-! Ordinary and fair satisfaction in Lynch, Example 8.5.1, printed p. 217. -/
namespace DistributedAlgorithms.IOA.FairOutputTraces.Checks

/-- An ordinary execution may stop immediately. The empty word has no fair witness. -/
example : IsTrace emitter (Word.ofList []) ∧ ¬ IsFairTrace tasks (Word.ofList []) := by
  refine ⟨empty_trace emitter, fun fair => ?_⟩
  obtain ⟨i, hi⟩ := (fairly_satisfies_one.2 _ fair).2
  simp [Word.ofList] at hi

/-- At the end of any finite path, task 1 still has a transition. -/
example {r : Path Unit (Action Empty)} {xs} (finite : r.events = Word.ofList xs) :
    ¬ r.Fair tasks := by
  intro fair
  exact ((r.fair_iff_of_finite tasks finite).1 fair true) ⟨.one, (), rfl, Or.inr rfl⟩

private def ones : Word (Action Empty) := Word.ofStream (fun _ => .one)

/-- Every step emits 1. Its task acts on every turn and the task for 2 is always disabled. -/
theorem ones_fair_trace : IsFairTrace tasks ones := by
  let r : Path Unit (Action Empty) := ⟨(), Word.ofStream (fun _ => (.one, ()))⟩
  refine ⟨r, ⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · intro n a t event
    change some (Action.one, ()) = some (a, t) at event
    cases event
    exact Or.inr rfl
  · apply (r.fair_iff_of_infinite tasks rfl).2
    intro c
    cases c with
    | false =>
      right
      refine fun n => ⟨n, le_rfl, ?_⟩
      rintro ⟨a, t, member, step⟩
      change a = .two at member
      subst a
      rcases step with h | h <;> contradiction
    | true => exact Or.inl (fun n => ⟨n, le_rfl, rfl⟩)
  · have actions : r.actions = ones := Word.filterMap_ofStream _ _ _ (fun _ => rfl)
    rw [Path.observable, actions]
    exact Word.filterMap_ofStream _ _ _ (fun _ => rfl)

/-- The same fair word is accepted by the output property and rejected by the input property. -/
example : containsOne.accepts ones ∧ ¬ containsZero.accepts ones := by
  refine ⟨fairly_satisfies_one.2 _ ones_fair_trace, ?_⟩
  rintro ⟨_, i, hi⟩
  cases hi

example (A : Automaton S (Action Hidden)) (P : TaskPartition A) :
    ¬ containsOne.Satisfies A ∧ ¬ containsZero.FairSatisfies P :=
  ⟨not_satisfies_one A, not_fairly_satisfies_zero P⟩

#print axioms fairly_satisfies_one
#print axioms empty_trace
#print axioms not_satisfies_one
#print axioms fair_execution_without_inputs
#print axioms not_fairly_satisfies_zero
#print axioms ones_fair_trace

end DistributedAlgorithms.IOA.FairOutputTraces.Checks
