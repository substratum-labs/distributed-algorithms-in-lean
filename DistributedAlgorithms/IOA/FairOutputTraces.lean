import DistributedAlgorithms.IOA.FairExtension
import DistributedAlgorithms.IOA.TracePropertyComposition

/-! Lynch, *Distributed Algorithms*, §8.5.2, Example 8.5.1, printed p. 217.
The input is 0 and the outputs are 1 and 2. Other labels can be private to an
implementing automaton. -/
namespace DistributedAlgorithms.IOA.FairOutputTraces

inductive Action (Hidden : Type) where
  | zero | one | two
  | other (label : Hidden)

variable {Hidden : Type}

/-- Exactly the three named actions are external. -/
def interface : ExternalSignature (Action Hidden) where
  role
    | .zero => .input
    | .one | .two => .output
    | .other _ => .absent
  noInternal a := by cases a <;> intro h <;> cases h

/-- A finite or infinite external word has the specified letter at some position. -/
def contains (letter : Action Hidden) : TraceProperty (Action Hidden) where
  sig := interface
  accepts w := w.Over interface.external ∧ ∃ i, w.get? i = some letter
  accepts_over h := h.1

abbrev containsOne : TraceProperty (Action Hidden) := contains .one
abbrev containsZero : TraceProperty (Action Hidden) := contains .zero

/-- At the single start state, either accept 0 or emit 1 and return to that state. -/
def emitter : Automaton Unit (Action Empty) where
  role := interface.role
  initial _ := True
  step _ a _ := a = .zero ∨ a = .one
  initialized := ⟨(), trivial⟩
  step_labeled := by rintro _ _ _ (rfl | rfl) <;> decide
  input_enabled := by
    intro _ a h
    cases a <;> first | exact ⟨(), Or.inl rfl⟩ | contradiction

/-- Each output has its own task. Only the task indexed by true can take a step. -/
def tasks : TaskPartition emitter where
  Task := Bool
  member c a := a = (if c then .one else .two)
  nonempty c := ⟨_, rfl⟩
  covers a := by
    cases a <;> simp [LocallyControlled, emitter, interface, Bool.exists_bool]
  disjoint := by
    intro c d a hc hd
    cases c <;> cases d <;> simp_all

private theorem occurs_filter_iff (w : Word α) (p : α → Bool) (a : α) :
    (∃ k, (w.filter p).get? k = some a) ↔ (∃ n, w.get? n = some a) ∧ p a = true := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, h⟩ := (Word.filterMap_get?_iff ..).1 hk
    obtain ⟨b, hb, kept⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.guard] at kept
    split at kept <;> simp_all
    exact ⟨_, hb⟩
  · rintro ⟨⟨n, hn⟩, keep⟩
    exact ⟨_, Word.filterMap_at_count w (Option.guard p) (n := n) (by simp [hn, Option.guard, keep])⟩

/-- Clause 1. The dedicated task stays enabled, even at a finite terminal state. -/
theorem fairly_satisfies_one : containsOne.FairSatisfies tasks := by
  refine ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ?_⟩
  rintro _ ⟨r, ⟨_, fair⟩, rfl⟩
  refine ⟨r.actions.over_filter (external emitter), ?_⟩
  have enabled (s : Unit) : tasks.Enabled true s := ⟨.one, (), rfl, Or.inr rfl⟩
  rcases fair true with acts | disabled
  · obtain ⟨n, _, a, t, event, member⟩ := acts 0
    change a = .one at member
    subst a
    apply (occurs_filter_iff r.actions (external emitter) .one).2
    exact ⟨⟨n, by simp [Path.actions, Word.get?_filterMap_some, event]⟩, rfl⟩
  · obtain ⟨n, _, off⟩ := disabled 0
    exact False.elim (off (enabled _))

/-- The zero-step execution exists at any chosen start. -/
theorem empty_trace (A : Automaton S (Action Hidden)) : IsTrace A (Word.ofList []) := by
  obtain ⟨s, hs⟩ := A.initialized
  exact (isTrace_ofList_iff_finiteTrace A []).2 ⟨s, s, [], hs, .nil s, rfl⟩

/-- Clause 2. Ordinary satisfaction includes the empty trace. -/
theorem not_satisfies_one (A : Automaton S (Action Hidden)) : ¬ containsOne.Satisfies A := by
  intro sat
  obtain ⟨i, hi⟩ := (sat.2 _ (empty_trace A)).2
  simp [Word.ofList] at hi

/-- Theorem 8.7 with an empty prescribed input word, scheduled from a start state. -/
theorem fair_execution_without_inputs {A : Automaton S (Action Hidden)} (P : TaskPartition A) :
    ∃ r : Path S (Action Hidden), r.IsFairExecution P ∧ r.inputs A = Word.ofList [] := by
  obtain ⟨s, hs⟩ := A.initialized
  obtain ⟨r, start, legal, fair, inputs⟩ := FairExtension.exists_suffix P (Word.ofList []) s
    (fun i _ hi => by simp [Word.ofList] at hi)
  exact ⟨r, ⟨⟨start ▸ hs, legal⟩, fair⟩, inputs⟩

/-- Clause 3. Even with hidden steps, a visible 0 would survive the input filter. -/
theorem not_fairly_satisfies_zero {A : Automaton S (Action Hidden)} (P : TaskPartition A) :
    ¬ containsZero.FairSatisfies P := by
  intro sat
  obtain ⟨r, fair, noInputs⟩ := fair_execution_without_inputs P
  have tr : IsFairTrace P (r.observable A) := ⟨r, fair, rfl⟩
  have visible := (sat.2 _ tr).2
  have source := ((occurs_filter_iff r.actions (external A) .zero).1 visible).1
  have input := (sat.1.1 .zero).1 rfl
  obtain ⟨i, hi⟩ := (occurs_filter_iff r.actions (inputRole A) .zero).2
    ⟨source, by simp [inputRole, input]⟩
  change (r.inputs A).get? i = _ at hi
  simp [noInputs, Word.ofList] at hi

end DistributedAlgorithms.IOA.FairOutputTraces
