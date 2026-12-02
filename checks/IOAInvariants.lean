import DistributedAlgorithms.IOA.Invariants

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.Validity

namespace IOAInvariantsChecks

/-- The reachable prestate supplies an earlier invariant in a later induction. -/
example {A : Automaton S Act} {P Q : S → Prop} (earlier : A.IsInvariant Q)
    (start : ∀ s, A.initial s → P s)
    (step : ∀ {s a t}, Q s → P s → A.step s a t → P t) : A.IsInvariant P :=
  Automaton.isInvariant_of_step start (fun reach => step (earlier _ reach))

theorem matching_input (v : V) : (property V).accepts (Word.ofList [.init v, .decide v]) := by
  constructor
  · apply (Word.over_ofList_iff ..).2
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  · intro i w hit
    cases i with
    | zero => cases hit
    | succ i =>
      cases i with
      | zero => cases hit; exact ⟨0, by decide, rfl⟩
      | succ i => simp [Word.ofList] at hit

/-- A later matching input in the suffix cannot repair the mismatch at index one. -/
theorem wrong_value {u v : V} (different : u ≠ v) (tail : List (Action V)) :
    ¬ (property V).accepts (Word.ofList (.init u :: .decide v :: tail)) := by
  intro accepted
  obtain ⟨j, before, input⟩ := accepted.2 1 v rfl
  obtain rfl : j = 0 := by omega
  exact different (Action.init.inj (Option.some.inj input))

theorem late_input (v : V) : ¬ (property V).accepts (Word.ofList [.decide v, .init v]) := by
  intro accepted
  obtain ⟨j, before, _⟩ := accepted.2 0 v rfl
  exact Nat.not_lt_zero j before

/-- A single input can witness every decision in an infinite word. -/
theorem matching_stream (v : V) :
    (property V).accepts (Word.ofStream fun | 0 => .init v | _+1 => .decide v) := by
  constructor
  · intro i a hit
    cases i <;> cases hit <;> rfl
  · intro i w hit
    cases i with
    | zero => cases hit
    | succ i => cases hit; exact ⟨0, Nat.zero_lt_succ _, rfl⟩

/-- An internal step toggles a bit. While the bit is set, the machine can
output any value. Its external signature agrees with the validity specification. -/
def machine (V : Type) : Automaton Bool (Action V) where
  role
    | .init _ => .input
    | .decide _ => .output
    | .other => .internal
  initial s := s = false
  step s a t := match a with
    | .init _ => t = s
    | .decide _ => s = true ∧ t = s
    | .other => t = !s
  initialized := ⟨false, rfl⟩
  step_labeled := by intro s a t _; cases a <;> intro h <;> cases h
  input_enabled := by
    intro s a input
    cases a with
    | init => exact ⟨s, rfl⟩
    | decide | other => cases input

theorem machine_matches (V : Type) : (Validity.signature V).Matches (machine V) := by
  constructor <;> intro a <;> cases a <;> simp [Validity.signature, machine]

/-- Even a prehistory containing the internal label leaves this output enabled
exactly when the original bit is set. -/
theorem decision_enabled (s : Bool) (h : List (Action V)) (v : V) :
    (∃ q, (machine V).withHistory.step (s, h) (.decide v) q) ↔ s = true :=
  (Automaton.withHistory_enabled_iff (A := machine V) s h (.decide v)).trans
    ⟨fun ⟨_, st⟩ => st.1, fun on => ⟨s, on, rfl⟩⟩

/-- The bit changes but the history stays fixed, for every prehistory. -/
theorem internal_step (h : List (Action V)) :
    (machine V).role .other = .internal ∧ (machine V).withHistory.step (false, h) .other (true, h) :=
  ⟨rfl, rfl, (List.append_nil h).symm⟩

/-- The lifted run records both external actions in order, even when their values differ. -/
theorem observed_run (u v : V) :
    InitialExecution (machine V).withHistory (false, []) [.init u, .other, .decide v]
      (true, [.init u, .decide v]) := by
  refine ⟨⟨rfl, rfl⟩, .cons (t := (false, [.init u])) ⟨rfl, rfl⟩ ?_⟩
  exact .cons (internal_step [.init u]).2
    (.cons (t := (true, [.init u, .decide v])) ⟨⟨rfl, rfl⟩, rfl⟩ (.nil _))

theorem matching_internal_run (v : V) :
    InitialExecution (machine V).withHistory (false, []) [.init v, .other, .decide v]
      (true, [.init v, .decide v]) ∧
    trace (machine V) [.init v, .other, .decide v] = [.init v, .decide v] ∧
    (property V).accepts (Word.ofList [.init v, .decide v]) :=
  ⟨observed_run v v, rfl, matching_input v⟩

/-- Hiding the decision output changes its role and removes one more visible
letter. The middle action was internal in the original machine. -/
theorem hiding_decision_output (v : V) :
    let hidden := hide (machine V) (fun | .decide _ => true | _ => false)
    (machine V).role (.decide v) = .output ∧ hidden.role (.decide v) = .internal ∧
      trace hidden [.init v, .other, .decide v] = [.init v] :=
  ⟨rfl, rfl, rfl⟩

/-- The same machine can produce a counterexample. Its reachable history
refutes satisfaction through the invariant characterization. -/
theorem machine_violates_validity : ¬ (property Bool).Satisfies (machine Bool) := by
  intro sat
  have inv := (satisfies_iff_invariant (machine_matches Bool)).mp sat
  have reach : (machine Bool).withHistory.Reachable (true, [.init false, .decide true]) :=
    ⟨_, _, observed_run false true⟩
  exact wrong_value (by decide : false ≠ true) [] (inv _ reach)

#print axioms Execution.snoc
#print axioms Path.IsExecution.reachable_at
#print axioms Automaton.IsInvariant
#print axioms Automaton.Reachable.step
#print axioms Automaton.isInvariant_of_step
#print axioms Automaton.IsInvariant.stateAt
#print axioms Automaton.withHistory
#print axioms Automaton.withHistory_enabled_iff
#print axioms Automaton.execution_withHistory_iff
#print axioms Automaton.exists_reachable_withHistory_iff
#print axioms Automaton.withHistory_invariant_iff
#print axioms Word.filterMap_mono
#print axioms Word.isLUB_filterMap
#print axioms Path.IsExecution.finiteTrace_cut
#print axioms TraceProperty.finiteTrace_iff_all_traces
#print axioms Validity.Action
#print axioms Validity.signature
#print axioms Validity.EarlierInput
#print axioms Validity.property
#print axioms Validity.accepts_nil
#print axioms Validity.property_isSafety
#print axioms Validity.finiteTrace_iff_invariant
#print axioms Validity.satisfies_iff_invariant
#print axioms Validity.satisfies_of_step
#print axioms matching_input
#print axioms wrong_value
#print axioms late_input
#print axioms matching_stream
#print axioms machine
#print axioms machine_matches
#print axioms decision_enabled
#print axioms internal_step
#print axioms observed_run
#print axioms matching_internal_run
#print axioms hiding_decision_output
#print axioms machine_violates_validity

end IOAInvariantsChecks
