import DistributedAlgorithms.IOA.FairExtensionPrefix
import DistributedAlgorithms.IOA.FairExtensionSchedule

/-! # Fair extension of finite prefixes
Nancy Lynch, *Distributed Algorithms*, §8.3, printed p. 215, Theorem 8.7
(1)–(4). Exercise 8.7 assigns the proof. Clause (3) constructs the suffix
from transitions. Clause (4) chooses a finite trace witness and applies (3).
Clauses (1) and (2) prescribe the empty suffix input word. -/
namespace DistributedAlgorithms.IOA

/-- The single execution obtained by joining a finite prefix to a fair legal
fragment. Both sides of the shared boundary are available without choosing
another execution. -/
structure Path.FairJoin {A : Automaton S Act} (P : TaskPartition A) (r : Path S Act)
    (xs : List (Act × S)) (s e : Path S Act) : Prop where
  prefix_events : r.events = Word.ofList xs
  suffix_start : s.start = r.stateAt xs.length
  path_eq : e = r.join xs s
  boundary : e.stateAt xs.length = s.start
  suffix_legal : s.Legal A
  suffix_fair : s.Fair P
  execution : e.IsFairExecution P

variable {A : Automaton S Act} (P : TaskPartition A)

/-- Theorem 8.7(3). Preserve the given path through its last poststate and
realize the prescribed finite or infinite input word in the suffix. -/
theorem fair_execution_extension_with_inputs {r : Path S Act} {xs : List (Act × S)}
    (run : r.IsExecution A) (finite : r.events = Word.ofList xs) {w : Word Act}
    (hw : InputWord A w) : ∃ s e, Path.FairJoin P r xs s e ∧ s.inputs A = w := by
  obtain ⟨s, start, legal, fair, inputs⟩ := FairExtension.exists_suffix P w (r.stateAt xs.length) hw
  exact ⟨s, r.join xs s, ⟨finite, start, rfl, (Path.join_state_le r s finite (Nat.le_refl _)).trans start.symm,
    legal, fair, ⟨⟨run.1, Path.join_legal run.2 finite start legal⟩,
      Path.join_fair P finite start fair⟩⟩, inputs⟩

/-- Theorem 8.7(4). The finite trace and the suffix inputs belong to the two
parts of the same fair execution, split at event position `xs.length`. -/
theorem fair_trace_extension_with_inputs {v : List Act} (tr : FiniteTrace A v) {w : Word Act}
    (hw : InputWord A w) :
    ∃ (r : Path S Act) (xs : List (Act × S)) (s e : Path S Act),
      r.IsExecution A ∧ r.events = Word.ofList xs ∧ r.observable A = Word.ofList v ∧
      Path.FairJoin P r xs s e ∧ s.inputs A = w := by
  obtain ⟨r, xs, run, finite, obs⟩ := finiteTrace_exists_path tr
  obtain ⟨s, e, join, inputs⟩ := fair_execution_extension_with_inputs P run finite hw
  exact ⟨r, xs, s, e, run, finite, obs, join, inputs⟩

private theorem empty_input_word (A : Automaton S Act) : InputWord A (Word.ofList []) :=
  fun n _ h => by simp [Word.ofList] at h

/-- Theorem 8.7(1). A finite initialized execution extends fairly with zero
further inputs. All original event/poststate pairs occur in the join. -/
theorem fair_execution_extension {r : Path S Act} {xs : List (Act × S)}
    (run : r.IsExecution A) (finite : r.events = Word.ofList xs) :
    ∃ s e, Path.FairJoin P r xs s e ∧ s.inputs A = Word.ofList [] :=
  fair_execution_extension_with_inputs P run finite (empty_input_word A)

/-- Theorem 8.7(2). A fair trace agrees with the given finite trace at each of
its positions. The witness can have additional external occurrences. -/
theorem fair_trace_extension {v : List Act} (tr : FiniteTrace A v) :
    ∃ u : Word Act, IsFairTrace P u ∧ ∀ i < v.length, u.get? i = v[i]? := by
  obtain ⟨r, xs, s, e, _, finite, obs, join, _⟩ :=
    fair_trace_extension_with_inputs P tr (empty_input_word A)
  have labels := Word.ofList_injective ((Path.observable_of_finite r A finite).symm.trans obs)
  refine ⟨e.observable A, ⟨e, join.execution, rfl⟩, ?_⟩
  intro i hi
  rw [join.path_eq, Path.join_observable, labels]
  exact Word.prepend_get?_lt _ _ hi

end DistributedAlgorithms.IOA
