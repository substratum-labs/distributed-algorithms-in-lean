import DistributedAlgorithms.IOA.ExecutionHiding

open DistributedAlgorithms.IOA

namespace IOAExecutionHidingChecks

inductive Label where
  | ready | read | tick (index : Nat) | work | unused

def role : Label → Role
  | .ready | .tick _ => .output
  | .read => .input
  | .work => .internal
  | .unused => .absent

def counter : Automaton Nat Label where
  role := role
  initial s := s = 0
  step s a t := role a ≠ .absent ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled := And.left
  input_enabled := fun s a h => ⟨s + 1, by simp [h]⟩

def isTick : Label → Bool
  | .tick _ => true
  | _ => false

theorem tick_is_output (a : Label) (h : isTick a) : counter.role a = .output := by
  cases a <;> first | rfl | contradiction

def hiddenCounter := hideOutputs counter (fun a => isTick a = true) tick_is_output

theorem hidden_roles (n : Nat) :
    hiddenCounter.role (.tick n) = .internal ∧ hiddenCounter.role .ready = .output ∧
    hiddenCounter.role .read = .input ∧ hiddenCounter.role .work = .internal ∧
    hiddenCounter.role .unused = .absent :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A tick separates the two retained letters. Every subsequent tick has a fresh index. -/
def labelAt : Nat → Label
  | 0 => .ready
  | 1 => .tick 0
  | 2 => .read
  | n+3 => .tick (n+1)

def run : Path Nat Label := ⟨0, Word.ofStream (fun n => (labelAt n, n+1))⟩

theorem stateAt_run (n : Nat) : run.stateAt n = n := by cases n <;> rfl

theorem run_execution : run.IsExecution counter := by
  refine ⟨rfl, ?_⟩
  intro n a t he
  change some (labelAt n, n+1) = some (a, t) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨?_, by rw [stateAt_run]⟩
  match n with
  | 0 | 1 | 2 | _+3 => exact Role.noConfusion

theorem hidden_execution : run.IsExecution hiddenCounter :=
  (run.isExecution_hideOutputs_iff counter _ tick_is_output).2 run_execution

/-- Every boundary after the read has another hidden transition to a larger state. -/
theorem hidden_tail (n : Nat) :
    run.events.get? (n+3) = some (.tick (n+1), n+4) ∧
    hiddenCounter.role (.tick (n+1)) = .internal ∧ run.stateAt (n+3) < run.stateAt (n+4) :=
  ⟨rfl, rfl, Nat.lt_succ_self (n+3)⟩

theorem original_observable : run.observable counter = Word.ofStream labelAt := by
  have actions : run.actions = Word.ofStream labelAt :=
    Word.filterMap_ofStream _ _ _ (fun _ => rfl)
  rw [Path.observable, actions, Word.filter]
  apply Word.filterMap_ofStream
  intro n
  match n with
  | 0 | 1 | 2 | _+3 => rfl

theorem hidden_observable : run.observable hiddenCounter = Word.ofList [.ready, .read] := by
  rw [hiddenCounter, Path.observable_hideOutputs, original_observable]
  let tail := Word.ofStream (fun n => Label.tick (n+1))
  have splitWord : Word.ofStream labelAt =
      Word.cons .ready (Word.cons (.tick 0) (Word.cons .read tail)) := by
    apply Word.ext
    funext n
    match n with
    | 0 | 1 | 2 | _+3 => rfl
  let keep := fun a => !decide (isTick a = true)
  have emptyTail : tail.filterMap (Option.guard (keep ·)) = Word.ofList [] :=
    Word.filterMap_eq_nil _ _ (fun _ => rfl)
  change (Word.ofStream labelAt).filterMap (Option.guard (keep ·)) = _
  rw [splitWord]
  simp only [Word.filterMap_cons, emptyTail, Word.ofList_cons]
  rfl

example : IsTrace counter (Word.ofStream labelAt) := ⟨run, run_execution, original_observable⟩
example : IsTrace hiddenCounter (Word.ofList [.ready, .read]) :=
  ⟨run, hidden_execution, hidden_observable⟩

theorem empty_selection_observable (r : Path S Act) (A : Automaton S Act) :
    r.observable (hideOutputs A (fun _ => False) (fun _ h => h.elim)) = r.observable A := by
  unfold Path.observable
  congr 1
  funext a
  simp [external, hideOutputs_role]

/-- The finite list contains an originally internal step and two selected outputs. -/
theorem finite_observable :
    (Path.ofList 0 [(.tick 5, 1), (.read, 2), (.work, 3), (.tick 6, 4), (.ready, 5)]).observable
      hiddenCounter = Word.ofList [.read, .ready] := by
  rw [hiddenCounter, hideOutputs, Path.observable_hide_of_finite _ _ _ rfl]
  rfl

#print axioms Path.isExecution_hide_iff
#print axioms Path.observable_hide
#print axioms Path.observable_hide_of_finite
#print axioms isTrace_hide_iff
#print axioms hideOutputs
#print axioms hideOutputs_role
#print axioms Path.isExecution_hideOutputs_iff
#print axioms Path.observable_hideOutputs
#print axioms isTrace_hideOutputs_iff
#print axioms hidden_roles
#print axioms run_execution
#print axioms hidden_execution
#print axioms original_observable
#print axioms hidden_observable
#print axioms hidden_tail
#print axioms empty_selection_observable
#print axioms finite_observable

end IOAExecutionHidingChecks
