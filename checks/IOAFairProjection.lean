import DistributedAlgorithms.IOA.FairProjection

open DistributedAlgorithms.IOA

namespace IOAFairProjectionChecks

inductive Node where
  | sender | clock
  deriving DecidableEq

instance : Countable Node :=
  ⟨⟨fun | .sender => 0 | .clock => 1, by intro i j eq; cases i <;> cases j <;> simp_all⟩⟩

inductive Label where
  | send | tick
  deriving DecidableEq

/-- The one-shot output consumes the sender's ready bit. -/
def sender : Automaton Bool Label where
  role | .send => .output | .tick => .absent
  initial s := s = true
  step s a t := s = true ∧ a = .send ∧ t = false
  initialized := ⟨true, rfl⟩
  step_labeled := by rintro _ _ _ ⟨_, rfl, _⟩; decide
  input_enabled := by intro _ a h; cases a <;> contradiction

/-- The clock counts both its own ticks and the sender's shared output. -/
def clock : Automaton Nat Label where
  role | .send => .input | .tick => .output
  initial s := s = 0
  step s _ t := t = s+1
  initialized := ⟨0, rfl⟩
  step_labeled := by intro _ a _ _; cases a <;> decide
  input_enabled := fun s _ _ => ⟨s+1, rfl⟩

abbrev State : Node → Type | .sender => Bool | .clock => Nat
abbrev Global := (i : Node) → State i

def component : (i : Node) → Automaton (State i) Label
  | .sender => sender
  | .clock => clock

theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne a
    cases i <;> cases j <;> cases a <;> simp_all [component, sender, clock]
  finite_participation := by
    intro a
    cases a with
    | send => exact ⟨[.sender, .clock], fun i => by cases i <;> decide⟩
    | tick => exact ⟨[.clock], fun i => by cases i <;> decide⟩

def controlledAction : Node → Label | .sender => .send | .clock => .tick

def tasks (i : Node) : TaskPartition (component i) where
  Task := Unit
  member _ a := a = controlledAction i
  nonempty _ := ⟨_, rfl⟩
  covers a := by
    cases i <;> cases a <;> simp [LocallyControlled, component, sender, clock, controlledAction]
  disjoint := by intros; rfl

noncomputable abbrev network := familyProduct component compatible
abbrev networkTasks := familyTaskPartition compatible tasks

def config (ready : Bool) (time : Nat) : Global
  | .sender => ready
  | .clock => time

private theorem output (a : Label) : network.role a = .output := by
  cases a with
  | send => exact familyRole_of_participant component compatible .sender .send
  | tick => exact familyRole_of_participant component compatible .clock .tick

private theorem tick_step (ready time) :
    network.step (config ready time) .tick (config ready (time+1)) := by
  refine ⟨by change network.role .tick ≠ _; rw [output]; decide, ?_⟩
  intro i
  cases i <;> rfl

private theorem send_step (time) :
    network.step (config true time) .send (config false (time+1)) := by
  refine ⟨by change network.role .send ≠ _; rw [output]; decide, ?_⟩
  intro i
  cases i with
  | sender => exact ⟨rfl, rfl, rfl⟩
  | clock => rfl

theorem sender_enabled_iff (ready : Bool) : (tasks .sender).Enabled () ready ↔ ready = true := by
  constructor
  · rintro ⟨_, _, _, st⟩
    exact st.1
  · rintro rfl
    exact ⟨.send, false, rfl, rfl, rfl, rfl⟩

def schedule : Nat → Label | 0 => .tick | 1 => .send | _+2 => .tick
def readyAt : Nat → Bool | 0 | 1 => true | _+2 => false
def boundary (n : Nat) : Global := config (readyAt n) n

def run : Path Global Label :=
  ⟨boundary 0, Word.ofStream (fun n => (schedule n, boundary (n+1)))⟩

private theorem run_state (n) : run.stateAt n = boundary n := by cases n <;> rfl

theorem initialized : run.IsExecution network := by
  refine ⟨fun i => by cases i <;> rfl, ?_⟩
  intro n a t he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [run_state]
  match n with
  | 0 => exact tick_step true 0
  | 1 => exact send_step 1
  | n+2 => exact tick_step false (n+2)

/-- After the shared send, the clock acts forever and the sender stays disabled. -/
theorem fair_run : run.IsFairExecution networkTasks := by
  refine ⟨initialized, (run.fair_iff_of_infinite networkTasks (v := fun n =>
    (schedule n, boundary (n+1))) rfl).2 ?_⟩
  rintro ⟨i, c⟩
  cases i with
  | sender =>
    right
    intro n
    refine ⟨n+2, by omega, ?_⟩
    intro on
    have enabled := (family_task_enabled_iff compatible tasks (run.stateAt (n+2)) .sender c).1 on
    exact Bool.noConfusion (show false = true from (sender_enabled_iff _).1 enabled)
  | clock =>
    left
    intro n
    exact ⟨n+2, by omega, rfl⟩

noncomputable abbrev projected (i : Node) := run.project (component i) (fun s => s i)

theorem projected_fair (i : Node) : (projected i).IsFairExecution (tasks i) :=
  family_fair_execution_projection compatible tasks run fair_run i

private def tailTicks : Word (Label × Global) :=
  Word.ofStream (fun n => (.tick, boundary (n+3)))

/-- The sender's projection retains only the send, including its poststate. -/
theorem sender_events : (projected .sender).events = Word.ofList [(.send, false)] := by
  have events : run.events =
      Word.cons (.tick, boundary 1) (Word.cons (.send, boundary 2) tailTicks) := by
    apply Word.ext
    funext n
    match n with | 0 | 1 | _+2 => rfl
  let keep := Path.localEvent sender (fun s : Global => s .sender)
  have tail : tailTicks.filterMap keep = Word.ofList [] := Word.filterMap_eq_nil _ _ (fun _ => rfl)
  change run.events.filterMap keep = _
  rw [events]
  simp only [Word.filterMap_cons, tail, Word.ofList_cons]
  rfl

/-- The finite projection ends in false, where its only task has no transition. -/
theorem sender_terminal :
    (projected .sender).stateAt 1 = false ∧
    (∀ c, ¬ (tasks .sender).Enabled c ((projected .sender).stateAt 1)) := by
  have final : (projected .sender).stateAt 1 = false := by
    rw [show 1 = 0+1 from rfl, Path.stateAt, sender_events]
    rfl
  refine ⟨final, ?_⟩
  rintro ⟨⟩
  rw [final, sender_enabled_iff]
  decide

/-- The clock actually takes a step at every position of its infinite projection. -/
theorem clock_events : (projected .clock).events =
    Word.ofStream (fun n => (schedule n, n+1)) := by
  apply Word.filterMap_ofStream
  intro n
  cases schedule n <;> simp [Path.localEvent, signature, component, clock, boundary, config]

private theorem run_observable : run.observable network = Word.ofStream schedule := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  apply Word.filterMap_ofStream
  intro n
  simp [external, output, Option.guard]

theorem global_fair_trace : IsFairTrace networkTasks (Word.ofStream schedule) :=
  ⟨run, fair_run, run_observable⟩

/-- The infinite global trace restricts to the exact one-letter fair sender trace. -/
theorem sender_fair_trace : IsFairTrace (tasks .sender) (Word.ofList [.send]) := by
  have tr := family_fair_trace_projection compatible tasks global_fair_trace .sender
  rw [← run_observable, family_observable_projection] at tr
  have observed : (projected .sender).observable (component .sender) = Word.ofList [.send] :=
    Path.observable_of_finite _ _ sender_events
  exact observed ▸ tr

/-- This equally legal infinite schedule always ticks and never consumes the ready bit. -/
def tickOnly : Path Global Label :=
  ⟨config true 0, Word.ofStream (fun n => (.tick, config true (n+1)))⟩

private theorem tickOnly_state (n) : tickOnly.stateAt n = config true n := by cases n <;> rfl

theorem tickOnly_initialized : tickOnly.IsExecution network := by
  refine ⟨fun i => by cases i <;> rfl, ?_⟩
  intro n a t he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [tickOnly_state]
  exact tick_step true n

theorem tickOnly_starves (n : Nat) :
    networkTasks.Enabled ⟨.sender, ()⟩ (tickOnly.stateAt n) ∧
    ¬ tickOnly.TaskOccurs networkTasks ⟨.sender, ()⟩ n := by
  constructor
  · rw [tickOnly_state]
    exact ⟨.send, _, rfl, send_step n⟩
  · rintro ⟨a, t, he, member⟩
    cases Option.some.inj he
    contradiction

theorem tickOnly_unfair : ¬ tickOnly.IsFairExecution networkTasks := by
  intro fair
  rcases fair.2 ⟨.sender, ()⟩ with acts | disabled
  · obtain ⟨m, _, hm⟩ := acts 0
    exact (tickOnly_starves m).2 hm
  · obtain ⟨m, _, hm⟩ := disabled 0
    exact hm (tickOnly_starves m).1

#print axioms familyTaskPartition
#print axioms family_lift_controlled_step
#print axioms family_task_enabled_iff
#print axioms Path.fair_iff_of_finite
#print axioms Path.fair_iff_of_infinite
#print axioms family_fair_projection_of_bounded_count
#print axioms family_fair_execution_projection
#print axioms family_fair_trace_projection
#print axioms fair_run
#print axioms projected_fair
#print axioms sender_events
#print axioms sender_terminal
#print axioms clock_events
#print axioms global_fair_trace
#print axioms sender_fair_trace
#print axioms tickOnly_initialized
#print axioms tickOnly_starves
#print axioms tickOnly_unfair

end IOAFairProjectionChecks
