import DistributedAlgorithms.IOA.Indistinguishability

namespace IOAIndistinguishabilityChecks
open DistributedAlgorithms.IOA

inductive Action where
  | sample | inspect | tick
  deriving DecidableEq

/-- Sampling can record either bit. Inspection is a private self-loop. -/
def recorder : Automaton Bool Action where
  role
    | .sample => .output
    | .inspect => .internal
    | .tick => .absent
  initial s := s = false
  step s a t := match a with
    | .sample => True
    | .inspect => t = s
    | .tick => False
  initialized := ⟨false, rfl⟩
  step_labeled := by intro s a t h; cases a <;> trivial
  input_enabled := by intro s a h; cases a <;> contradiction

/-- The clock can take its own internal step while the recorder is idle. -/
def clock : Automaton Nat Action where
  role a := if a = .tick then .internal else .absent
  initial s := s = 0
  step s a t := a = .tick ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled := by rintro s a t ⟨rfl, _⟩; decide
  input_enabled := by intro s a h; cases a <;> contradiction

/-- The listener synchronizes on samples and has a single state. -/
def listener : Automaton Unit Action where
  role a := if a = .sample then .input else .absent
  initial _ := True
  step _ a _ := a = .sample
  initialized := ⟨(), trivial⟩
  step_labeled := by rintro s a t rfl; decide
  input_enabled := by intro s a h; cases a <;> first | exact ⟨(), rfl⟩ | contradiction

theorem recorder_clock_compatible : Compatible recorder clock := by
  intro a
  cases a <;> decide

theorem listener_recorder_compatible : Compatible listener recorder := by
  intro a
  cases a <;> decide

abbrev clockProduct := product recorder clock recorder_clock_compatible
abbrev listenerProduct := product listener recorder listener_recorder_compatible

def clockRun : Path (Bool × Nat) Action :=
  Path.ofList (false, 0) [(.tick, (false, 1)), (.sample, (true, 1)), (.inspect, (true, 1))]

def listenerRun (sampled inspect : Bool) : Path (Unit × Bool) Action :=
  Path.ofList ((), false) ((.sample, ((), sampled)) ::
    (if inspect then [(.inspect, ((), sampled))] else []))

theorem clockRun_execution : clockRun.IsExecution clockProduct := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro n a t he
  match n with
  | 0 | 1 | 2 =>
    cases Option.some.inj he
    simp [clockProduct, product, Participates, recorder, clock, combinedRole, clockRun,
      Path.ofList, Path.stateAt, Word.ofList]
  | n+3 => contradiction

theorem listenerRun_execution (sampled inspect : Bool) :
    (listenerRun sampled inspect).IsExecution listenerProduct := by
  refine ⟨⟨trivial, rfl⟩, ?_⟩
  intro n a t he
  cases inspect <;> cases n with
  | zero =>
    cases Option.some.inj he
    simp [listenerProduct, product, Participates, listener, recorder, combinedRole]
  | succ n =>
    cases n with
    | zero =>
      first | contradiction | (cases Option.some.inj he
                               exact ⟨by decide, rfl, rfl⟩)
    | succ n => contradiction

/-- Global schedules differ already at their first event. -/
theorem schedules_differ :
    clockRun.actions ≠ (listenerRun true true).actions := by
  rw [clockRun.actions_of_finite rfl, (listenerRun true true).actions_of_finite rfl]
  intro same
  have first := congrArg (fun w : Word Action => w.get? 0) same
  contradiction

/-- Both projections start at false, sample true, then inspect true. -/
theorem clock_and_listener_indistinguishable :
    Path.IndistinguishableTo recorder Prod.fst Prod.snd clockRun (listenerRun true true) := by
  simp only [Path.IndistinguishableTo, Path.project, clockRun, listenerRun, Path.ofList,
    Word.filterMap_ofList]
  rfl

/-- The first sample occurs at different global times in the two products. -/
theorem coordinates_at_aligned_boundaries :
    (clockRun.stateAt 2).1 = ((listenerRun true true).stateAt 1).2 :=
  clock_and_listener_indistinguishable.coordinate_eq_of_localCount_eq
    clockRun_execution.2 (listenerRun_execution true true).2
    (fun step => step.2.1) (fun step => step.2.2) 2 1 rfl

theorem coordinates_differ_at_first_global_boundary :
    (clockRun.stateAt 1).1 ≠ ((listenerRun true true).stateAt 1).2 := by decide

/-- The unique external action is the sample, regardless of the bit it records
or whether the recorder subsequently inspects it. -/
theorem equal_external_traces (sampled inspect : Bool) :
    clockRun.observable clockProduct = Word.ofList [.sample] ∧
    (listenerRun sampled inspect).observable listenerProduct = Word.ofList [.sample] := by
  constructor
  · exact clockRun.observable_of_finite clockProduct rfl
  · cases inspect <;> exact (listenerRun sampled _).observable_of_finite listenerProduct rfl

/-- The same local labels can record different successor states on the first event. -/
theorem different_sample_poststate_distinguishes :
    ¬ Path.IndistinguishableTo recorder Prod.fst Prod.snd clockRun (listenerRun false true) := by
  intro same
  have first := congrArg (fun r : Path Bool Action => r.events.get? 0) same
  simp only [Path.project, clockRun, listenerRun, Path.ofList, Word.filterMap_ofList] at first
  contradiction

/-- Omitting the inspection leaves every recorder coordinate unchanged across
the two listener runs, but removes a retained event at local position one. -/
theorem inspection_self_loop_distinguishes :
    (∀ n, ((listenerRun true true).stateAt n).2 = ((listenerRun true false).stateAt n).2) ∧
    ¬ Path.IndistinguishableTo recorder Prod.snd Prod.snd
      (listenerRun true true) (listenerRun true false) := by
  constructor
  · intro n
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      induction n with
      | zero => rfl
      | succ n ih => exact ih
  · intro same
    have second := congrArg (fun r : Path Bool Action => r.events.get? 1) same
    simp only [Path.project, listenerRun, Path.ofList, Word.filterMap_ofList] at second
    contradiction

#print axioms Path.IndistinguishableTo.observable_eq
#print axioms Path.IndistinguishableTo.filtered_observable_eq
#print axioms Path.IndistinguishableTo.coordinate_eq_of_localCount_eq
#print axioms recorder_clock_compatible
#print axioms listener_recorder_compatible
#print axioms clockRun_execution
#print axioms listenerRun_execution
#print axioms schedules_differ
#print axioms clock_and_listener_indistinguishable
#print axioms coordinates_at_aligned_boundaries
#print axioms coordinates_differ_at_first_global_boundary
#print axioms equal_external_traces
#print axioms different_sample_poststate_distinguishes
#print axioms inspection_self_loop_distinguishes

end IOAIndistinguishabilityChecks
