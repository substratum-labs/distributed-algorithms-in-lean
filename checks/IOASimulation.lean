import DistributedAlgorithms.IOA.Simulation

open DistributedAlgorithms.IOA

namespace IOASimulationChecks

inductive Action where
  | spin | prepare | send | alarm
  deriving DecidableEq

inductive SourceStep : Bool → Action → Bool → Prop where
  | spin : SourceStep false .spin false
  | send : SourceStep false .send false
  | alarm : SourceStep true .alarm true

def source : Automaton Bool Action where
  role
    | .spin => .internal
    | .prepare => .absent
    | .send | .alarm => .output
  initial s := s = false
  step := SourceStep
  initialized := ⟨false, rfl⟩
  step_labeled := by intro s a t h; cases h <;> decide
  input_enabled := by intro s a h; cases a <;> contradiction

inductive Phase where
  | idle | ready | trap
  deriving DecidableEq

inductive TargetStep : Phase → Action → Phase → Prop where
  | prepare : TargetStep .idle .prepare .ready
  | send : TargetStep .ready .send .idle

def target : Automaton Phase Action where
  role
    | .spin => .absent
    | .prepare => .internal
    | .send | .alarm => .output
  initial u := u = .idle
  step := TargetStep
  initialized := ⟨.idle, rfl⟩
  step_labeled := by intro s a t h; cases h <;> decide
  input_enabled := by intro s a h; cases a <;> contradiction

/-- Both source states are related to the unreachable trap. The target's
intermediate preparation state is outside the relation. -/
def related (_ : Bool) (u : Phase) := u ≠ .ready

private theorem source_fixed {s as t} (p : Execution source s as t) : t = s := by
  induction p with
  | nil => rfl
  | cons st _ ih => cases st <;> exact ih

private theorem avoids_trap {u as v} (p : Execution target u as v) :
    u ≠ .trap → v ≠ .trap := by
  induction p with
  | nil => exact id
  | cons st _ ih => cases st <;> exact fun _ => ih (by decide)

private theorem source_reachable {s} (reach : source.Reachable s) : s = false := by
  obtain ⟨u, as, init, p⟩ := reach
  exact (source_fixed p).trans init

private theorem target_reachable {v} (reach : target.Reachable v) : v ≠ .trap := by
  obtain ⟨u, as, init, p⟩ := reach
  exact avoids_trap p (by change u = .idle at init; simp [init])

private theorem send_fragment : Execution target .idle [.prepare, .send] .idle :=
  .cons TargetStep.prepare (.cons TargetStep.send (.nil _))

theorem simulation : IsSimulation source target related where
  inputs := by intro a; cases a <;> decide
  outputs := by intro a; cases a <;> decide
  start := by intro s _; exact ⟨.idle, rfl, by simp [related]⟩
  step := by
    intro s a t u hs st hu rel
    have src := source_reachable hs
    have dst := target_reachable hu
    obtain rfl : u = .idle := by cases u <;> simp_all [related]
    cases st with
    | spin => exact ⟨[], .idle, .nil _, rel, rfl⟩
    | send => exact ⟨[.prepare,.send], .idle, send_fragment, rel, rfl⟩
    | alarm => contradiction

/-- No target fragment can emit an alarm, including from the reachable initial state. -/
private theorem no_alarm {u as v} (p : Execution target u as v) : Action.alarm ∉ as := by
  induction p with
  | nil => simp
  | cons st _ ih => cases st <;> simp_all

/-- Dropping source reachability would require matching the unreachable alarm.
Dropping target reachability would require sending from the related trap. -/
theorem reachability_guards :
    (¬ source.Reachable true ∧ target.Reachable .idle ∧ related true .idle ∧
      source.step true .alarm true ∧
      ¬ ∃ as v, Execution target .idle as v ∧ trace target as = trace source [.alarm]) ∧
    (source.Reachable false ∧ ¬ target.Reachable .trap ∧ related false .trap ∧
      source.step false .send false ∧
      ¬ ∃ as v, Execution target .trap as v ∧ trace target as = trace source [.send]) := by
  constructor
  · refine ⟨fun h => Bool.noConfusion (source_reachable h), ⟨.idle, [], rfl, .nil _⟩,
      by simp [related], .alarm, ?_⟩
    rintro ⟨as, v, p, eq⟩
    have mem : Action.alarm ∈ trace target as := eq ▸ (by decide)
    exact no_alarm p (List.mem_filter.mp mem).1
  · refine ⟨⟨false, [], rfl, .nil _⟩, fun h => target_reachable h rfl, by simp [related], .send, ?_⟩
    rintro ⟨as, v, p, eq⟩
    cases p with
    | nil => contradiction
    | cons st _ => cases st

/-- A hidden source spin must match the empty fragment. A single preparation
would end in an unrelated state. Following it by a send would be visible. -/
theorem hidden_match_forced_empty {as v} (p : Execution target .idle as v)
    (rel : related false v) (silent : trace target as = trace source [.spin]) : as = [] := by
  cases p with
  | nil => rfl
  | cons st tail =>
    cases st
    cases tail with
    | nil => exact (rel rfl).elim
    | cons st _ =>
      cases st
      simp [trace, external, target, source] at silent

/-- The concrete preparation/send pair matches. Every matching fragment has at
least two steps because its first step from idle can only be a preparation. -/
theorem visible_match_requires_two :
    (Execution target .idle [.prepare, .send] .idle ∧ related false .idle ∧
      trace target [.prepare, .send] = trace source [.send]) ∧
    ∀ as v, Execution target .idle as v → trace target as = trace source [.send] →
      2 ≤ as.length := by
  refine ⟨⟨send_fragment, by simp [related], rfl⟩, ?_⟩
  intro as v p h
  cases p with
  | nil => contradiction
  | cons st rest =>
    cases st
    cases rest with
    | nil => contradiction
    | cons _ _ => simp

/-- The single source send reaches a genuine terminal boundary. Its matching
target stops at the image of that boundary, after at least two steps. -/
theorem finite_send_endpoint :
    let r := Path.ofList false [(Action.send, false)]
    ∃ (q : Path Phase Action) (xs : List (Action × Phase))
      (c : ExecutionCorrespondence source target related r q) (last : r.Occurrence),
      q.IsExecution target ∧ q.events = Word.ofList xs ∧
      last.val = 1 ∧ (c.index last).val = xs.length ∧ 2 ≤ xs.length := by
  let r := Path.ofList false [(Action.send, false)]
  have run : r.IsExecution source := by
    refine ⟨rfl, ?_⟩
    intro n a t h
    cases n with
    | zero => cases Option.some.inj h; exact SourceStep.send
    | succ n => simp [r, Path.ofList, Word.ofList] at h
  obtain ⟨q, exec, ⟨c⟩⟩ := simulation.execution_correspondence run
  obtain ⟨xs, finite, last, one, endEq⟩ := c.finite_target_of_finite_source (xs := [(.send,false)]) rfl
  have p := Path.toExecution exec.2 finite
  rw [show q.start = .idle from exec.1] at p
  have traceEq := (q.observable_of_finite target finite).symm.trans
    (c.observable_eq_of_correspondence.symm.trans (r.observable_of_finite source rfl))
  have len := visible_match_requires_two.2 _ _ p (Word.ofList_injective traceEq)
  exact ⟨q, xs, c, last, exec, finite, one, endEq, by simpa using len⟩

/-- Repeat a source loop forever. -/
def loop (a : Action) : Path Bool Action := ⟨false, Word.ofStream fun _ => (a, false)⟩

private theorem loop_execution {a} (step : source.step false a false) :
    (loop a).IsExecution source := by
  refine ⟨rfl, ?_⟩
  intro n b t hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
  cases n <;> exact step

private theorem spin_observable : (loop .spin).observable source = Word.ofList [] := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  exact Word.filterMap_eq_nil _ _ (fun _ => rfl)

private theorem send_observable : (loop .send).observable source = Word.ofStream (fun _ => .send) := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  exact Word.filterMap_ofStream _ _ _ (fun _ => rfl)

/-- An empty observable word excludes every send, at any event position. -/
private theorem no_send {q : Path Phase Action} (empty : q.observable target = Word.ofList [])
    {n v} (hit : q.events.get? n = some (.send, v)) : False := by
  let f := fun e : Action × Phase => Option.guard (external target) e.1
  have seen := Word.filterMap_at_count q.events f (n := n) (b := .send) (by rw [hit]; rfl)
  have obs : q.observable target = q.events.filterMap f := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]; rfl
  rw [← obs, empty] at seen
  simp [Word.ofList] at seen

/-- These are all initialized target paths with empty trace. In particular,
there is no infinite target witness whose sends disappear under projection. -/
private theorem empty_paths {q : Path Phase Action} (run : q.IsExecution target)
    (empty : q.observable target = Word.ofList []) :
    q.events = Word.ofList [] ∨ q.events = Word.ofList [(.prepare, .ready)] := by
  have start : q.stateAt 0 = .idle := run.1
  cases h : q.events.get? 0 with
  | none =>
    left
    apply Word.ext
    funext n
    simpa [Word.ofList] using q.events.none_of_le h (Nat.zero_le n)
  | some e =>
    obtain ⟨a,v⟩ := e
    have first := run.2 0 a v h
    rw [start] at first
    cases first
    have stop : q.events.get? 1 = none := by
      cases he : q.events.get? 1 with
      | none => rfl
      | some e =>
        obtain ⟨b,w⟩ := e
        have st := run.2 1 b w he
        have ready : q.stateAt 1 = .ready := by simp [Path.stateAt, h]
        rw [ready] at st
        cases st
        exact (no_send empty he).elim
    right
    apply Word.ext
    funext n
    cases n with
    | zero => exact h
    | succ n => simpa [Word.ofList] using q.events.none_of_le stop (Nat.succ_le_succ (Nat.zero_le n))

/-- The assembly theorem on an infinite hidden execution. Cofinality and the
relation even exclude a final, unmatched preparation in the finite target. -/
theorem infinite_hidden_finite_target :
    ∃ q, q.IsExecution target ∧ Nonempty (ExecutionCorrespondence source target related (loop .spin) q) ∧
      q.events = Word.ofList [] := by
  obtain ⟨q, run, ⟨c⟩⟩ := simulation.execution_correspondence (loop_execution SourceStep.spin)
  refine ⟨q, run, ⟨c⟩, ?_⟩
  rcases empty_paths run (c.observable_eq_of_correspondence.symm.trans spin_observable) with h | one
  · exact h
  · have hit : q.events.get? 0 = some (.prepare, .ready) := by rw [one]; rfl
    obtain ⟨i, hi⟩ := c.cofinal (q.afterEvent hit)
    have pos : 1 ≤ (c.index i).val := hi
    have le : (c.index i).val ≤ 1 := by
      by_contra! h
      have present := (c.index i).property 1 h
      simp [one, Word.ofList] at present
    have rel := c.related i
    have atOne : (c.index i).val = 1 := Nat.le_antisymm le pos
    rw [atOne] at rel
    exact (rel (by simp [Path.stateAt, hit])).elim

/-- Infinite sending exercises unbounded target concatenation. -/
theorem infinite_visible_infinite_target :
    ∃ q, q.IsExecution target ∧ Nonempty (ExecutionCorrespondence source target related (loop .send) q) ∧
      (∃ f, q.events = Word.ofStream f) ∧ q.observable target = Word.ofStream (fun _ => .send) := by
  obtain ⟨q, run, ⟨c⟩⟩ := simulation.execution_correspondence (loop_execution SourceStep.send)
  have obs := c.observable_eq_of_correspondence.symm.trans send_observable
  refine ⟨q, run, ⟨c⟩, ?_, obs⟩
  rcases q.events.eq_ofList_or_ofStream with ⟨xs, finite⟩ | infinite
  · let visible := trace target (xs.map Prod.fst)
    have eq := (q.observable_of_finite target finite).symm.trans obs
    have last := congrArg (fun w : Word Action => w.get? visible.length) eq
    simp [Word.ofList, Word.ofStream, visible] at last
  · exact infinite

/-- Each automaton schedules all its locally controlled actions as one task. -/
def oneTask (A : Automaton S Action) (nonempty : ∃ a, LocallyControlled A a) : TaskPartition A where
  Task := Unit
  member _ := LocallyControlled A
  nonempty _ := nonempty
  covers _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint := by intros; rfl

def sourceTasks := oneTask source ⟨.spin, Or.inr rfl⟩
def targetTasks := oneTask target ⟨.prepare, Or.inr rfl⟩

/-- Spinning serves the source task forever. Every target path with that
trace ends either at idle with preparation enabled or at ready with send
enabled. Both endpoints rule out fairness. -/
theorem fair_trace_separation :
    IsFairTrace sourceTasks (Word.ofList []) ∧ IsTrace target (Word.ofList []) ∧
      ¬ IsFairTrace targetTasks (Word.ofList []) := by
  have fair : (loop .spin).Fair sourceTasks := by
    intro c
    left
    intro n
    exact ⟨n, Nat.le_refl _, .spin, false, rfl, Or.inr rfl⟩
  refine ⟨⟨loop .spin, ⟨loop_execution SourceStep.spin, fair⟩, spin_observable⟩,
    simulation.trace_inclusion ⟨loop .spin, loop_execution SourceStep.spin, spin_observable⟩, ?_⟩
  rintro ⟨q, ⟨run, fairTarget⟩, empty⟩
  rcases empty_paths run empty with zero | one
  · have disabled := (q.fair_iff_of_finite targetTasks zero).1 fairTarget ()
    have start : q.stateAt 0 = .idle := run.1
    exact disabled ⟨.prepare, .ready, Or.inr rfl, start ▸ TargetStep.prepare⟩
  · have disabled := (q.fair_iff_of_finite targetTasks one).1 fairTarget ()
    have ready : q.stateAt 1 = .ready := by simp [Path.stateAt, one, Word.ofList]
    exact disabled ⟨.send, .idle, Or.inl rfl, ready ▸ TargetStep.send⟩

#print axioms Automaton.Reachable
#print axioms IsSimulation
#print axioms IsSimulation.inputs
#print axioms IsSimulation.outputs
#print axioms IsSimulation.start
#print axioms IsSimulation.step
#print axioms Path.Occurrence
#print axioms Path.first
#print axioms Path.beforeEvent
#print axioms Path.afterEvent
#print axioms ExecutionCorrespondence
#print axioms ExecutionCorrespondence.index
#print axioms ExecutionCorrespondence.zero
#print axioms ExecutionCorrespondence.nondecreasing
#print axioms ExecutionCorrespondence.cofinal
#print axioms ExecutionCorrespondence.related
#print axioms ExecutionCorrespondence.segment
#print axioms ExecutionCorrespondence.finite_target_iff
#print axioms ExecutionCorrespondence.finite_target_of_finite_source
#print axioms ExecutionCorrespondence.infinite_target_iff
#print axioms ExecutionCorrespondence.trace_prefix
#print axioms ExecutionCorrespondence.observable_eq_of_correspondence
#print axioms IsSimulation.execution_correspondence
#print axioms IsSimulation.trace_inclusion
#print axioms simulation
#print axioms reachability_guards
#print axioms hidden_match_forced_empty
#print axioms visible_match_requires_two
#print axioms finite_send_endpoint
#print axioms infinite_hidden_finite_target
#print axioms infinite_visible_infinite_target
#print axioms fair_trace_separation

end IOASimulationChecks
