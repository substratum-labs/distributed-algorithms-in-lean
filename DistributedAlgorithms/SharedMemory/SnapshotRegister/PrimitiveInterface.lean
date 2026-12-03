import DistributedAlgorithms.SharedMemory.BoundedSnapshot
import DistributedAlgorithms.SharedMemory.SnapshotRegister.Correctness

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

/-- A lower snapshot slot carries the complete published record.
The writer's prepared label is local until the single-slot update. -/
abbrev Slot (writers : Nat) (Val : Type) := BoundedLabels.Label writers × Val

def State.snapshotMemory (s : State (Metadata writers) writers readers Val) : Fin writers → Slot writers Val :=
  fun i => (s.tags.visible i, s.value i)

theorem State.initial_snapshotMemory (v : Val) :
    (State.start (readers := readers) (boundedRules writers) v).snapshotMemory =
      fun _ => (zeroLabel, v) :=
  rfl

inductive Primitive (writers : Nat) (Val : Type) where
  | scan (value : Fin writers → Slot writers Val)
  | update (owner : Fin writers) (entry : Slot writers Val)

/-- Record the complete atomic request and result, or silence for an
outer register boundary event. -/
def primitiveAt
    (a : Action Val writers) (s t : State (Metadata writers) writers readers Val) :
    Option (Primitive writers Val) :=
  match a with
  | .external _ => none
  | .snapshot => some (.scan s.snapshotMemory)
  | .update owner => some (.update owner (t.snapshotMemory owner))

def Primitive.input : Primitive writers Val → FourTagSnapshot.OpInput (Slot writers Val) writers
  | .scan _ => .scan
  | .update p value => .update p value

def Primitive.output : Primitive writers Val → FourTagSnapshot.OpOutput (Slot writers Val) writers
  | .scan value => .view value
  | .update _ _ => .ack

/-- Removing the register call boundaries leaves an actual execution of
the sequential snapshot object used by the bounded snapshot implementation. -/
def BackendStep (before : Fin writers → Slot writers Val)
    (action : Option (Primitive writers Val)) (after : Fin writers → Slot writers Val) : Prop :=
  match action with
  | none => after = before
  | some op => FourTagSnapshot.seqStep before op.input op.output after

theorem Step.backend {s t : State (Metadata writers) writers readers Val} {p a}
    (step : Step (boundedRules writers) p s a t) :
    BackendStep s.snapshotMemory (primitiveAt a s t) t.snapshotMemory := by
  classical
  cases step with
  | invokeWrite | replyWrite | invokeRead | replyRead =>
    rfl
  | surveyRead =>
    exact ⟨rfl, rfl⟩
  | @surveyWrite w value tags own phase survey =>
    obtain ⟨winner, _, _, rfl⟩ := survey
    exact ⟨rfl, rfl⟩
  | @publish w value tags own phase publish =>
    obtain ⟨_, rfl⟩ := publish
    change (fun i => (Function.update s.tags.visible w (s.tags.buffered w) i,
      Function.update s.value w value i)) =
      fun i => if i = w then _ else s.snapshotMemory i
    funext i
    by_cases same : i = w <;> simp [same, State.snapshotMemory, Metadata.publishAt, Metadata.visible]

/-- Payload of a writer's lower update request. It is fixed by its
pre-existing local buffer and the input that started that write call. -/
theorem Step.backend_update {s t : State (Metadata writers) writers readers Val} {port writer}
    (step : Step (boundedRules writers) port s (.update writer) t) :
    port = .inl writer ∧ ∃ value, s.writer writer = .buffered value ∧
      t.snapshotMemory writer = (s.tags.buffered writer, value) := by
  cases step with
  | publish own phase publish =>
    obtain ⟨_, rfl⟩ := publish
    exact ⟨own, _, phase, by simp [State.snapshotMemory, Metadata.publishAt, Metadata.visible]⟩

inductive BackendRun {writers : Nat} {Val : Type} :
    (Fin writers → Slot writers Val) → List (Primitive writers Val) →
    (Fin writers → Slot writers Val) → Prop where
  | nil (s : Fin writers → Slot writers Val) : BackendRun s [] s
  | cons (step : BackendStep s (some op) mid) (rest : BackendRun mid word t) :
    BackendRun s (op :: word) t

/-- A run exposes exactly one primitive for every actual snapshot or
publication, in their actual order, and preserves the initial/final map. -/
theorem Run.backend_replay {s t : State (Metadata writers) writers readers Val} {word}
    (run : Run (boundedRules writers) s word t) :
    ∃ primitives, BackendRun s.snapshotMemory primitives t.snapshotMemory ∧
      primitives.length = (word.map fun label => label.2.primitiveCost).sum := by
  induction run with
  | nil s => exact ⟨[], .nil _, rfl⟩
  | @cons port s a mid rest t step tail ih =>
    obtain ⟨primitives, replay, counts⟩ := ih
    cases a with
    | external e =>
      have same : mid.snapshotMemory = s.snapshotMemory := step.backend
      exact ⟨primitives, same ▸ replay, by simpa [Action.primitiveCost] using counts⟩
    | snapshot =>
      exact ⟨.scan s.snapshotMemory :: primitives, .cons step.backend replay,
        by simp [Action.primitiveCost, counts, Nat.add_comm]⟩
    | update w =>
      exact ⟨.update w (mid.snapshotMemory w) :: primitives, .cons step.backend replay,
        by simp [Action.primitiveCost, counts, Nat.add_comm]⟩

theorem BackendRun.of_snapshot_replay {h : History (FourTagSnapshot.OpInput (Slot writers Val) writers)
    (FourTagSnapshot.OpOutput (Slot writers Val) writers)}
    {initial : Fin writers → Slot writers Val} {ops : List (Chosen h)}
    (replay : Replay FourTagSnapshot.seqStep initial ops) :
    ∃ primitives finish, BackendRun initial primitives finish ∧
      primitives.map (fun op => (op.input, op.output)) = ops.map (fun op => (op.input, op.output)) := by
  induction ops generalizing initial with
  | nil => exact ⟨[], initial, .nil _, rfl⟩
  | cons op rest ih =>
    obtain ⟨next, step, tail⟩ := replay
    obtain ⟨primitives, finish, follows, agreement⟩ := ih tail
    cases input : op.input <;> cases output : op.output
    · simp [input, output, FourTagSnapshot.seqStep] at step
      exact ⟨.update _ _ :: primitives, finish, .cons (by
        simpa [BackendStep, Primitive.input, Primitive.output, FourTagSnapshot.seqStep] using step) follows,
        by simp only [List.map_cons]; rw [agreement, input, output]; rfl⟩
    · simp [input, output, FourTagSnapshot.seqStep] at step
    · simp [input, output, FourTagSnapshot.seqStep] at step
    · simp only [input, output] at step
      exact ⟨.scan _ :: primitives, finish, .cons step follows,
        by simp only [List.map_cons]; rw [agreement, input, output]; rfl⟩

/-- The selected operations of the concrete bounded snapshot retain their
actual payloads when viewed as register primitives. The original placement
witness retains both call windows and order at tied cuts. -/
theorem bounded_snapshot_supplies_primitives
    (tr : BoundedSnapshot.Trace writers scanners (Slot writers Val)) (init : tr.Initialized) :
    ∃ points : List (Placed (tr.observedHistory init)),
      IntervalWitness FourTagSnapshot.seqStep (fun w => ((tr.state 0).pub w).value) (tr.observedHistory init) points ∧
        ∃ primitives finish, BackendRun (fun w => ((tr.state 0).pub w).value) primitives finish ∧
          primitives.map (fun op => (op.input, op.output)) =
            points.map (fun point => (point.1.input, point.1.output)) := by
  obtain ⟨points, witness⟩ := tr.finite_interval_witness init
  obtain ⟨primitives, finish, run, agrees⟩ := BackendRun.of_snapshot_replay witness.2.1
  exact ⟨points, witness, primitives, finish, run, by simpa [List.map_map, Function.comp_def] using agrees⟩

/-- The external scanner used by a register caller, with distinct
scanner ports for writers preparing a label and readers taking a value. -/
def scannerFor : Port writers readers → Fin (writers + readers)
  | .inl writer => writer.castAdd readers
  | .inr reader => reader.natAdd writers

theorem scannerFor_injective :
    Function.Injective (@scannerFor writers readers) := by
  intro p q same
  cases p <;> cases q <;>
    have values := congrArg Fin.val same <;>
    simp only [scannerFor, Fin.val_castAdd, Fin.val_natAdd] at values
  · exact congrArg Sum.inl (Fin.ext values)
  · rename_i w r
    have := w.isLt
    omega
  · rename_i r w
    have := w.isLt
    omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel values))


noncomputable def backendCharge (tr : BoundedSnapshot.Trace writers (writers + readers) (Slot writers Val))
    (init : tr.Initialized) (port : BoundedSnapshot.Port writers (writers + readers))
    (reply : Fin tr.length) (ends : (tr.action reply.val).EndsCall port) : Nat :=
  let call := tr.responseStart init reply ends
  tr.operationCharges 0 port (call + 1) (reply.val - call)

theorem backend_scan_cost (tr : BoundedSnapshot.Trace writers (writers + readers) (Slot writers Val))
    (init : tr.Initialized) (p : Port writers readers)
    (reply : Fin tr.length) (ends : (tr.action reply.val).EndsCall (.inr (scannerFor p))) :
    backendCharge tr init (.inr (scannerFor p)) reply ends ≤ (writers + 1) * (4 * writers) := by
  exact tr.completed_operation_budget init (.inr (scannerFor p)) 0 reply ends

/-- In a composed write the preparing scan and single-slot update are
separate completed lower operations. Each charge counts only executed
register accesses belonging to its own lower call. -/
theorem backend_write_cost (tr : BoundedSnapshot.Trace writers (writers + readers) (Slot writers Val))
    (init : tr.Initialized) (writer : Fin writers)
    (scan update : Fin tr.length)
    (scanEnds : (tr.action scan.val).EndsCall (.inr (scannerFor (.inl writer))))
    (updateEnds : (tr.action update.val).EndsCall (.inl writer)) :
    backendCharge tr init (.inr (scannerFor (.inl writer))) scan scanEnds +
      backendCharge tr init (.inl writer) update updateEnds ≤
      2 * ((writers + 1) * (4 * writers)) + (writers + (writers + readers)) + 1 := by
  have first := backend_scan_cost tr init (.inl writer) scan scanEnds
  have second : backendCharge tr init (.inl writer) update updateEnds ≤
      (writers + (writers + readers)) + (writers + 1) * (4 * writers) + 1 :=
    tr.completed_operation_budget init (.inl writer) 0 update updateEnds
  omega

end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue
