import DistributedAlgorithms.SharedMemory.SnapshotRegister.PrimitiveInterface
import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Finite

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels
open AtomicSubstitution (SpecEvent)

structure Client (writers : Nat) (Val : Type) where
  writing : WritePhase Val
  reading : ReadPhase Val
  buffer : BoundedLabels.Label writers
  serial : Nat

def Client.initial (writers : Nat) (Val : Type) : Client writers Val :=
  ⟨.idle, .idle, zeroLabel, 0⟩

def Client.key (c : Client writers Val) (p : Port writers readers) : Key :=
  ⟨(match p with | .inl w => w.val | .inr r => writers + r.val), c.serial⟩

abbrev ClientEvent (writers readers : Nat) (Val : Type) :=
  SpecEvent (Port writers readers) (Event (Input Val) (Output Val)) Empty (Primitive writers Val)

inductive Client.Move {writers readers : Nat} {Val : Type} (initial : Val) (p : Port writers readers) :
    Client writers Val → ClientEvent writers readers Val → Client writers Val → Prop where
  | invokeWrite {c w value} (owner : p = .inl w) (idle : c.writing = .idle) :
    Move initial p c (.user p (.invoke (c.key p) (.write value))) {c with writing := .survey value}
  | scanWrite {c w value view winner} (owner : p = .inl w) (pending : c.writing = .survey value)
      (best : IsWinner (fun i => (view i).1) winner) :
    Move initial p c (.access p (.scan view))
      {c with writing := .buffered value, buffer := chooseLabel (fun i => (view i).1) w winner}
  | store {c w value} (owner : p = .inl w) (pending : c.writing = .buffered value) :
    Move initial p c (.access p (.update w (c.buffer, value))) {c with writing := .ready}
  | replyWrite {c w} (owner : p = .inl w) (ready : c.writing = .ready) :
    Move initial p c (.user p (.respond (c.key p) .ack)) {c with writing := .idle, serial := c.serial + 1}
  | invokeRead {c r} (owner : p = .inr r) (idle : c.reading = .idle) :
    Move initial p c (.user p (.invoke (c.key p) .read)) {c with reading := .survey}
  | scanRead {c r view value} (owner : p = .inr r) (pending : c.reading = .survey)
      (result : (writers = 0 ∧ value = initial) ∨
        ∃ winner, IsWinner (fun i => (view i).1) winner ∧ value = (view winner).2) :
    Move initial p c (.access p (.scan view)) {c with reading := .ready value}
  | replyRead {c r value} (owner : p = .inr r) (ready : c.reading = .ready value) :
    Move initial p c (.user p (.respond (c.key p) (.value value)))
      {c with reading := .idle, serial := c.serial + 1}

def snapshotCellMove (s : Fin writers → Slot writers Val) (event : ClientEvent writers readers Val)
    (t : Fin writers → Slot writers Val) : Prop :=
  match event with
  | .access _ op => BackendStep s (some op) t
  | _ => False

def eventLabel : ClientEvent writers readers Val → Label writers readers Val
  | .user p e => (p, .external e)
  | .access p (.scan _) => (p, .snapshot)
  | .access p (.update w _) => (p, .update w)
  | .stop _ impossible => impossible.elim

def State.ofClients (initial : Val) (client : Port writers readers → Client writers Val)
    (memory : Fin writers → Slot writers Val) : State (Metadata writers) writers readers Val :=
  ⟨initial,
    ⟨fun w => (memory w).1, fun w => (client (.inl w)).buffer, fun w => (client (.inl w)).writing.armed⟩,
    fun w => (memory w).2, fun w => (client (.inl w)).writing,
    fun r => (client (.inr r)).reading, fun p => (client p).serial⟩

theorem State.ofClients_initial (v : Val) :
    State.ofClients (readers := readers) v (fun _ => Client.initial writers Val) (fun _ => (zeroLabel, v)) =
      State.start (boundedRules writers) v :=
  rfl


def memoryFollows (s : Fin writers → Slot writers Val) (event : ClientEvent writers readers Val)
    (t : Fin writers → Slot writers Val) : Prop :=
  match event with
  | .user .. => t = s
  | .access _ op => BackendStep s (some op) t
  | .stop _ impossible => impossible.elim

theorem Client.Move.reconstitute {initial : Val} {p : Port writers readers}
    {client : Port writers readers → Client writers Val}
    {localState next : Client writers Val} {event : ClientEvent writers readers Val}
    (move : Client.Move initial p localState event next) (starts : client p = localState)
    {before after : Fin writers → Slot writers Val} (memory : memoryFollows before event after) :
    Step (boundedRules writers) (eventLabel event).1 (State.ofClients initial client before)
      (eventLabel event).2 (State.ofClients initial (Function.update client p next) after) := by
  classical
  cases move with
  | @invokeWrite w value owner idle =>
    cases memory
    subst p
    have idle' : (State.ofClients initial client before).writer w = .idle := by
      simpa only [State.ofClients, starts] using idle
    have actual := Step.invokeWrite (rules := boundedRules writers) (value := value)
      (s := State.ofClients initial client before) rfl idle'
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, State.key, Client.key, eventLabel, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all [WritePhase.armed]
  | @scanWrite w value view winner owner pending best =>
    obtain ⟨viewEq, afterEq⟩ := memory
    subst view
    subst after
    subst p
    have pending' : (State.ofClients initial client before).writer w = .survey value := by
      simpa only [State.ofClients, starts] using pending
    have idle : (State.ofClients initial client before).tags.armed w = false := by
      simp [State.ofClients, Metadata.armed, starts, pending, WritePhase.armed]
    have actual := Step.surveyWrite (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl pending' ⟨winner, idle, best, rfl⟩
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, Metadata.surveyAt, ← starts]
      repeat' apply And.intro
      all_goals try rfl
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all [Metadata.armed, WritePhase.armed, Metadata.visible, Metadata.buffered]
  | @store w value owner pending =>
    subst p
    change after = (fun i => if i = w then (localState.buffer, value) else before i) at memory
    subst after
    have pending' : (State.ofClients initial client before).writer w = .buffered value := by
      simpa only [State.ofClients, starts] using pending
    have active : (State.ofClients initial client before).tags.armed w = true := by
      simp [State.ofClients, Metadata.armed, starts, pending, WritePhase.armed]
    have actual := Step.publish (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl pending' ⟨active, rfl⟩
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, Metadata.publishAt, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all [Metadata.armed, WritePhase.armed, Metadata.visible, Metadata.buffered]
  | @replyWrite w owner phase =>
    cases memory
    subst p
    have ready : (State.ofClients initial client before).writer w = .ready := by
      simpa only [State.ofClients, starts] using phase
    have actual := Step.replyWrite (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl ready
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, State.key, Client.key, eventLabel, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all [WritePhase.armed]
  | @invokeRead r owner idle =>
    cases memory
    subst p
    have idle' : (State.ofClients initial client before).reader r = .idle := by
      simpa only [State.ofClients, starts] using idle
    have actual := Step.invokeRead (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl idle'
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, State.key, Client.key, eventLabel, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all
  | @scanRead r view value owner pending result =>
    obtain ⟨viewEq, afterEq⟩ := memory
    subst view
    subst after
    subst p
    have pending' : (State.ofClients initial client before).reader r = .survey := by
      simpa only [State.ofClients, starts] using pending
    have actual := Step.surveyRead (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl pending' result
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all
  | @replyRead r value owner phase =>
    cases memory
    subst p
    have ready : (State.ofClients initial client before).reader r = .ready value := by
      simpa only [State.ofClients, starts] using phase
    have actual := Step.replyRead (rules := boundedRules writers)
      (s := State.ofClients initial client before) rfl ready
    convert actual using 1 <;> try rfl
    all_goals
      simp [State.ofClients, State.key, Client.key, eventLabel, ← starts]
      repeat' apply And.intro
      all_goals funext i
      all_goals simp only [Function.update]
      all_goals split <;> simp_all


abbrev Coordinates (writers readers : Nat) (Val : Type) :=
  (i : Port writers readers ⊕ Unit) →
    AtomicSubstitution.Coordinate (fun _ => Client writers Val) (fun _ => Fin writers → Slot writers Val) i

private def address (_ : Primitive writers Val) : Unit := ()

def componentStep (initial : Val) (s : Coordinates writers readers Val) (event : ClientEvent writers readers Val)
    (t : Coordinates writers readers Val) : Prop :=
  AtomicSubstitution.jointStep (AtomicSubstitution.participates address)
    (AtomicSubstitution.coordinateStep (Client.Move initial)
      (fun _ => snapshotCellMove)) s event t

def Coordinates.upper (initial : Val) (s : Coordinates writers readers Val) :
    State (Metadata writers) writers readers Val :=
  State.ofClients initial (fun p => s (.inl p)) (s (.inr ()))

def Coordinates.initial (initial : Val) : Coordinates writers readers Val
  | .inl _ => Client.initial writers Val
  | .inr () => fun _ => (zeroLabel, initial)

theorem eventLabel_owner (e : ClientEvent writers readers Val) : (eventLabel e).1 = e.port := by
  cases e with
  | user => rfl
  | access p op => cases op <;> rfl
  | stop _ impossible => exact impossible.elim

theorem componentStep.realize {initial : Val} {s t : Coordinates writers readers Val}
    {e : ClientEvent writers readers Val} (step : componentStep initial s e t) :
    Step (boundedRules writers) (eventLabel e).1 (s.upper initial) (eventLabel e).2 (t.upper initial) := by
  classical
  let p := e.port
  have take : Client.Move initial p (s (.inl p)) e (t (.inl p)) := by
    have own := step (.inl p)
    simpa [AtomicSubstitution.participates, AtomicSubstitution.coordinateStep, p] using own
  have memory : memoryFollows (s (.inr ())) e (t (.inr ())) := by
    have cell := step (.inr ())
    cases e with
    | user q act => exact cell
    | access q op => exact cell
    | stop q impossible => exact impossible.elim
  have clients : (fun q => t (.inl q)) =
      Function.update (fun q => s (.inl q)) p (t (.inl p)) := by
    funext q
    by_cases own : q = p
    · subst q
      simp
    · have unchanged := step (.inl q)
      have other : e.port ≠ q := Ne.symm own
      simpa [AtomicSubstitution.participates, other, own] using unchanged
  unfold Coordinates.upper
  rw [clients]
  exact take.reconstitute rfl memory

theorem components_replay_realizes {initial : Val} {start : Coordinates writers readers Val}
    {events : List (ClientEvent writers readers Val)}
    (replay : AtomicSubstitution.Replays (componentStep initial) start events) :
    ∃ finish, Run (boundedRules writers) (start.upper initial) (events.map eventLabel) finish := by
  induction events generalizing start with
  | nil => exact ⟨_, .nil _⟩
  | cons e tail ih =>
    obtain ⟨next, step, rest⟩ := replay
    obtain ⟨finish, execution⟩ := ih rest
    exact ⟨finish, .cons step.realize execution⟩


abbrev AmbientEvent (writers readers : Nat) (Val H : Type) :=
  AtomicSubstitution.ImplEvent (Port writers readers) (Event (Input Val) (Output Val)) Empty
    (FourTagSnapshot.OpInput (Slot writers Val) writers)
    (FourTagSnapshot.OpOutput (Slot writers Val) writers) H

def externalValue : AtomicSubstitution.ExternEvent (Port writers readers)
    (Event (Input Val) (Output Val)) Empty → Event (Input Val) (Output Val)
  | .user _ e => e
  | .stop _ impossible => impossible.elim

def ambientHistory (word : List (AmbientEvent writers readers Val H)) : History (Input Val) (Output Val) :=
  (AtomicSubstitution.implExternProj word).map externalValue

theorem observe_rebuilt (word : List (ClientEvent writers readers Val)) :
    observe (word.map eventLabel) = (AtomicSubstitution.specExternProj word).map externalValue := by
  induction word with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | user p e =>
      change e :: observe (rest.map eventLabel) = e :: (AtomicSubstitution.specExternProj rest).map externalValue
      rw [ih]
    | access p op =>
      cases op <;> exact ih
    | stop _ impossible => exact impossible.elim

/-- A contract for the integration with the lower snapshot object. Its
call windows and received values come from the concrete execution. The
object replay is used only after ordering the calls at their cuts. -/
theorem contracted_finite_linearizable {initial : Val} (positive : 0 < writers)
    (word : List (AmbientEvent writers readers Val H))
    (calls : List (AtomicSubstitution.Call (Port writers readers) (Primitive writers Val)))
    (cut : AtomicSubstitution.Call (Port writers readers) (Primitive writers Val) → Nat)
    (separate : calls.Pairwise AtomicSubstitution.Call.Separate)
    (boundary : ∀ a ∈ calls, AtomicSubstitution.CallBoundary word a.access.port a.invocation a.boundary)
    (blocked : ∀ a ∈ calls, ∀ k (within : k < word.length), a.invocation < k → k < a.boundary →
      ¬ (word[k]'within).isRelevantAt a.access.port)
    (placed : ∀ a ∈ calls, a.invocation < cut a ∧ cut a ≤ a.boundary)
    (clients : ∀ p, AtomicSubstitution.Replays (Client.Move initial p) (Client.initial writers Val)
      (AtomicSubstitution.portProj p (AtomicSubstitution.contract
        (AtomicSubstitution.schedule (fun a => a.invocation + 1) calls) word)))
    (cell : AtomicSubstitution.Replays (snapshotCellMove (readers := readers))
      (fun (_ : Fin writers) => (zeroLabel, initial))
      (AtomicSubstitution.cellProj address () (AtomicSubstitution.contract
        (AtomicSubstitution.schedule cut calls) word))) :
    ∃ points : List (Placed (ambientHistory word)),
      IntervalWitness (DeterministicStep transition) initial (ambientHistory word) points := by
  have replay := AtomicSubstitution.finite_substitution word calls address cut (Client.Move initial)
    (fun _ => snapshotCellMove) (Coordinates.initial initial)
    separate boundary blocked placed clients (fun x => by cases x; exact cell)
  obtain ⟨finish, run⟩ := components_replay_realizes (initial := initial) replay.1
  have starts : (Coordinates.initial (readers := readers) initial).upper initial =
      State.start (boundedRules writers) initial := rfl
  rw [starts] at run
  have projected := observe_rebuilt (AtomicSubstitution.contract (AtomicSubstitution.schedule cut calls) word)
  rw [replay.2] at projected
  change observe _ = ambientHistory word at projected
  rw [← projected]
  exact run.bounded_finite_linearizable positive


def chosenPrimitive : ClientEvent writers readers Val → Option (Primitive writers Val)
  | .access _ op => some op
  | _ => none

theorem Primitive.request_result_injective :
    Function.Injective (fun op : Primitive writers Val => (op.input, op.output)) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [Primitive.input, Primitive.output]

theorem BackendRun.cellReplay {start finish : Fin writers → Slot writers Val} {primitives}
    (replay : BackendRun start primitives finish) {events : List (ClientEvent writers readers Val)}
    (allAccess : ∀ e ∈ events, (chosenPrimitive e).isSome = true)
    (equal : events.filterMap chosenPrimitive = primitives) :
    AtomicSubstitution.Replays (snapshotCellMove (readers := readers)) start events := by
  induction events generalizing start primitives with
  | nil => trivial
  | cons e tail ih =>
    have chosen := allAccess e List.mem_cons_self
    cases e with
    | user => cases chosen
    | stop => cases chosen
    | access p op =>
      change op :: tail.filterMap chosenPrimitive = primitives at equal
      subst primitives
      cases replay with
      | cons step remaining =>
        exact ⟨_, step, ih remaining (fun ev mem => allAccess ev (List.mem_cons_of_mem _ mem)) rfl⟩

/-- Compose the register with the individual-register implementation of its
snapshot object. The integration contract matches the contracted primitive
requests and replies to the chosen placement of the actual lower trace.
Clients still replay their own immediate invocation/response interpretation. -/
theorem bounded_backend_finite_linearizable {initial : Val} (positive : 0 < writers)
    (lower : BoundedSnapshot.Trace writers (writers + readers) (Slot writers Val))
    (initialized : lower.Initialized)
    (initialSlots : (fun w => ((lower.state 0).pub w).value) = fun _ => (zeroLabel, initial))
    (word : List (AmbientEvent writers readers Val H))
    (calls : List (AtomicSubstitution.Call (Port writers readers) (Primitive writers Val)))
    (cut : AtomicSubstitution.Call (Port writers readers) (Primitive writers Val) → Nat)
    (separate : calls.Pairwise AtomicSubstitution.Call.Separate)
    (boundary : ∀ a ∈ calls, AtomicSubstitution.CallBoundary word a.access.port a.invocation a.boundary)
    (blocked : ∀ a ∈ calls, ∀ k (within : k < word.length), a.invocation < k → k < a.boundary →
      ¬ (word[k]'within).isRelevantAt a.access.port)
    (placed : ∀ a ∈ calls, a.invocation < cut a ∧ cut a ≤ a.boundary)
    (clients : ∀ p, AtomicSubstitution.Replays (Client.Move initial p) (Client.initial writers Val)
      (AtomicSubstitution.portProj p (AtomicSubstitution.contract
        (AtomicSubstitution.schedule (fun a => a.invocation + 1) calls) word)))
    (placement : ∃ points : List (Placed (lower.observedHistory initialized)),
      IntervalWitness FourTagSnapshot.seqStep (fun w => ((lower.state 0).pub w).value)
        (lower.observedHistory initialized) points ∧
      ((AtomicSubstitution.cellProj address () (AtomicSubstitution.contract
        (AtomicSubstitution.schedule cut calls) word)).filterMap chosenPrimitive).map
        (fun op => (op.input, op.output)) = points.map (fun point => (point.1.input, point.1.output))) :
    ∃ points : List (Placed (ambientHistory word)),
      IntervalWitness (DeterministicStep transition) initial (ambientHistory word) points := by
  obtain ⟨points, witness, agrees⟩ := placement
  obtain ⟨primitives, finish, run, same⟩ := BackendRun.of_snapshot_replay witness.2.1
  rw [initialSlots] at run
  let events := AtomicSubstitution.cellProj address () (AtomicSubstitution.contract
    (AtomicSubstitution.schedule cut calls) word)
  have equal : events.filterMap chosenPrimitive = primitives := by
    apply List.map_injective_iff.mpr Primitive.request_result_injective
    exact agrees.trans (by simpa [List.map_map, Function.comp_def] using same.symm)
  have onlyAccess : ∀ e ∈ events, (chosenPrimitive e).isSome = true := by
    intro e mem
    have part := (List.mem_filter.mp mem).2
    cases e with
    | user => cases part
    | stop => cases part
    | access => rfl
  exact contracted_finite_linearizable positive word calls cut separate boundary blocked placed clients
    (run.cellReplay onlyAccess equal)

end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue
