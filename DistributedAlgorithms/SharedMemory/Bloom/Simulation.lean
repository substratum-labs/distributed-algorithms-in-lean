import DistributedAlgorithms.SharedMemory.Bloom.Protocol

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence

section

def Register.toBool (r : Register Nat Val) : Register Bool Val :=
  ⟨secondBit r.tag, r.value⟩

def WriterPhase.toBool : WriterPhase Nat Val → WriterPhase Bool Val
  | .idle => .idle
  | .sample value => .sample value
  | .publish value peer => .publish value (secondBit peer)
  | .ready => .ready

def ReaderPhase.toBool : ReaderPhase Nat Val → ReaderPhase Bool Val
  | .idle => .idle
  | .first => .first
  | .second left => .second (secondBit left)
  | .reread left right => .reread (secondBit left) (secondBit right)
  | .ready value => .ready value

def Protocol.toBool (s : Protocol Nat Val readers) : Protocol Bool Val readers :=
  ⟨fun p => (s.cell p).toBool, fun p => (s.writer p).toBool, fun p => (s.reader p).toBool, s.serial⟩

theorem Protocol.toBool_initial (value : Val) :
    (Protocol.initial integer value : Protocol Nat Val readers).toBool = Protocol.initial boolean value := by
  unfold Protocol.toBool Protocol.initial
  congr 1
  funext p
  cases p <;> simp [Register.toBool, integer, boolean, Writer.parity, secondBit]

private theorem map_update {A B C : Type} [DecidableEq A]
    (f : B → C) (values : A → B) (index : A) (item : B) :
    (fun p => f (Function.update values index item p)) =
      Function.update (fun p => f (values p)) index (f item) := by
  funext p
  by_cases same : p = index
  · subst p
    simp
  · simp [same]

theorem Protocol.toBool_writer_update (s : Protocol Nat Val readers)
    (actor : Writer) (phase : WriterPhase Nat Val) :
    ({s with writer := Function.update s.writer actor phase} : Protocol Nat Val readers).toBool =
      {s.toBool with writer := Function.update s.toBool.writer actor phase.toBool} := by
  unfold Protocol.toBool
  congr 1
  exact map_update WriterPhase.toBool s.writer actor phase

theorem Protocol.toBool_reader_update (s : Protocol Nat Val readers)
    (actor : Fin readers) (phase : ReaderPhase Nat Val) :
    ({s with reader := Function.update s.reader actor phase} : Protocol Nat Val readers).toBool =
      {s.toBool with reader := Function.update s.toBool.reader actor phase.toBool} := by
  unfold Protocol.toBool
  congr 1
  exact map_update ReaderPhase.toBool s.reader actor phase

theorem Protocol.key_toBool (s : Protocol Nat Val readers) (p : Port readers) :
    key s.toBool p = key s p := rfl

theorem Protocol.reader_choice_lifts {s : Protocol Nat Val readers} {p left right source}
    (phase : s.reader p = .reread left right) (invariant : (s.reader p).parityOK)
    (selected : boolean.permits (secondBit left) (secondBit right) source) :
    integer.permits left right source := by
  rw [phase] at invariant
  change chooseBool (secondBit left) (secondBit right) = source at selected
  rw [← selected]
  exact choice_projects invariant.1 invariant.2

theorem Protocol.publication_projects {s : Protocol Nat Val readers} {p value peer}
    (phase : s.writer p = .publish value peer) (valid : s.integerTags.Invariant) :
    Register.toBool (⟨integer.next p peer, value⟩ : Register Nat Val) =
      ⟨boolean.next p (secondBit peer), value⟩ := by
  have observed : s.integerTags.saved p = some peer := by
    simp [Protocol.integerTags, phase]
  have parity := (valid.sampled p peer observed).1
  unfold Register.toBool integer boolean
  congr 1
  cases p with
  | first => exact secondBit_succ_odd parity
  | second => exact secondBit_succ_even parity

end

section

private theorem writer_idle {phase : WriterPhase Nat Val}
    (shape : phase.toBool = .idle) : phase = .idle := by
  cases phase <;> simp_all [WriterPhase.toBool]

private theorem writer_sample {phase : WriterPhase Nat Val} {value : Val}
    (shape : phase.toBool = .sample value) : phase = .sample value := by
  cases phase <;> simp_all [WriterPhase.toBool]

private theorem writer_publish {phase : WriterPhase Nat Val} {value : Val} {bit : Bool}
    (shape : phase.toBool = .publish value bit) :
    ∃ peer, phase = .publish value peer ∧ secondBit peer = bit := by
  cases phase <;> simp_all [WriterPhase.toBool]

private theorem writer_ready {phase : WriterPhase Nat Val}
    (shape : phase.toBool = .ready) : phase = .ready := by
  cases phase <;> simp_all [WriterPhase.toBool]

private theorem reader_idle {phase : ReaderPhase Nat Val}
    (shape : phase.toBool = .idle) : phase = .idle := by
  cases phase <;> simp_all [ReaderPhase.toBool]

private theorem reader_first {phase : ReaderPhase Nat Val}
    (shape : phase.toBool = .first) : phase = .first := by
  cases phase <;> simp_all [ReaderPhase.toBool]

private theorem reader_second {phase : ReaderPhase Nat Val} {bit : Bool}
    (shape : phase.toBool = .second bit) :
    ∃ left, phase = .second left ∧ secondBit left = bit := by
  cases phase <;> simp_all [ReaderPhase.toBool]

private theorem reader_reread {phase : ReaderPhase Nat Val} {l r : Bool}
    (shape : phase.toBool = .reread l r) :
    ∃ left right, phase = .reread left right ∧ secondBit left = l ∧ secondBit right = r := by
  cases phase <;> simp_all [ReaderPhase.toBool]

private theorem reader_ready {phase : ReaderPhase Nat Val} {value : Val}
    (shape : phase.toBool = .ready value) : phase = .ready value := by
  cases phase <;> simp_all [ReaderPhase.toBool]

private theorem register_update (s : Protocol Nat Val readers) (p : Writer)
    (item : Register Nat Val) (phase : WriterPhase Nat Val) :
    ({s with cell := Function.update s.cell p item, writer := Function.update s.writer p phase} :
      Protocol Nat Val readers).toBool =
      {s.toBool with cell := Function.update s.toBool.cell p item.toBool, writer := Function.update s.toBool.writer p phase.toBool} := by
  cases s
  unfold Protocol.toBool
  congr 1 <;> funext q <;> by_cases own : q = p <;> simp [own]

private theorem writer_serial_update (s : Protocol Nat Val readers) (p : Writer) :
    ({s with writer := Function.update s.writer p .idle
             serial := Function.update s.serial (.inl p) (s.serial (.inl p) + 1)} :
              Protocol Nat Val readers).toBool =
      {s.toBool with writer := Function.update s.toBool.writer p .idle
                     serial := Function.update s.toBool.serial (.inl p) (s.toBool.serial (.inl p) + 1)} := by
  unfold Protocol.toBool
  congr 1
  funext q
  by_cases own : q = p <;> simp [own, WriterPhase.toBool]

private theorem reader_serial_update (s : Protocol Nat Val readers) (p : Fin readers) :
    ({s with reader := Function.update s.reader p .idle
             serial := Function.update s.serial (.inr p) (s.serial (.inr p) + 1)} :
              Protocol Nat Val readers).toBool =
      {s.toBool with reader := Function.update s.toBool.reader p .idle
                     serial := Function.update s.toBool.serial (.inr p) (s.toBool.serial (.inr p) + 1)} := by
  unfold Protocol.toBool
  congr 1
  funext q
  by_cases own : q = p <;> simp [own, ReaderPhase.toBool]

/-- Each concrete Boolean step lifts with the same actor, register
access or external event from any related, reachable integer state. -/
theorem Step.lift {u : Protocol Nat Val readers} {b : Protocol Bool Val readers} {p a}
    (move : Step boolean Val readers p u.toBool a b) (valid : u.integerTags.Invariant)
    (samples : ∀ q, (u.reader q).parityOK) :
    ∃ v, Step integer Val readers p u a v ∧ v.toBool = b := by
  cases move with
  | invokeWrite idle =>
    refine ⟨_, Step.invokeWrite (writer_idle idle), ?_⟩
    exact u.toBool_writer_update _ _
  | sampleWrite phase =>
    refine ⟨_, Step.sampleWrite (writer_sample phase), ?_⟩
    exact u.toBool_writer_update _ _
  | publish phase =>
    obtain ⟨peer, realPhase, same⟩ := writer_publish phase
    refine ⟨_, Step.publish realPhase, ?_⟩
    rw [register_update, u.publication_projects realPhase valid, same]
    rfl
  | replyWrite phase =>
    refine ⟨_, Step.replyWrite (writer_ready phase), writer_serial_update _ _⟩
  | invokeRead idle =>
    refine ⟨_, Step.invokeRead (reader_idle idle), ?_⟩
    exact u.toBool_reader_update _ _
  | sampleFirst phase =>
    refine ⟨_, Step.sampleFirst (reader_first phase), ?_⟩
    exact u.toBool_reader_update _ _
  | sampleSecond phase =>
    obtain ⟨left, realPhase, same⟩ := reader_second phase
    refine ⟨_, Step.sampleSecond realPhase, ?_⟩
    rw [Protocol.toBool_reader_update]
    simp only [ReaderPhase.toBool, same]
    rfl
  | reread phase selected =>
    obtain ⟨left, right, realPhase, sameLeft, sameRight⟩ := reader_reread phase
    have choice := u.reader_choice_lifts realPhase (samples _) (by rw [sameLeft, sameRight]; exact selected)
    refine ⟨_, Step.reread realPhase choice, ?_⟩
    exact u.toBool_reader_update _ _
  | replyRead phase =>
    refine ⟨_, Step.replyRead (reader_ready phase), reader_serial_update _ _⟩

end

section

abbrev Label (readers : Nat) (Val : Type) := Port readers × Action Val

inductive Run (rules : Rules Tag) :
    Protocol Tag Val readers → List (Label readers Val) → Protocol Tag Val readers → Prop where
  | nil (s) : Run rules s [] s
  | cons (step : Step rules Val readers p s a mid) (tail : Run rules mid rest t) :
    Run rules s ((p, a) :: rest) t

/-- Lift the complete finite primitive trace, including invocation and
reply identities, into the nondeterministic integer model. -/
theorem Run.lift {s t : Protocol Bool Val readers} {word} (concrete : Run boolean s word t)
    (u : Protocol Nat Val readers) (related : u.toBool = s)
    (tags : u.integerTags.Invariant) (samples : ∀ q, (u.reader q).parityOK) :
    ∃ v, Run integer u word v ∧ v.toBool = t := by
  induction concrete generalizing u with
  | nil => exact ⟨u, .nil _, related⟩
  | cons step rest ih =>
    obtain ⟨mid, lifted, relatedMid⟩ := Step.lift (related.symm ▸ step) tags samples
    obtain ⟨v, tail, relatedEnd⟩ := ih mid relatedMid (lifted.integer_invariant tags)
      (lifted.reader_parity tags samples)
    exact ⟨v, .cons lifted tail, relatedEnd⟩

private theorem initial_tags (value : Val) :
    ((Protocol.initial integer value : Protocol Nat Val readers).integerTags).Invariant :=
  initial_invariant

private theorem initial_samples (value : Val) (p : Fin readers) :
    ((Protocol.initial integer value).reader p).parityOK :=
  True.intro

theorem Run.lift_initialized {initial : Val} {endState : Protocol Bool Val readers} {word}
    (run : Run boolean (Protocol.initial boolean initial) word endState) :
    ∃ v, Run integer (Protocol.initial integer initial) word v ∧ v.toBool = endState :=
  run.lift _ (Protocol.toBool_initial initial) (initial_tags initial) (initial_samples initial)

structure InfiniteRun (rules : Rules Tag) (Val : Type) (readers : Nat) where
  state : Nat → Protocol Tag Val readers
  label : Nat → Label readers Val
  step : ∀ i, Step rules Val readers (label i).1 (state i) (label i).2 (state (i + 1))

private def LiftedState (run : InfiniteRun boolean Val readers) (i : Nat) :=
  {u : Protocol Nat Val readers // u.toBool = run.state i ∧ u.integerTags.Invariant ∧
    ∀ p, (u.reader p).parityOK}

private theorem LiftedState.next_exists (run : InfiniteRun boolean Val readers) {i : Nat}
    (u : LiftedState run i) : ∃ v : LiftedState run (i + 1),
      Step integer Val readers (run.label i).1 u.val (run.label i).2 v.val := by
  obtain ⟨mid, lifted, related⟩ := Step.lift (u.property.1.symm ▸ run.step i) u.property.2.1 u.property.2.2
  exact ⟨⟨mid, related, lifted.integer_invariant u.property.2.1,
    lifted.reader_parity u.property.2.1 u.property.2.2⟩, lifted⟩

private noncomputable def liftedStates (run : InfiniteRun boolean Val readers) {initial : Val}
    (starts : run.state 0 = Protocol.initial boolean initial) : (i : Nat) → LiftedState run i
  | 0 => ⟨Protocol.initial integer initial, (Protocol.toBool_initial initial).trans starts.symm,
      initial_tags initial, initial_samples initial⟩
  | i + 1 => Classical.choose (LiftedState.next_exists run (liftedStates run starts i))

/-- A Boolean execution and its integer lift have literally the same
actor and primitive label at every index. -/
theorem InfiniteRun.lift_initialized (run : InfiniteRun boolean Val readers) {initial : Val}
    (starts : run.state 0 = Protocol.initial boolean initial) :
    ∃ lifted : InfiniteRun integer Val readers,
      lifted.state 0 = Protocol.initial integer initial ∧ lifted.label = run.label ∧
      ∀ i, (lifted.state i).toBool = run.state i := by
  let states := liftedStates run starts
  let lifted : InfiniteRun integer Val readers :=
    ⟨fun i => (states i).val, run.label, fun i => Classical.choose_spec (LiftedState.next_exists run (states i))⟩
  exact ⟨lifted, rfl, rfl, fun i => (states i).property.1⟩

end

end DistributedAlgorithms.SharedMemory.Bloom
