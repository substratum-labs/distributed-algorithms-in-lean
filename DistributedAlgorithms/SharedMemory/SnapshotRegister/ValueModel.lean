import DistributedAlgorithms.SharedMemory.SnapshotRegister.RationalRefinement
import DistributedAlgorithms.SharedMemory.RegisterPrecedence
import DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedInvariants

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

abbrev Port (writers readers : Nat) := Sum (Fin writers) (Fin readers)

inductive WritePhase (Val : Type)
  | idle
  | survey (value : Val)
  | buffered (value : Val)
  | ready

inductive ReadPhase (Val : Type)
  | idle
  | survey
  | ready (value : Val)

structure Rules (writers : Nat) (Meta : Type) where
  start : Meta
  survey : Fin writers → Meta → Meta → Prop
  publish : Fin writers → Meta → Meta → Prop
  winner : Meta → Fin writers → Prop

def boundedRules (writers : Nat) : Rules writers (Metadata writers) where
  start := Metadata.start writers
  survey p s t := ∃ winner, s.armed p = false ∧ IsWinner s.visible winner ∧ t = s.surveyAt p winner
  publish p s t := s.armed p = true ∧ t = s.publishAt p
  winner s p := IsWinner s.visible p

def rationalRules (writers : Nat) : Rules writers (RationalMetadata writers) where
  start := RationalMetadata.start writers
  survey p s t := ∃ winner stamp, s.armed p = false ∧ s.IsWinner winner ∧
    s.CanBuffer p winner stamp ∧ t = s.surveyAt p stamp
  publish p s t := s.armed p = true ∧ t = s.publishAt p
  winner s p := s.IsWinner p

/-- The serial number is used only to identify calls in the observed
history. Values and metadata evolve through separate primitive accesses. -/
structure State (Meta : Type) (writers readers : Nat) (Val : Type) where
  initial : Val
  tags : Meta
  value : Fin writers → Val
  writer : Fin writers → WritePhase Val
  reader : Fin readers → ReadPhase Val
  serial : Port writers readers → Nat

def State.start (rules : Rules writers Meta) (initial : Val) : State Meta writers readers Val :=
  ⟨initial, rules.start, fun _ => initial, fun _ => .idle, fun _ => .idle, fun _ => 0⟩

def State.key (s : State Meta writers readers Val) (port : Port writers readers) : Key :=
  ⟨(match port with | .inl p => p.val | .inr p => writers + p.val), s.serial port⟩

inductive Action (Val : Type) (writers : Nat) where
  | external (e : Event (Input Val) (Output Val))
  | snapshot
  | update (writer : Fin writers)

def Action.event : Action Val writers → Option (Event (Input Val) (Output Val))
  | .external e => some e
  | _ => none

def readValue (rules : Rules writers Meta) (s : State Meta writers readers Val) (v : Val) : Prop :=
  (writers = 0 ∧ v = s.initial) ∨ ∃ p, rules.winner s.tags p ∧ v = s.value p

inductive Step {writers readers : Nat} {Meta Val : Type} (rules : Rules writers Meta)
    (port : Port writers readers) :
    State Meta writers readers Val → Action Val writers → State Meta writers readers Val → Prop where
  | invokeWrite {s p value} (own : port = .inl p) (idle : s.writer p = .idle) :
    Step rules port s (.external (.invoke (s.key port) (.write value)))
      {s with writer := Function.update s.writer p (.survey value)}
  | surveyWrite {s p value tags} (own : port = .inl p) (phase : s.writer p = .survey value)
      (sample : rules.survey p s.tags tags) :
    Step rules port s .snapshot {s with tags, writer := Function.update s.writer p (.buffered value)}
  | publish {s p value tags} (own : port = .inl p) (phase : s.writer p = .buffered value)
      (update : rules.publish p s.tags tags) :
    Step rules port s (.update p)
      {s with tags, value := Function.update s.value p value,
              writer := Function.update s.writer p .ready}
  | replyWrite {s p} (own : port = .inl p) (phase : s.writer p = .ready) :
    Step rules port s (.external (.respond (s.key port) .ack))
      {s with writer := Function.update s.writer p .idle,
              serial := Function.update s.serial port (s.serial port + 1)}
  | invokeRead {s p} (own : port = .inr p) (idle : s.reader p = .idle) :
    Step rules port s (.external (.invoke (s.key port) .read))
      {s with reader := Function.update s.reader p .survey}
  | surveyRead {s p value} (own : port = .inr p) (phase : s.reader p = .survey)
      (sample : readValue rules s value) :
    Step rules port s .snapshot {s with reader := Function.update s.reader p (.ready value)}
  | replyRead {s p value} (own : port = .inr p) (phase : s.reader p = .ready value) :
    Step rules port s (.external (.respond (s.key port) (.value value)))
      {s with reader := Function.update s.reader p .idle,
              serial := Function.update s.serial port (s.serial port + 1)}

abbrev Label (writers readers : Nat) (Val : Type) := Port writers readers × Action Val writers

inductive Run {writers readers : Nat} {Meta Val : Type} (rules : Rules writers Meta) :
    State Meta writers readers Val → List (Label writers readers Val) → State Meta writers readers Val → Prop where
  | nil (s) : Run rules s [] s
  | cons (first : Step rules p s a mid) (rest : Run rules mid tail t) :
    Run rules s ((p,a) :: tail) t

def State.withMetadata (s : State M writers readers Val) (tags : N) : State N writers readers Val :=
  ⟨s.initial, tags, s.value, s.writer, s.reader, s.serial⟩

theorem State.withMetadata_key (s : State M writers readers Val) (u : N) (p : Port writers readers) :
    (s.withMetadata u).key p = s.key p := rfl

end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

theorem Step.lift {s t : State (Metadata writers) writers readers Val} {port a}
    (step : Step (boundedRules writers) port s a t)
    {u : RationalMetadata writers} (rel : LabelRefinement s.tags u)
    (valid : ReachableInv s.tags.timestamps) (monotone : u.current_le_buffer) :
    ∃ v : RationalMetadata writers,
      Step (rationalRules writers) port (s.withMetadata u) a (t.withMetadata v) ∧
      LabelRefinement t.tags v ∧ ReachableInv t.tags.timestamps ∧ v.current_le_buffer := by
  cases step with
  | invokeWrite own idle =>
    exact ⟨u, .invokeWrite own idle, rel, valid, monotone⟩
  | @surveyWrite p value tags own phase sample =>
    obtain ⟨winner, idle, best, rfl⟩ := sample
    have idleU : u.armed p = false := by rwa [← rel.phase]
    have winnerU := (rel.winner_iff winner).mp best
    obtain ⟨fresh, places⟩ : ∃ fresh, BufferPlacement s.tags u p winner fresh := by
      by_cases ownWinner : p = winner
      · subst winner
        exact ⟨u.visible p, rel.bufferAtWinner p⟩
      · obtain ⟨w, invariant⟩ := valid
        have same := IsRightmostMax.unique invariant.rightmostMax ((winner_iff_rightmost _ _).mp best)
        subst w
        exact rel.fresh_buffer monotone ownWinner best invariant
    have rationalStep : RationalMove p u (u.surveyAt p fresh) :=
      .survey idleU winner winnerU fresh places.allowed
    exact ⟨u.surveyAt p fresh, .surveyWrite own phase ⟨winner, fresh, idleU, winnerU, places.allowed, rfl⟩,
      rel.survey p winner fresh places, s.tags.survey_inv valid best, rationalStep.current_le_buffer monotone⟩
  | @publish p value tags own phase update =>
    obtain ⟨active, rfl⟩ := update
    have activeU : u.armed p = true := by rwa [← rel.phase]
    have rationalStep : RationalMove p u (u.publishAt p) := .publish activeU
    have invariant : ReachableInv (s.tags.publishAt p).timestamps := by
      rw [s.tags.publish_timestamps]
      exact publishStep_preserves_reachableInv valid
    exact ⟨u.publishAt p, .publish own phase ⟨activeU, rfl⟩, rel.publish p, invariant,
      rationalStep.current_le_buffer monotone⟩
  | replyWrite own phase => exact ⟨u, .replyWrite own phase, rel, valid, monotone⟩
  | invokeRead own idle => exact ⟨u, .invokeRead own idle, rel, valid, monotone⟩
  | @surveyRead p value own phase sample =>
    have reads : readValue (rationalRules writers) (s.withMetadata u) value := by
      rcases sample with ⟨zero, initial⟩ | ⟨p, best, data⟩
      · exact Or.inl ⟨zero, initial⟩
      · exact Or.inr ⟨p, (rel.winner_iff p).mp best, data⟩
    exact ⟨u, .surveyRead own phase reads, rel, valid, monotone⟩
  | replyRead own phase => exact ⟨u, .replyRead own phase, rel, valid, monotone⟩

theorem Run.lift {s t : State (Metadata writers) writers readers Val} {word}
    (run : Run (boundedRules writers) s word t)
    {u : RationalMetadata writers} (rel : LabelRefinement s.tags u)
    (valid : ReachableInv s.tags.timestamps) (monotone : u.current_le_buffer) :
    ∃ v : RationalMetadata writers, Run (rationalRules writers) (s.withMetadata u) word (t.withMetadata v) := by
  induction run generalizing u with
  | nil s => exact ⟨u, .nil _⟩
  | cons first _ ih =>
    obtain ⟨v, moves, nextRel, nextValid, nextMonotone⟩ := first.lift rel valid monotone
    obtain ⟨w, rest⟩ := ih nextRel nextValid nextMonotone
    exact ⟨w, .cons moves rest⟩

theorem Run.lift_initialized {initial : Val} {t : State (Metadata writers) writers readers Val} {word}
    (positive : 0 < writers) (run : Run (boundedRules writers) (State.start (boundedRules writers) initial) word t) :
    ∃ v : RationalMetadata writers,
      Run (rationalRules writers) (State.start (rationalRules writers) initial) word (t.withMetadata v) :=
  run.lift (LabelRefinement.start writers) (initState_reachableInv positive) (fun _ => le_rfl)


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue
