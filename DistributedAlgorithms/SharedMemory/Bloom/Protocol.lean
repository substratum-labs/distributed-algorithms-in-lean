import DistributedAlgorithms.SharedMemory.RegisterPrecedence

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence

section

/-- The low bit identifies the writer, and the next bit is the Boolean
tag visible to a Bloom reader. -/
def secondBit (tag : Nat) : Bool := decide (tag / 2 % 2 = 1)

theorem secondBit_succ_even {tag : Nat} (even : tag % 2 = 0) :
    secondBit (tag + 1) = secondBit tag := by
  have equal : (tag + 1) / 2 = tag / 2 := by omega
  simp [secondBit, equal]

theorem secondBit_succ_odd {tag : Nat} (odd : tag % 2 = 1) :
    secondBit (tag + 1) = !(secondBit tag) := by
  have increment : (tag + 1) / 2 = tag / 2 + 1 := by omega
  by_cases one : tag / 2 % 2 = 1
  · have zero : (tag / 2 + 1) % 2 = 0 := by omega
    simp [secondBit, increment, one, zero]
  · have next : (tag / 2 + 1) % 2 = 1 := by omega
    simp [secondBit, increment, one, next]

inductive Writer where
  | first
  | second
  deriving DecidableEq

def chooseBool (first second : Bool) : Writer :=
  if first = second then .second else .first

/-- The integer proof requires the higher sampled tag when the samples
are adjacent. With a wider gap, either source is permitted. -/
def permits (a b : Nat) (chosen : Writer) : Prop :=
  (a = b + 1 → chosen = .first) ∧ (b = a + 1 → chosen = .second)

/-- A Boolean reader's third access can occur at the same register in
the integer model for every pair of samples. -/
theorem choice_projects {a b : Nat} (leftEven : a % 2 = 0) (rightOdd : b % 2 = 1) :
    permits a b (chooseBool (secondBit a) (secondBit b)) := by
  constructor
  · intro adjacent
    rw [adjacent, secondBit_succ_odd rightOdd]
    cases secondBit b <;> rfl
  · intro adjacent
    rw [adjacent, secondBit_succ_even leftEven]
    simp [chooseBool]


/-- Writer 1 changes the sampled bit. Writer 2 copies it. -/
def publishedBit : Writer → Bool → Bool
  | .first, bit => !bit
  | .second, bit => bit

end

section

def Writer.other : Writer → Writer
  | .first => .second
  | .second => .first

def Writer.parity : Writer → Nat
  | .first => 0
  | .second => 1

@[simp] theorem Writer.other_other (p : Writer) : p.other.other = p := by cases p <;> rfl
@[simp] theorem Writer.other_ne (p : Writer) : p.other ≠ p := by cases p <;> decide

structure Tags where
  current : Writer → Nat
  saved : Writer → Option Nat

def Tags.first : Tags := ⟨Writer.parity, fun _ => none⟩

def Tags.sample (s : Tags) (actor : Writer) : Tags :=
  {s with saved := Function.update s.saved actor (some (s.current actor.other))}

def Tags.publish (s : Tags) (actor : Writer) (sample : Nat) : Tags :=
  ⟨Function.update s.current actor (sample + 1), Function.update s.saved actor none⟩

/-- This is the tag component of the integer protocol: a writer samples
the peer's tag and later publishes one more than its saved sample. -/
inductive TagMove : Tags → Tags → Prop where
  | sample {s} (actor : Writer) (free : s.saved actor = none) :
      TagMove s (s.sample actor)
  | publish {s sample} (actor : Writer) (sampled : s.saved actor = some sample) :
      TagMove s (s.publish actor sample)

structure Tags.Invariant (s : Tags) : Prop where
  parity : ∀ actor, s.current actor % 2 = actor.parity
  neighboring : ∀ actor, s.current actor ≤ s.current actor.other + 1
  sampled : ∀ actor sample, s.saved actor = some sample →
    sample % 2 = actor.other.parity ∧ sample ≤ s.current actor.other ∧
      s.current actor ≤ sample + 1

theorem initial_invariant : Tags.first.Invariant := by
  constructor
  · intro actor
    cases actor <;> rfl
  · intro actor
    cases actor <;> decide
  · intro actor sample pending
    cases pending

theorem TagMove.non_decreasing {s t : Tags} (before : s.Invariant) (move : TagMove s t) :
    ∀ p, s.current p ≤ t.current p := by
  intro p
  cases move with
  | sample => exact Nat.le_refl _
  | publish actor sampled =>
    by_cases own : p = actor
    · subst p
      simpa [Tags.publish] using (before.sampled actor _ sampled).2.2
    · simp [Tags.publish, Function.update_of_ne own]

theorem TagMove.invariant {s t : Tags} (before : s.Invariant) (move : TagMove s t) :
    t.Invariant := by
  have mono := move.non_decreasing before
  cases move with
  | sample actor free =>
    refine ⟨before.parity, before.neighboring, ?_⟩
    intro p sample pending
    by_cases own : p = actor
    · subst p
      simp [Tags.sample] at pending
      subst sample
      exact ⟨before.parity _, Nat.le_refl _, before.neighboring _⟩
    · exact before.sampled p sample (by simpa [Tags.sample, Function.update_of_ne own] using pending)
  | @publish sample actor sampled =>
    have tags := before.sampled actor sample sampled
    constructor
    · intro p
      by_cases own : p = actor
      · subst p
        simp only [Tags.publish, Function.update_self]
        cases actor <;> simp only [Writer.parity, Writer.other] at tags ⊢ <;> omega
      · simpa [Tags.publish, Function.update_of_ne own] using before.parity p
    · intro p
      by_cases own : p = actor
      · subst p
        have other := Writer.other_ne actor
        simp only [Tags.publish, Function.update_self, Function.update_of_ne other]
        omega
      · have peer : p.other = actor := by cases p <;> cases actor <;> simp_all [Writer.other]
        simp only [Tags.publish, Function.update_of_ne own, peer, Function.update_self]
        have bound := before.neighboring p
        rw [peer] at bound
        omega
    · intro p saved pending
      by_cases own : p = actor
      · subst p
        simp [Tags.publish] at pending
      · have past : s.saved p = some saved := by
          simpa [Tags.publish, Function.update_of_ne own] using pending
        obtain ⟨parity, beforePeer, beforeOwn⟩ := before.sampled p saved past
        exact ⟨parity, beforePeer.trans (mono p.other),
          by simpa [Tags.publish, Function.update_of_ne own] using beforeOwn⟩

/-- The two registers always differ by exactly one, even when a writer
publishes a saved sample after intervening actions by the other writer. -/
theorem Tags.adjacent_of_invariant {s : Tags} (valid : s.Invariant) :
    s.current .first + 1 = s.current .second ∨
      s.current .second + 1 = s.current .first := by
  have firstBound := valid.neighboring .first
  have secondBound := valid.neighboring .second
  have firstP := valid.parity .first
  have secondP := valid.parity .second
  simp only [Writer.other, Writer.parity] at *
  omega

/-- Even if the two samples come from different states and the integer
reader can choose either register for a wide gap, its actual reread is
at least as recent as the larger tag at invocation. -/
theorem reread_not_before_invocation {start sampleFirst sampleSecond reread : Tags}
    (startValid : start.Invariant) (firstValid : sampleFirst.Invariant)
    (secondValid : sampleSecond.Invariant)
    (toFirst : ∀ p, start.current p ≤ sampleFirst.current p)
    (toSecond : ∀ p, sampleFirst.current p ≤ sampleSecond.current p)
    (toReread : ∀ p, sampleSecond.current p ≤ reread.current p)
    (chosen : Writer)
    (choice : permits (sampleFirst.current .first) (sampleSecond.current .second) chosen) :
    max (start.current .first) (start.current .second) ≤ reread.current chosen := by
  have a := toFirst .first
  have b := toFirst .second
  have c := toSecond .first
  have d := toSecond .second
  have e := toReread .first
  have f := toReread .second
  have lowLeft := startValid.neighboring .second
  have lowRight := startValid.neighboring .first
  have firstGap := firstValid.neighboring .first
  have secondGap := secondValid.neighboring .second
  simp only [Writer.other] at lowLeft lowRight firstGap secondGap
  cases chosen with
  | first =>
    apply Nat.max_le.mpr
    refine ⟨by omega, ?_⟩
    by_contra! falls
    have adjacent : sampleSecond.current .second = sampleFirst.current .first + 1 := by omega
    exact Writer.noConfusion (choice.2 adjacent)
  | second =>
    apply Nat.max_le.mpr
    refine ⟨?_, by omega⟩
    by_contra! falls
    have adjacent : sampleFirst.current .first = sampleSecond.current .second + 1 := by omega
    exact Writer.noConfusion (choice.1 adjacent)

end

section

structure Rules (Tag : Type) where
  initial : Writer → Tag
  next : Writer → Tag → Tag
  permits : Tag → Tag → Writer → Prop

def integer : Rules Nat := ⟨Writer.parity, fun _ tag => tag + 1, permits⟩

def boolean : Rules Bool := ⟨fun _ => false, publishedBit, fun a b actor => chooseBool a b = actor⟩

structure Register (Tag Val : Type) where
  tag : Tag
  value : Val

inductive WriterPhase (Tag Val : Type) where
  | idle
  | sample (value : Val)
  | publish (value : Val) (peer : Tag)
  | ready

inductive ReaderPhase (Tag Val : Type) where
  | idle
  | first
  | second (left : Tag)
  | reread (left right : Tag)
  | ready (value : Val)

abbrev Port (readers : Nat) := Sum Writer (Fin readers)

structure Protocol (Tag Val : Type) (readers : Nat) where
  cell : Writer → Register Tag Val
  writer : Writer → WriterPhase Tag Val
  reader : Fin readers → ReaderPhase Tag Val
  serial : Port readers → Nat

def key (s : Protocol Tag Val readers) (port : Port readers) : Key :=
  let index := match port with
    | .inl .first => 0
    | .inl .second => 1
    | .inr p => p.val + 2
  ⟨index, s.serial port⟩

def Protocol.initial (rules : Rules Tag) (value : Val) : Protocol Tag Val readers :=
  ⟨fun p => ⟨rules.initial p, value⟩, fun _ => .idle, fun _ => .idle, fun _ => 0⟩

inductive Action (Val : Type) where
  | external (event : Event (Input Val) (Output Val))
  | readTag (source : Writer)
  | writeCell (target : Writer)
  | readValue (source : Writer)

/-- Writer and reader ports are disjoint. Every internal transition is
a single read or write on one of the two shared cells. -/
inductive Step (rules : Rules Tag) (Val : Type) (readers : Nat) :
    Port readers → Protocol Tag Val readers → Action Val → Protocol Tag Val readers → Prop where
  | invokeWrite {s value p} (idle : s.writer p = .idle) :
    Step rules Val readers (.inl p) s (.external (.invoke (key s (.inl p)) (.write value)))
      {s with writer := Function.update s.writer p (.sample value)}
  | sampleWrite {s value p} (phase : s.writer p = .sample value) :
    Step rules Val readers (.inl p) s (.readTag p.other)
      {s with writer := Function.update s.writer p (.publish value (s.cell p.other).tag)}
  | publish {s p value peer} (phase : s.writer p = .publish value peer) :
    Step rules Val readers (.inl p) s (.writeCell p)
      {s with cell := Function.update s.cell p ⟨rules.next p peer, value⟩
              writer := Function.update s.writer p .ready}
  | replyWrite {s p} (phase : s.writer p = .ready) :
    Step rules Val readers (.inl p) s (.external (.respond (key s (.inl p)) .ack))
      {s with writer := Function.update s.writer p .idle
              serial := Function.update s.serial (.inl p) (s.serial (.inl p) + 1)}
  | invokeRead {s p} (idle : s.reader p = .idle) :
    Step rules Val readers (.inr p) s (.external (.invoke (key s (.inr p)) .read))
      {s with reader := Function.update s.reader p .first}
  | sampleFirst {s p} (phase : s.reader p = .first) :
    Step rules Val readers (.inr p) s (.readTag .first)
      {s with reader := Function.update s.reader p (.second (s.cell .first).tag)}
  | sampleSecond {s p left} (phase : s.reader p = .second left) :
    Step rules Val readers (.inr p) s (.readTag .second)
      {s with reader := Function.update s.reader p (.reread left (s.cell .second).tag)}
  | reread {s p left right source} (phase : s.reader p = .reread left right)
      (select : rules.permits left right source) :
    Step rules Val readers (.inr p) s (.readValue source)
      {s with reader := Function.update s.reader p (.ready (s.cell source).value)}
  | replyRead {s p value} (phase : s.reader p = .ready value) :
    Step rules Val readers (.inr p) s (.external (.respond (key s (.inr p)) (.value value)))
      {s with reader := Function.update s.reader p .idle
              serial := Function.update s.serial (.inr p) (s.serial (.inr p) + 1)}

def Protocol.integerTags (s : Protocol Nat Val readers) : Tags where
  current p := (s.cell p).tag
  saved p :=
    match s.writer p with
    | .publish _ tag => some tag
    | _ => none

theorem Step.integer_tag_effect {s t : Protocol Nat Val readers} {p a}
    (move : Step integer Val readers p s a t) :
    s.integerTags = t.integerTags ∨ TagMove s.integerTags t.integerTags := by
  cases move with
  | invokeWrite idle =>
    rename_i p
    left
    unfold Protocol.integerTags
    congr 1
    funext q
    by_cases own : q = p
    · subst q
      simp [idle]
    · simp [own]
  | sampleWrite phase =>
    rename_i value p
    right
    have free : s.integerTags.saved p = none := by simp [Protocol.integerTags, phase]
    have same : (s.integerTags.sample p) =
        ({s with writer := Function.update s.writer p (.publish value (s.cell p.other).tag)} :
          Protocol Nat Val readers).integerTags := by
      unfold Protocol.integerTags Tags.sample
      congr 1
      funext q
      by_cases own : q = p
      · subst q
        simp
      · simp [own]
    exact same ▸ TagMove.sample p free
  | publish phase =>
    rename_i peer
    rename_i p value
    right
    have sampled : s.integerTags.saved p = some peer := by simp [Protocol.integerTags, phase]
    have after : (s.integerTags.publish p peer) =
        ({s with cell := Function.update s.cell p ⟨integer.next p peer, value⟩
                 writer := Function.update s.writer p .ready} : Protocol Nat Val readers).integerTags := by
      unfold Protocol.integerTags Tags.publish
      congr 1
      · funext q
        by_cases own : q = p
        · subst q
          simp [integer]
        · simp [own]
      · funext q
        by_cases own : q = p
        · subst q
          simp
        · simp [own]
    exact after ▸ TagMove.publish p sampled
  | replyWrite phase =>
    rename_i p
    left
    unfold Protocol.integerTags
    congr 1
    funext q
    by_cases own : q = p
    · subst q
      simp [phase]
    · simp [own]
  | invokeRead | sampleFirst | sampleSecond | reread | replyRead => exact Or.inl rfl

def ReaderPhase.parityOK : ReaderPhase Nat Val → Prop
  | .second left => left % 2 = 0
  | .reread left right => left % 2 = 0 ∧ right % 2 = 1
  | _ => True

theorem Step.reader_parity {s t : Protocol Nat Val readers} {p a}
    (move : Step integer Val readers p s a t)
    (valid : s.integerTags.Invariant)
    (prior : ∀ q, (s.reader q).parityOK) : ∀ q, (t.reader q).parityOK := by
  intro q
  cases move with
  | invokeWrite | sampleWrite | publish | replyWrite => exact prior q
  | invokeRead idle =>
    rename_i actor
    by_cases own : q = actor
    · subst q
      simp [ReaderPhase.parityOK]
    · simpa [own] using prior q
  | sampleFirst phase =>
    rename_i actor
    by_cases own : q = actor
    · subst q
      simpa [ReaderPhase.parityOK, Protocol.integerTags, Writer.parity] using valid.parity .first
    · simpa [own] using prior q
  | sampleSecond phase =>
    rename_i actor left
    by_cases own : q = actor
    · subst q
      have old := prior actor
      rw [phase] at old
      simp only [Function.update_self, ReaderPhase.parityOK]
      exact ⟨old, valid.parity .second⟩
    · simpa [own] using prior q
  | reread phase select =>
    rename_i actor left right source
    by_cases own : q = actor
    · subst q
      simp [ReaderPhase.parityOK]
    · simpa [own] using prior q
  | replyRead phase =>
    rename_i actor value
    by_cases own : q = actor
    · subst q
      simp [ReaderPhase.parityOK]
    · simpa [own] using prior q

theorem Step.integer_invariant {s t : Protocol Nat Val readers} {p a}
    (move : Step integer Val readers p s a t) (prior : s.integerTags.Invariant) :
    t.integerTags.Invariant := by
  rcases move.integer_tag_effect with same | tags
  · exact same ▸ prior
  · exact tags.invariant prior

end

end DistributedAlgorithms.SharedMemory.Bloom
