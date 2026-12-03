import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sort
import DistributedAlgorithms.SharedMemory.SnapshotRegister.CoreSafety
import DistributedAlgorithms.SharedMemory.SnapshotRegister.ValueModel

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

structure StampEncoding where
  support : Finset ℚ
  zero_mem : 0 ∈ support
  nonnegative : ∀ t ∈ support, 0 ≤ t

noncomputable def StampEncoding.code (e : StampEncoding) (stamp : ℚ) : Nat :=
  if h : stamp ∈ e.support then ((e.support.orderIsoOfFin rfl).symm ⟨stamp, h⟩).val else 0

theorem StampEncoding.lt_iff (e : StampEncoding) {x y : ℚ}
    (hx : x ∈ e.support) (hy : y ∈ e.support) : e.code x < e.code y ↔ x < y := by
  rw [StampEncoding.code, StampEncoding.code, dite_eq_left hx, dite_eq_left hy]
  exact (e.support.orderIsoOfFin rfl).symm.lt_iff_lt

theorem StampEncoding.code_zero (e : StampEncoding) : e.code 0 = 0 := by
  let iso := e.support.orderIsoOfFin rfl
  let first : Fin e.support.card := ⟨0, Finset.card_pos.mpr ⟨0, e.zero_mem⟩⟩
  have isMin : (⟨0, e.zero_mem⟩ : ↑e.support) ≤ iso first :=
    e.nonnegative (iso first).val (iso first).property
  have index := iso.symm.monotone isMin
  rw [iso.symm_apply_apply] at index
  rw [StampEncoding.code, dite_eq_left e.zero_mem]
  exact Nat.eq_zero_of_le_zero index


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

abbrev NumeralState := @SnapshotRegister.State

def StampEncoding.covers (e : StampEncoding) (tags : RationalMetadata writers) : Prop :=
  ∀ p, tags.visible p ∈ e.support ∧ tags.buffered p ∈ e.support

noncomputable def State.encodedSlots (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) : Fin writers → Entry Val :=
  fun p => ⟨e.code (s.tags.visible p), count p, s.value p⟩

noncomputable def State.encodeWritePhase
    (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) (p : Fin writers) : WriterPhase Val :=
  match s.writer p with
  | .idle => .idle
  | .survey val => .survey val
  | .buffered val => .commit ⟨e.code (s.tags.buffered p), count p + 1, val⟩
  | .ready => .ready

def State.encodeReadPhase (s : State (RationalMetadata writers) writers readers Val)
    (p : Fin readers) : ReaderPhase Val :=
  match s.reader p with
  | .idle => .idle
  | .survey => .survey
  | .ready val => .ready val

noncomputable def State.encode (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) : NumeralState writers readers Val :=
  ⟨s.initial, s.encodedSlots e count, s.encodeWritePhase e count, s.encodeReadPhase, s.serial⟩

theorem State.encode_key (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) (port : Port writers readers) :
    (s.encode e count).key port = s.key port := rfl

theorem State.encode_init (initial : Val) (e : StampEncoding) :
    (State.start (readers := readers) (rationalRules writers) initial).encode e (fun _ => 0) =
      SnapshotRegister.State.start initial := by
  change (⟨initial, fun _ => ⟨e.code 0, 0, initial⟩, fun _ => .idle, fun _ => .idle, fun _ => 0⟩ :
    NumeralState writers readers Val) = SnapshotRegister.State.start initial
  rw [e.code_zero]
  rfl

theorem rank_lt_of_stamp_lt {p q : Fin n} {a b : Entry Val} (lt : a.stamp < b.stamp) :
    rank p a < rank q b := by
  have byStamp : (a.stamp + 1) * n ≤ b.stamp * n :=
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt lt)
  have within : rank p a < (a.stamp + 1) * n := by
    unfold rank
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left p.isLt _
  exact (within.trans_le byStamp).trans_le (Nat.le_add_right _ _)

theorem State.rational_winner_encoded (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) {p : Fin writers}
    (covers : e.covers s.tags) (winner : s.tags.IsWinner p) :
    top (s.encodedSlots e count) (Nat.zero_lt_of_lt p.isLt) = p := by
  let slots := s.encodedSlots e count
  have maxRank (q : Fin writers) : rank q (slots q) ≤ rank p (slots p) := by
    obtain before | ⟨equal, lower⟩ := winner q
    · exact (rank_lt_of_stamp_lt ((e.lt_iff (covers q).1 (covers p).1).mpr before)).le
    · change e.code (s.tags.visible q) * writers + q.val ≤ e.code (s.tags.visible p) * writers + p.val
      rw [equal]
      exact Nat.add_le_add_left lower _
  exact rank_tie (le_antisymm (maxRank _) (top_max slots _ p))

theorem State.rational_read_encoded (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) (covers : e.covers s.tags) {value : Val}
    (sample : readValue (rationalRules writers) s value) :
    observed (s.encodedSlots e count) s.initial = value := by
  rcases sample with ⟨empty, eq⟩ | ⟨p, winner, eq⟩
  · subst writers
    simp [observed, eq]
  · have positive := Nat.zero_lt_of_lt p.isLt
    rw [observed, dite_eq_left positive, s.rational_winner_encoded e count covers winner]
    exact eq.symm

theorem State.rational_sample_encoded (s : State (RationalMetadata writers) writers readers Val)
    (e : StampEncoding) (count : Fin writers → Nat) (covers : e.covers s.tags)
    {p winner : Fin writers} {stamp : ℚ} (present : stamp ∈ e.support)
    (maximal : s.tags.IsWinner winner) (allowed : s.tags.CanBuffer p winner stamp) :
    GoodStamp (s.encodedSlots e count) p (e.code stamp) := by
  unfold GoodStamp
  dsimp only
  have topEq := s.rational_winner_encoded e count covers maximal
  rw [topEq]
  unfold RationalMetadata.CanBuffer at allowed
  by_cases own : p = winner
  · rw [ite_eq_left own] at allowed ⊢
    exact congrArg e.code allowed
  · rw [ite_eq_right own] at allowed ⊢
    exact (e.lt_iff (covers winner).1 present).mpr allowed


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

def Action.updateCount (a : Action Val writers) (count : Fin writers → Nat) : Fin writers → Nat :=
  match a with
  | .update p => Function.update count p (count p + 1)
  | _ => count

theorem Step.encode {s t : State (RationalMetadata writers) writers readers Val} {p a}
    (step : Step (rationalRules writers) p s a t) (e : StampEncoding)
    (covers : e.covers s.tags) (coversAfter : e.covers t.tags) (count : Fin writers → Nat) :
    ∃ actual : SnapshotRegister.Action Val writers,
      SnapshotRegister.Step p (s.encode e count) actual (t.encode e (a.updateCount count)) ∧
      actual.event = a.event := by
  classical
  cases step with
  | @invokeWrite w value own idle =>
    have old : (s.encode e count).writer w = .idle := by
      simp [State.encode, State.encodeWritePhase, idle]
    refine ⟨.external (.invoke (s.key p) (.write value)), ?_, rfl⟩
    have moves := SnapshotRegister.Step.invokeWrite (s := s.encode e count) (value := value) own old
    convert moves using 1 <;> try rfl
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = w <;> simp [State.encodeWritePhase, same]
  | @surveyWrite w value tags own phase chosen =>
    obtain ⟨winner, stamp, _, maximal, allowed, rfl⟩ := chosen
    have old : (s.encode e count).writer w = .survey value := by
      simp [State.encode, State.encodeWritePhase, phase]
    have present : stamp ∈ e.support := by
      have h := (coversAfter w).2
      simpa [RationalMetadata.surveyAt, RationalMetadata.buffered] using h
    have good := s.rational_sample_encoded e count covers present maximal allowed
    refine ⟨.writeSnapshot (e.code stamp), ?_, rfl⟩
    have moves := SnapshotRegister.Step.surveyWrite (s := s.encode e count) own old good
    convert moves using 1
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = w <;>
      simp [State.encodeWritePhase, RationalMetadata.surveyAt, RationalMetadata.buffered, prepareWith, State.encodedSlots, same]
  | @publish w value tags own phase written =>
    obtain ⟨_, rfl⟩ := written
    have old : (s.encode e count).writer w = .commit ⟨e.code (s.tags.buffered w), count w + 1, value⟩ := by
      simp [State.encode, State.encodeWritePhase, phase]
    refine ⟨.update w, ?_, rfl⟩
    have moves := SnapshotRegister.Step.publish (s := s.encode e count) own old
    convert moves using 1
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    · funext i
      by_cases same : i = w <;>
        simp [State.encodedSlots, RationalMetadata.publishAt, RationalMetadata.visible,
          RationalMetadata.buffered, same]
    · funext i
      by_cases same : i = w <;>
        simp [State.encodeWritePhase, RationalMetadata.publishAt, RationalMetadata.buffered, same]
  | @replyWrite w own phase =>
    have old : (s.encode e count).writer w = .ready := by
      simp [State.encode, State.encodeWritePhase, phase]
    refine ⟨.external (.respond (s.key p) .ack), ?_, rfl⟩
    have moves := SnapshotRegister.Step.replyWrite (s := s.encode e count) own old
    convert moves using 1 <;> try rfl
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = w <;> simp [State.encodeWritePhase, same]
  | @invokeRead r own idle =>
    have old : (s.encode e count).reader r = .idle := by
      simp [State.encode, State.encodeReadPhase, idle]
    refine ⟨.external (.invoke (s.key p) .read), ?_, rfl⟩
    have moves := SnapshotRegister.Step.invokeRead (s := s.encode e count) own old
    convert moves using 1 <;> try rfl
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = r <;> simp [State.encodeReadPhase, same]
  | @surveyRead r val own phase sample =>
    have old : (s.encode e count).reader r = .survey := by
      simp [State.encode, State.encodeReadPhase, phase]
    have result := s.rational_read_encoded e count covers sample
    refine ⟨.snapshot, ?_, rfl⟩
    have moves := SnapshotRegister.Step.surveyRead (s := s.encode e count) own old
    convert moves using 1
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = r <;> simp [State.encodeReadPhase, same, result]
  | @replyRead r val own phase =>
    have old : (s.encode e count).reader r = .ready val := by
      simp [State.encode, State.encodeReadPhase, phase]
    refine ⟨.external (.respond (s.key p) (.value val)), ?_, rfl⟩
    have moves := SnapshotRegister.Step.replyRead (s := s.encode e count) own old
    convert moves using 1 <;> try rfl
    simp [State.encode, Action.updateCount]
    repeat' apply And.intro
    all_goals try rfl
    funext i
    by_cases same : i = r <;> simp [State.encodeReadPhase, same]


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

def RationalNonnegative (m : RationalMetadata writers) : Prop :=
  ∀ p, 0 ≤ m.visible p ∧ 0 ≤ m.buffered p

theorem Step.nonnegative {s t : State (RationalMetadata writers) writers readers Val} {p a}
    (step : Step (rationalRules writers) p s a t) (before : RationalNonnegative s.tags) :
    RationalNonnegative t.tags := by
  cases step with
  | @surveyWrite w value tags own phase chosen =>
    obtain ⟨winner, stamp, _, _, allowed, rfl⟩ := chosen
    have stampNonnegative : 0 ≤ stamp := by
      unfold RationalMetadata.CanBuffer at allowed
      split at allowed
      · exact allowed ▸ (before winner).1
      · exact (before winner).1.trans allowed.le
    intro i
    refine ⟨(before i).1, ?_⟩
    by_cases same : i = w
    · subst i
      simpa [RationalMetadata.surveyAt, RationalMetadata.buffered] using stampNonnegative
    · simpa [RationalMetadata.surveyAt, RationalMetadata.buffered, same] using (before i).2
  | @publish w value tags own phase written =>
    obtain ⟨_, rfl⟩ := written
    intro i
    refine ⟨?_, (before i).2⟩
    by_cases same : i = w
    · subst i
      simpa [RationalMetadata.publishAt, RationalMetadata.visible] using (before w).2
    · simpa [RationalMetadata.publishAt, RationalMetadata.visible, same] using (before i).1
  | invokeWrite | replyWrite | invokeRead | surveyRead | replyRead => exact before

noncomputable def stampSupport (m : RationalMetadata writers) : Finset ℚ :=
  (Finset.univ.image m.visible) ∪ (Finset.univ.image m.buffered)

theorem support_covers (m : RationalMetadata writers) (p : Fin writers) :
    m.visible p ∈ stampSupport m ∧ m.buffered p ∈ stampSupport m := by
  unfold stampSupport
  exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p))),
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩

theorem support_nonnegative {m : RationalMetadata writers}
    (valid : RationalNonnegative m) (x : ℚ) (mem : x ∈ stampSupport m) : 0 ≤ x := by
  unfold stampSupport at mem
  rcases Finset.mem_union.mp mem with visible | buffer
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp visible
    exact (valid p).1
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp buffer
    exact (valid p).2

inductive Covered {writers readers : Nat} {Val : Type} (support : Finset ℚ) :
    State (RationalMetadata writers) writers readers Val → List (Label writers readers Val) →
    State (RationalMetadata writers) writers readers Val → Prop where
  | nil (includes : (stampSupport s.tags) ⊆ support) : Covered support s [] s
  | cons (includes : (stampSupport s.tags) ⊆ support) (moves : Step (rationalRules writers) p s a mid)
      (tail : Covered support mid word t) : Covered support s ((p,a) :: word) t

theorem Covered.front {s t : State (RationalMetadata writers) writers readers Val} {support word}
    (covered : Covered support s word t) : (stampSupport s.tags) ⊆ support := by
  cases covered with
  | nil inc => exact inc
  | cons inc _ _ => exact inc

theorem Covered.weaken {s t : State (RationalMetadata writers) writers readers Val} {support superset word}
    (covered : Covered support s word t) (subset : support ⊆ superset) : Covered superset s word t := by
  induction covered with
  | nil includes => exact .nil (includes.trans subset)
  | cons includes moves rest ih => exact .cons (includes.trans subset) moves ih

theorem Run.covered {s t : State (RationalMetadata writers) writers readers Val} {word}
    (run : Run (rationalRules writers) s word t) (valid : RationalNonnegative s.tags) :
    ∃ e : StampEncoding, Covered e.support s word t := by
  classical
  induction run with
  | nil s =>
    let support := insert 0 (stampSupport s.tags)
    let e : StampEncoding := ⟨support, Finset.mem_insert_self _ _, fun x mem => by
      rcases Finset.mem_insert.mp mem with rfl | inside
      · exact le_rfl
      · exact support_nonnegative valid x inside⟩
    exact ⟨e, .nil (fun _ member => Finset.mem_insert_of_mem member)⟩
  | @cons p s a mid word t moves rest ih =>
    obtain ⟨e, tail⟩ := ih (moves.nonnegative valid)
    let next : StampEncoding := ⟨(stampSupport s.tags) ∪ e.support, Finset.mem_union.mpr (Or.inr e.zero_mem),
      fun x mem => (Finset.mem_union.mp mem).elim (support_nonnegative valid x) (e.nonnegative x)⟩
    exact ⟨next, .cons (fun _ mem => Finset.mem_union.mpr (Or.inl mem)) moves
      (tail.weaken fun _ mem => Finset.mem_union.mpr (Or.inr mem))⟩

def observe (word : List (Label writers readers Val)) : History (Input Val) (Output Val) :=
  word.filterMap (fun label => label.2.event)

theorem Covered.encode {s t : State (RationalMetadata writers) writers readers Val} {word}
    {e : StampEncoding} (run : Covered e.support s word t) (count : Fin writers → Nat) :
    ∃ labels finish, SnapshotRegister.Run (s.encode e count) labels finish ∧
      SnapshotRegister.observe labels = observe word := by
  induction run generalizing count with
  | nil includes => exact ⟨[], _, .nil _, rfl⟩
  | @cons p s a mid word t includes moves rest ih =>
    have covered (q : Fin writers) : (s.tags.visible q ∈ e.support) ∧ (s.tags.buffered q ∈ e.support) :=
      ⟨includes (support_covers s.tags q).1, includes (support_covers s.tags q).2⟩
    have later (q : Fin writers) : (mid.tags.visible q ∈ e.support) ∧ (mid.tags.buffered q ∈ e.support) :=
      ⟨rest.front (support_covers mid.tags q).1, rest.front (support_covers mid.tags q).2⟩
    obtain ⟨action, step, observed⟩ := moves.encode e covered later count
    obtain ⟨labels, finish, tail, same⟩ := ih (a.updateCount count)
    refine ⟨(p,action) :: labels, finish, .cons step tail, ?_⟩
    change ((p,action) :: labels).filterMap (fun label => label.2.event) =
      ((p,a) :: word).filterMap (fun label => label.2.event)
    have filtered : labels.filterMap (fun label => label.2.event) = word.filterMap (fun label => label.2.event) := same
    simp only [List.filterMap_cons, observed, filtered]

theorem Run.rational_finite_linearizable {initial : Val}
    {t : State (RationalMetadata writers) writers readers Val} {word}
    (run : Run (rationalRules writers) (State.start (rationalRules writers) initial) word t) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  obtain ⟨e, covered⟩ := run.covered (fun _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨word', _, encoded, same⟩ := covered.encode (fun _ => 0)
  rw [State.encode_init] at encoded
  exact same ▸ encoded.finite_linearizable

theorem Run.bounded_finite_linearizable {initial : Val}
    {t : State (Metadata writers) writers readers Val} {word} (positive : 0 < writers)
    (run : Run (boundedRules writers) (State.start (boundedRules writers) initial) word t) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  obtain ⟨_, rational⟩ := run.lift_initialized positive
  exact rational.rational_finite_linearizable


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue
