import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.CountableDenseLinearOrder
import DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels
import DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedInvariants
import Mathlib.Data.Fintype.Basic

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

/-- A new timestamp can sit above the published maximum and strictly
between the retained lower and upper timestamps. This keeps old rational
timestamps fixed even when the new timestamp must precede a buffer that
was prepared earlier and has not yet been published. -/
theorem exists_rational_cut (floor : ℚ) (lower upper : Finset ℚ)
    (separates : ∀ x ∈ insert floor lower, ∀ y ∈ upper, x < y) :
    ∃ next : ℚ, floor < next ∧ (∀ x ∈ lower, x < next) ∧ (∀ y ∈ upper, next < y) := by
  obtain ⟨next, after, before⟩ := Order.exists_between_finsets (insert floor lower) upper separates
  exact ⟨next, after floor (Finset.mem_insert_self _ _),
    fun x member => after x (Finset.mem_insert_of_mem member), before⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

abbrev RationalMetadata (n : Nat) := (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → Bool)

def RationalMetadata.visible (m : RationalMetadata n) : Fin n → ℚ := m.1

def RationalMetadata.buffered (m : RationalMetadata n) : Fin n → ℚ := m.2.1

def RationalMetadata.armed (m : RationalMetadata n) : Fin n → Bool := m.2.2

def RationalMetadata.start (n : Nat) : RationalMetadata n :=
  ⟨fun _ => 0, fun _ => 0, fun _ => false⟩

inductive Location
  | visible
  | buffered
  deriving DecidableEq

def Metadata.at (s : Metadata n) (place : Location) (p : Fin n) : Label n :=
  match place with
  | .visible => s.visible p
  | .buffered => s.buffered p

def RationalMetadata.at (s : RationalMetadata n) (place : Location) (p : Fin n) : ℚ :=
  match place with
  | .visible => s.visible p
  | .buffered => s.buffered p

/-- Either compare occurrences at different writers, or compare the
same occurrence with itself. The two copies at a single writer are
also related through their equality below. -/
def comparable (i j : Fin n) (left right : Location) : Prop := i ≠ j ∨ left = right

structure LabelRefinement (b : Metadata n) (u : RationalMetadata n) : Prop where
  phase : b.armed = u.armed
  nonnegative : ∀ place i, 0 ≤ u.at place i
  earlier_iff : ∀ left right i j, comparable i j left right →
    (earlier (b.at left i) (b.at right j) ↔ u.at left i < u.at right j)
  own_eq_iff : ∀ i, b.visible i = b.buffered i ↔ u.visible i = u.buffered i

theorem LabelRefinement.start (n : Nat) : LabelRefinement (Metadata.start n) (RationalMetadata.start n) := by
  refine ⟨rfl, ?_, ?_, fun _ => iff_of_true rfl rfl⟩
  · intro place i
    cases place <;> exact le_rfl
  · have zero (place : Location) (i : Fin n) : (Metadata.start n).at place i = zeroLabel := by
      cases place <;> rfl
    have ratZero (place : Location) (i : Fin n) : (RationalMetadata.start n).at place i = 0 := by
      cases place <;> rfl
    intro left right i j _
    rw [zero, zero, ratZero, ratZero]
    exact iff_of_false (fun bad => earlier_asymm bad bad) (lt_irrefl _)

theorem LabelRefinement.eq_iff {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (left right : Location) (i j : Fin n) (compat : comparable i j left right) :
    b.at left i = b.at right j ↔ u.at left i = u.at right j := by
  constructor
  · intro equal
    rcases lt_trichotomy (u.at left i) (u.at right j) with lt | same | gt
    · have contradiction := (rel.earlier_iff _ _ _ _ compat).mpr lt
      rw [equal] at contradiction
      exact (earlier_asymm contradiction contradiction).elim
    · exact same
    · have reverse : comparable j i right left := compat.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      have contradiction := (rel.earlier_iff _ _ _ _ reverse).mpr gt
      rw [equal] at contradiction
      exact (earlier_asymm contradiction contradiction).elim
  · intro equal
    by_contra! ne
    rcases earlier_total ne with lt | gt
    · exact (lt_irrefl _ (equal ▸ (rel.earlier_iff _ _ _ _ compat).mp lt))
    · have reverse : comparable j i right left := compat.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      exact (lt_irrefl _ (equal ▸ (rel.earlier_iff _ _ _ _ reverse).mp gt))

def RationalMetadata.IsWinner (u : RationalMetadata n) (p : Fin n) : Prop :=
  ∀ i, u.visible i < u.visible p ∨ (u.visible i = u.visible p ∧ i ≤ p)

theorem LabelRefinement.winner_iff {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (p : Fin n) :
    IsWinner b.visible p ↔ u.IsWinner p := by
  constructor <;> intro maximal i <;> obtain less | ⟨same, le⟩ := maximal i
  · exact Or.inl ((rel.earlier_iff .visible .visible i p (Or.inr rfl)).mp less)
  · exact Or.inr ⟨(rel.eq_iff .visible .visible i p (Or.inr rfl)).mp same, le⟩
  · exact Or.inl ((rel.earlier_iff .visible .visible i p (Or.inr rfl)).mpr less)
  · exact Or.inr ⟨(rel.eq_iff .visible .visible i p (Or.inr rfl)).mpr same, le⟩

def RationalMetadata.CanBuffer (u : RationalMetadata n) (p top : Fin n) (tag : ℚ) : Prop :=
  if p = top then tag = u.visible top else u.visible top < tag

inductive RationalMove {n : Nat} (actor : Fin n) : RationalMetadata n → RationalMetadata n → Prop where
  | survey {s} (idle : s.armed actor = false) (winner : Fin n) (best : s.IsWinner winner)
      (tag : ℚ) (allowed : s.CanBuffer actor winner tag) :
    RationalMove actor s ⟨s.visible, Function.update s.buffered actor tag,
      Function.update s.armed actor true⟩
  | publish {s} (active : s.armed actor = true) :
    RationalMove actor s ⟨Function.update s.visible actor (s.buffered actor), s.buffered,
      Function.update s.armed actor false⟩

def Metadata.publishAt (s : Metadata n) (p : Fin n) : Metadata n :=
  ⟨Function.update s.visible p (s.buffered p), s.buffered, Function.update s.armed p false⟩

def RationalMetadata.publishAt (s : RationalMetadata n) (p : Fin n) : RationalMetadata n :=
  ⟨Function.update s.visible p (s.buffered p), s.buffered, Function.update s.armed p false⟩

theorem LabelRefinement.publish {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (p : Fin n) :
    LabelRefinement (b.publishAt p) (u.publishAt p) := by
  classical
  let source (place : Location) (i : Fin n) : Location := if i = p then .buffered else place
  have boundedAt (place : Location) (i : Fin n) :
      (b.publishAt p).at place i = b.at (source place i) i := by
    by_cases same : i = p <;> cases place <;>
      simp [source, same, Metadata.at, Metadata.publishAt, Metadata.visible, Metadata.buffered]
  have rationalAt (place : Location) (i : Fin n) :
      (u.publishAt p).at place i = u.at (source place i) i := by
    by_cases same : i = p <;> cases place <;>
      simp [source, same, RationalMetadata.at, RationalMetadata.publishAt,
        RationalMetadata.visible, RationalMetadata.buffered]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Function.update b.armed p false = Function.update u.armed p false
    rw [rel.phase]
  · intro place i
    rw [rationalAt]
    exact rel.nonnegative _ _
  · intro left right i j compat
    rw [boundedAt, boundedAt, rationalAt, rationalAt]
    apply rel.earlier_iff
    rcases compat with diff | same
    · exact Or.inl diff
    · subst right
      by_cases diff : i = j
      · subst j
        exact Or.inr rfl
      · exact Or.inl diff
  · intro i
    by_cases same : i = p
    · subst i
      simp [Metadata.publishAt, Metadata.visible, Metadata.buffered, RationalMetadata.publishAt,
        RationalMetadata.visible, RationalMetadata.buffered]
    · simpa [Metadata.publishAt, Metadata.visible, Metadata.buffered, RationalMetadata.publishAt,
        RationalMetadata.visible, RationalMetadata.buffered, same] using rel.own_eq_iff i


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

noncomputable def Metadata.surveyAt (s : Metadata n) (p winner : Fin n) : Metadata n :=
  ⟨s.visible, Function.update s.buffered p (chooseLabel s.visible p winner),
    Function.update s.armed p true⟩

def RationalMetadata.surveyAt (s : RationalMetadata n) (p : Fin n) (fresh : ℚ) : RationalMetadata n :=
  ⟨s.visible, Function.update s.buffered p fresh, Function.update s.armed p true⟩

structure BufferPlacement (b : Metadata n) (u : RationalMetadata n) (p winner : Fin n)
    (fresh : ℚ) : Prop where
  allowed : u.CanBuffer p winner fresh
  valid : 0 ≤ fresh
  order : ∀ place q, q ≠ p →
    ((earlier (chooseLabel b.visible p winner) (b.at place q) ↔ fresh < u.at place q) ∧
      (earlier (b.at place q) (chooseLabel b.visible p winner) ↔ u.at place q < fresh))
  own_eq : b.visible p = chooseLabel b.visible p winner ↔ u.visible p = fresh

theorem LabelRefinement.survey {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (p winner : Fin n) (fresh : ℚ)
    (places : BufferPlacement b u p winner fresh) :
    LabelRefinement (b.surveyAt p winner) (u.surveyAt p fresh) := by
  classical
  let changed (place : Location) (i : Fin n) : Prop := place = .buffered ∧ i = p
  have changedB (place : Location) (i : Fin n) (eq : changed place i) :
      (b.surveyAt p winner).at place i = chooseLabel b.visible p winner := by
    obtain ⟨rfl, rfl⟩ := eq
    simp [Metadata.at, Metadata.buffered, Metadata.surveyAt]
  have changedU (place : Location) (i : Fin n) (eq : changed place i) :
      (u.surveyAt p fresh).at place i = fresh := by
    obtain ⟨rfl, rfl⟩ := eq
    simp [RationalMetadata.at, RationalMetadata.buffered, RationalMetadata.surveyAt]
  have otherB (place : Location) (i : Fin n) (ne : ¬ changed place i) :
      (b.surveyAt p winner).at place i = b.at place i := by
    cases place with
    | visible => rfl
    | buffered =>
      have different : i ≠ p := fun same => ne ⟨rfl, same⟩
      simp [Metadata.at, Metadata.buffered, Metadata.surveyAt, different]
  have otherU (place : Location) (i : Fin n) (ne : ¬ changed place i) :
      (u.surveyAt p fresh).at place i = u.at place i := by
    cases place with
    | visible => rfl
    | buffered =>
      have different : i ≠ p := fun same => ne ⟨rfl, same⟩
      simp [RationalMetadata.at, RationalMetadata.buffered, RationalMetadata.surveyAt, different]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Function.update b.armed p true = Function.update u.armed p true
    rw [rel.phase]
  · intro place i
    by_cases hit : changed place i
    · rw [changedU _ _ hit]
      exact places.valid
    · rw [otherU _ _ hit]
      exact rel.nonnegative _ _
  · intro left right i j compat
    by_cases hitLeft : changed left i <;> by_cases hitRight : changed right j
    · rw [changedB _ _ hitLeft, changedB _ _ hitRight, changedU _ _ hitLeft, changedU _ _ hitRight]
      exact iff_of_false (fun bad => earlier_asymm bad bad) (lt_irrefl _)
    · rw [changedB _ _ hitLeft, otherB _ _ hitRight, changedU _ _ hitLeft, otherU _ _ hitRight]
      have ne : j ≠ p := by
        intro same
        rcases compat with diff | loc
        · exact diff (hitLeft.2.trans same.symm)
        · exact hitRight ⟨loc.symm.trans hitLeft.1, same⟩
      exact (places.order right j ne).1
    · rw [otherB _ _ hitLeft, changedB _ _ hitRight, otherU _ _ hitLeft, changedU _ _ hitRight]
      have ne : i ≠ p := by
        intro same
        rcases compat with diff | loc
        · exact diff (same.trans hitRight.2.symm)
        · exact hitLeft ⟨loc.trans hitRight.1, same⟩
      exact (places.order left i ne).2
    · rw [otherB _ _ hitLeft, otherB _ _ hitRight, otherU _ _ hitLeft, otherU _ _ hitRight]
      exact rel.earlier_iff _ _ _ _ compat
  · intro i
    by_cases same : i = p
    · subst i
      simpa [Metadata.surveyAt, Metadata.visible, Metadata.buffered, RationalMetadata.surveyAt,
        RationalMetadata.visible, RationalMetadata.buffered] using places.own_eq
    · simpa [Metadata.surveyAt, Metadata.visible, Metadata.buffered, RationalMetadata.surveyAt,
        RationalMetadata.visible, RationalMetadata.buffered, same] using rel.own_eq_iff i

theorem LabelRefinement.bufferAtWinner {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (p : Fin n) :
    BufferPlacement b u p p (u.visible p) := by
  have select : chooseLabel b.visible p p = b.visible p := by simp [chooseLabel]
  refine ⟨by simp [RationalMetadata.CanBuffer], rel.nonnegative .visible p, ?_, ?_⟩
  · intro place q other
    rw [select]
    exact ⟨rel.earlier_iff .visible place p q (Or.inl other.symm),
      rel.earlier_iff place .visible q p (Or.inl other)⟩
  · rw [select]
    exact iff_of_true rfl rfl


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

def Metadata.timestamps (m : Metadata n) : State n :=
  ⟨m.visible, m.buffered⟩

theorem winner_iff_rightmost (t : Fin n → Label n) (p : Fin n) :
    IsWinner t p ↔ IsRightmostMax t p := by
  constructor
  · intro winner
    refine ⟨?_, ?_⟩
    · intro i
      rcases winner i with h | ⟨eq, _⟩
      · exact Or.inr h
      · exact Or.inl eq
    · intro i same
      rcases winner i with h | ⟨_, le⟩
      · rw [same] at h
        exact (earlier_asymm h h).elim
      · exact le
  · intro rightmost i
    rcases rightmost.1 i with eq | h
    · exact Or.inr ⟨eq, rightmost.2 i eq⟩
    · exact Or.inl h

theorem Metadata.survey_timestamps (m : Metadata n) (p winner : Fin n) :
    (m.surveyAt p winner).timestamps = snapshotStep m.timestamps p winner := by
  have buf : Function.update m.buffered p (chooseLabel m.visible p winner) =
      updateSlot m.buffered p (chooseLabel m.visible p winner) := by
    funext i
    by_cases equal : i = p <;> simp [updateSlot, equal]
  change State.mk m.visible (Function.update m.buffered p (chooseLabel m.visible p winner)) =
    State.mk m.visible (updateSlot m.buffered p (chooseLabel m.visible p winner))
  rw [buf]

theorem Metadata.publish_timestamps (m : Metadata n) (p : Fin n) :
    (m.publishAt p).timestamps = publishStep m.timestamps p := by
  have slot : Function.update m.visible p (m.buffered p) = updateSlot m.visible p (m.buffered p) := by
    funext i
    by_cases equal : i = p <;> simp [updateSlot, equal]
  change State.mk (Function.update m.visible p (m.buffered p)) m.buffered =
    State.mk (updateSlot m.visible p (m.buffered p)) m.buffered
  rw [slot]

theorem Metadata.survey_inv {m : Metadata n} (inv : ReachableInv m.timestamps)
    {p winner : Fin n} (maximal : IsWinner m.visible winner) :
    ReachableInv (m.surveyAt p winner).timestamps := by
  rw [m.survey_timestamps]
  exact snapshotStep_preserves_reachableInv inv ((winner_iff_rightmost _ _).mp maximal)

def RationalMetadata.current_le_buffer (u : RationalMetadata n) : Prop :=
  ∀ p, u.visible p ≤ u.buffered p

theorem RationalMove.current_le_buffer {u v : RationalMetadata n} {p : Fin n}
    (step : RationalMove p u v) (valid : u.current_le_buffer) : v.current_le_buffer := by
  intro i
  cases step with
  | survey idle winner maximal tag allowed =>
    by_cases own : i = p
    · subst i
      have floor : u.visible p ≤ u.visible winner := by
        rcases maximal p with less | ⟨eq, _⟩
        · exact less.le
        · exact eq.le
      by_cases same : p = winner
      · rw [RationalMetadata.CanBuffer, ite_eq_left same] at allowed
        simpa [RationalMetadata.visible, RationalMetadata.buffered, allowed] using floor
      · rw [RationalMetadata.CanBuffer, ite_eq_right same] at allowed
        simpa [RationalMetadata.visible, RationalMetadata.buffered] using floor.trans allowed.le
    · simpa [RationalMetadata.visible, RationalMetadata.buffered, own] using valid i
  | publish active =>
    by_cases own : i = p
    · subst i
      simp [RationalMetadata.visible, RationalMetadata.buffered]
    · simpa [RationalMetadata.visible, RationalMetadata.buffered, own] using valid i


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

/-- Assign a rational to a new timestamp from its comparisons with the
finite cohort of old ones. A zero comparison requires equality, which
can represent a different writer reusing the same visible timestamp. -/
theorem place_among_cohort {Index : Type} [Fintype Index] (old : Index → ℚ) (floor : ℚ)
    (side : Index → Ordering)
    (equal : ∀ i, side i = .eq → floor < old i ∧ ∀ j, compare (old j) (old i) = side j)
    (upper : ∀ i, side i = .gt → floor < old i)
    (separated : ∀ i j, side i = .lt → side j = .gt → old i < old j) :
    ∃ fresh : ℚ, floor < fresh ∧ ∀ i, compare (old i) fresh = side i := by
  classical
  by_cases reuse : ∃ i, side i = .eq
  · obtain ⟨i, same⟩ := reuse
    exact ⟨old i, equal i same⟩
  · let lower := (Finset.univ.filter (fun i => side i = .lt)).image old
    let above := (Finset.univ.filter (fun i => side i = .gt)).image old
    have gap : ∀ x ∈ insert floor lower, ∀ y ∈ above, x < y := by
      intro x xMember y yMember
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp yMember
      have high := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_insert.mp xMember with rfl | chosen
      · exact upper j high
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp chosen
        exact separated i j (Finset.mem_filter.mp hi).2 high
    obtain ⟨fresh, grows, beyond, before⟩ := exists_rational_cut floor lower above gap
    refine ⟨fresh, grows, ?_⟩
    intro i
    cases kind : side i with
    | lt =>
      have membership : old i ∈ lower :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, kind⟩, rfl⟩
      exact (compare_lt_iff_lt).mpr (beyond _ membership)
    | eq => exact (reuse ⟨i, kind⟩).elim
    | gt =>
      have membership : old i ∈ above :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, kind⟩, rfl⟩
      exact (compare_gt_iff_gt).mpr (before _ membership)


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

def Location.isBuffered : Location → Bool
  | .visible => false
  | .buffered => true

theorem Metadata.at_timestamps (s : Metadata n) (place : Location) (i : Fin n) :
    s.timestamps.labelOf i place.isBuffered = s.at place i := by
  cases place <;> rfl

theorem Metadata.trans_three {s : Metadata n} (valid : MixedTransitive s.timestamps)
    {i j k : Fin n} {left mid right : Location}
    (ij : comparable i j left mid) (jk : comparable j k mid right) (ik : comparable i k left right)
    (first : earlierOrEq (s.at left i) (s.at mid j))
    (second : earlierOrEq (s.at mid j) (s.at right k)) :
    earlierOrEq (s.at left i) (s.at right k) := by
  have same {a b : Fin n} {locA locB : Location} (ok : comparable a b locA locB)
      (eq : a = b) : locA.isBuffered = locB.isBuffered := by
    rcases ok with different | rfl
    · exact (different eq).elim
    · rfl
  have trans := mixedTransitive_imp_triple valid i j k left.isBuffered mid.isBuffered right.isBuffered
    (same ij) (same jk) (same ik)
  simpa only [Metadata.at_timestamps] using trans
    (by simpa only [Metadata.at_timestamps] using first)
    (by simpa only [Metadata.at_timestamps] using second)

theorem Metadata.trans_three_strict {s : Metadata n} (valid : MixedTransitive s.timestamps)
    {i j k : Fin n} {left mid right : Location}
    (ij : comparable i j left mid) (jk : comparable j k mid right) (ik : comparable i k left right)
    (first : earlier (s.at left i) (s.at mid j))
    (second : earlierOrEq (s.at mid j) (s.at right k)) :
    earlier (s.at left i) (s.at right k) := by
  rcases Metadata.trans_three valid ij jk ik (Or.inr first) second with eq | strict
  · rw [← eq] at second
    exact (not_earlierOrEq_of_earlier first second).elim
  · exact strict

theorem Metadata.trans_three_strict_right {s : Metadata n} (valid : MixedTransitive s.timestamps)
    {i j k : Fin n} {left mid right : Location}
    (ij : comparable i j left mid) (jk : comparable j k mid right) (ik : comparable i k left right)
    (first : earlierOrEq (s.at left i) (s.at mid j))
    (second : earlier (s.at mid j) (s.at right k)) :
    earlier (s.at left i) (s.at right k) := by
  rcases Metadata.trans_three valid ij jk ik first (Or.inr second) with eq | strict
  · rw [eq] at first
    exact (not_earlierOrEq_of_earlier second first).elim
  · exact strict

@[simp] theorem Metadata.survey_at_acting_buffer (s : Metadata n) (p winner : Fin n) :
    (s.surveyAt p winner).at .buffered p = chooseLabel s.visible p winner := by
  simp [Metadata.surveyAt, Metadata.at, Metadata.buffered]

theorem Metadata.survey_at_other (s : Metadata n) (p winner q : Fin n)
    (place : Location) (other : q ≠ p) : (s.surveyAt p winner).at place q = s.at place q := by
  cases place with
  | visible => rfl
  | buffered => simp [Metadata.surveyAt, Metadata.at, Metadata.buffered, other]

theorem Metadata.new_above_other_visible {s : Metadata n} {p winner q : Fin n}
    (distinct : p ≠ winner) (other : q ≠ p) (best : IsWinner s.visible winner)
    (after : MixedTransitive (s.surveyAt p winner).timestamps) :
    earlier (s.visible q) (chooseLabel s.visible p winner) := by
  have maxLE := (winner_iff_rightmost _ _).mp best
  have old : earlierOrEq ((s.surveyAt p winner).at .visible q) ((s.surveyAt p winner).at .visible winner) :=
    maxLE.1 q
  have new : earlier ((s.surveyAt p winner).at .visible winner) ((s.surveyAt p winner).at .buffered p) := by
    rw [s.survey_at_acting_buffer]
    exact new_label_after_winner _ distinct
  change earlier (s.at .visible q) _
  simpa only [s.survey_at_acting_buffer, s.survey_at_other p winner q .visible other] using
    Metadata.trans_three_strict_right after (Or.inr rfl) (Or.inl distinct.symm) (Or.inl other) old new

theorem Metadata.new_not_own {s : Metadata n} {p winner : Fin n} (distinct : p ≠ winner)
    (best : IsWinner s.visible winner) :
    s.visible p ≠ chooseLabel s.visible p winner := by
  have wins := new_label_after_winner s.visible distinct
  intro equal
  rw [← equal] at wins
  exact not_earlierOrEq_of_earlier wins (((winner_iff_rightmost _ _).mp best).1 p)

/-- If two retained occurrences bracket the new buffer, their old real
timestamps are strictly separated. Compatible occurrences use the verified
post-snapshot transitivity. For an incompatible pair at the same writer,
the lower occurrence must be the visible one and the upper the buffered one. -/
theorem BufferPlacement.cohorts_separated {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (monotone : u.current_le_buffer) {p winner i j : Fin n}
    (different : p ≠ winner) (best : IsWinner b.visible winner)
    (post : MixedTransitive (b.surveyAt p winner).timestamps) {left right : Location}
    (leftOther : i ≠ p) (rightOther : j ≠ p)
    (lower : earlier (b.at left i) (chooseLabel b.visible p winner))
    (upper : earlier (chooseLabel b.visible p winner) (b.at right j)) :
    u.at left i < u.at right j := by
  have highBuffered : right = .buffered := by
    cases right with
    | buffered => rfl
    | visible =>
      exact (earlier_asymm upper (b.new_above_other_visible different rightOther best post)).elim
  subst right
  by_cases compatible : comparable i j left .buffered
  · have lowAfter : earlier ((b.surveyAt p winner).at left i) ((b.surveyAt p winner).at .buffered p) := by
      rwa [b.survey_at_other _ _ _ _ leftOther, b.survey_at_acting_buffer]
    have highAfter : earlierOrEq ((b.surveyAt p winner).at .buffered p)
        ((b.surveyAt p winner).at .buffered j) := by
      rw [b.survey_at_other _ _ _ _ rightOther, b.survey_at_acting_buffer]
      exact Or.inr upper
    have order := Metadata.trans_three_strict post (Or.inl leftOther) (Or.inl rightOther.symm) compatible lowAfter highAfter
    rw [b.survey_at_other _ _ _ _ leftOther, b.survey_at_other _ _ _ _ rightOther] at order
    exact (rel.earlier_iff _ _ _ _ compatible).mp order
  · have iEq : i = j := by
      by_contra notEq
      exact compatible (Or.inl notEq)
    subst j
    cases left with
    | buffered => exact (compatible (Or.inr rfl)).elim
    | visible =>
      refine lt_of_le_of_ne (monotone i) ?_
      intro eq
      have boundedEq := (rel.own_eq_iff i).mpr eq
      change earlier (b.visible i) _ at lower
      rw [boundedEq] at lower
      exact earlier_asymm upper lower

theorem BufferPlacement.upper_above_floor {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) {p winner q : Fin n} (place : Location)
    (different : p ≠ winner) (other : q ≠ p) (winnerCopies : b.buffered winner = b.visible winner)
    (post : MixedTransitive (b.surveyAt p winner).timestamps)
    (upper : earlierOrEq (chooseLabel b.visible p winner) (b.at place q)) :
    u.visible winner < u.at place q := by
  have winnerLt := new_label_after_winner b.visible different
  by_cases same : q = winner
  · subst q
    have equals : b.at place winner = b.visible winner := by
      cases place with
      | visible => rfl
      | buffered => exact winnerCopies
    rw [equals] at upper
    exact (not_earlierOrEq_of_earlier winnerLt upper).elim
  · have low : earlier ((b.surveyAt p winner).at .visible winner) ((b.surveyAt p winner).at .buffered p) := by
      rw [b.survey_at_acting_buffer]
      exact winnerLt
    have high : earlierOrEq ((b.surveyAt p winner).at .buffered p) ((b.surveyAt p winner).at place q) := by
      rwa [b.survey_at_acting_buffer, b.survey_at_other _ _ _ _ other]
    have strict := Metadata.trans_three_strict post (Or.inl different.symm) (Or.inl other.symm)
      (Or.inl (Ne.symm same)) low high
    rw [b.survey_at_other _ _ _ _ different.symm, b.survey_at_other _ _ _ _ other] at strict
    exact (rel.earlier_iff _ _ _ _ (Or.inl (Ne.symm same))).mp strict


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

instance : Fintype Location where
  elems := {.visible, .buffered}
  complete place := by cases place <;> simp

noncomputable def compareLabel (a b : Label n) : Ordering := by
  classical
  exact if earlier a b then .lt else if a = b then .eq else .gt

theorem compareLabel_lt {a b : Label n} : compareLabel a b = .lt ↔ earlier a b := by
  classical
  by_cases h : earlier a b <;> by_cases eq : a = b <;> simp [compareLabel, h, eq]

theorem compareLabel_eq {a b : Label n} : compareLabel a b = .eq ↔ a = b := by
  classical
  by_cases eq : a = b
  · subst b
    simp [compareLabel, earlier_irrefl]
  · by_cases h : earlier a b <;> simp [compareLabel, h, eq]

theorem compareLabel_gt {a b : Label n} : compareLabel a b = .gt ↔ earlier b a := by
  classical
  by_cases h : earlier a b
  · simp [compareLabel, h, earlier_asymm h]
  · by_cases eq : a = b
    · subst b
      simp [compareLabel, earlier_irrefl]
    · have reverse := (earlier_total eq).resolve_left h
      simp [compareLabel, h, eq, reverse]

theorem BufferPlacement.reuse_comparison {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (monotone : u.current_le_buffer) {p winner i j : Fin n}
    (different : p ≠ winner) (best : IsWinner b.visible winner)
    (post : MixedTransitive (b.surveyAt p winner).timestamps) {anchor place : Location}
    (iOther : i ≠ p) (jOther : j ≠ p)
    (equal : b.at anchor i = chooseLabel b.visible p winner) :
    compare (u.at place j) (u.at anchor i) = compareLabel (b.at place j) (chooseLabel b.visible p winner) := by
  by_cases compatible : comparable j i place anchor
  · rw [← equal]
    cases raw : compareLabel (b.at place j) (b.at anchor i) with
    | lt => exact compare_lt_iff_lt.mpr ((rel.earlier_iff _ _ _ _ compatible).mp (compareLabel_lt.mp raw))
    | eq => exact compare_eq_iff_eq.mpr ((rel.eq_iff _ _ _ _ compatible).mp (compareLabel_eq.mp raw))
    | gt =>
      have compat' : comparable i j anchor place :=
        compatible.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      exact compare_gt_iff_gt.mpr ((rel.earlier_iff _ _ _ _ compat').mp (compareLabel_gt.mp raw))
  · have same : j = i := by
      by_contra h
      exact compatible (Or.inl h)
    subst j
    have buf : anchor = .buffered := by
      cases anchor with
      | buffered => rfl
      | visible =>
        have below := b.new_above_other_visible different iOther best post
        change b.visible i = _ at equal
        rw [equal] at below
        exact (earlier_irrefl _ below).elim
    subst anchor
    cases place with
    | buffered => exact (compatible (Or.inr rfl)).elim
    | visible =>
      have below := b.new_above_other_visible different iOther best post
      have strict : u.visible i < u.buffered i := by
        refine lt_of_le_of_ne (monotone i) ?_
        intro same
        have bounded := (rel.own_eq_iff i).mpr same
        change b.buffered i = _ at equal
        rw [bounded, equal] at below
        exact earlier_irrefl _ below
      exact (compare_lt_iff_lt.mpr strict).trans (compareLabel_lt.mpr below).symm

theorem LabelRefinement.fresh_buffer {b : Metadata n} {u : RationalMetadata n}
    (rel : LabelRefinement b u) (monotone : u.current_le_buffer) {p winner : Fin n}
    (different : p ≠ winner) (best : IsWinner b.visible winner)
    (before : ReachableInvAt b.timestamps winner) :
    ∃ fresh : ℚ, BufferPlacement b u p winner fresh := by
  let Index := {q : Fin n // q ≠ p} × Location
  let next := chooseLabel b.visible p winner
  let old (i : Index) := u.at i.2 i.1.val
  let side (i : Index) := compareLabel (b.at i.2 i.1.val) next
  have post : MixedTransitive (b.surveyAt p winner).timestamps := by
    rw [b.survey_timestamps]
    exact snapshotStep_preserves_mixedTransitive before
  have copies : b.buffered winner = b.visible winner := before.winnerBufEq
  have equal (i : Index) (same : side i = .eq) :
      u.visible winner < old i ∧ ∀ j, compare (old j) (old i) = side j := by
    have boundedEq := compareLabel_eq.mp same
    refine ⟨BufferPlacement.upper_above_floor rel i.2 different i.1.property copies post
      (Or.inl boundedEq.symm), fun j => ?_⟩
    exact BufferPlacement.reuse_comparison rel monotone different best post i.1.property j.1.property boundedEq
  have upper (i : Index) (gt : side i = .gt) : u.visible winner < old i :=
    BufferPlacement.upper_above_floor rel i.2 different i.1.property copies post
      (Or.inr (compareLabel_gt.mp gt))
  have separated (i j : Index) (lt : side i = .lt) (gt : side j = .gt) : old i < old j :=
    BufferPlacement.cohorts_separated rel monotone different best post i.1.property j.1.property
      (compareLabel_lt.mp lt) (compareLabel_gt.mp gt)
  obtain ⟨fresh, greater, agrees⟩ := place_among_cohort old (u.visible winner) side equal upper separated
  have growing : u.visible p < fresh := by
    obtain lt | ⟨eq, _⟩ := ((rel.winner_iff winner).mp best) p
    · exact lt.trans greater
    · exact eq ▸ greater
  refine ⟨fresh, ⟨by simpa [RationalMetadata.CanBuffer, different] using greater,
    (rel.nonnegative .visible winner).trans greater.le, ?_, ?_⟩⟩
  · intro place q other
    have same := agrees (⟨⟨q, other⟩, place⟩ : Index)
    change compare (u.at place q) fresh = compareLabel (b.at place q) next at same
    exact ⟨compareLabel_gt.symm.trans (by rw [← same]; exact compare_gt_iff_gt),
      compareLabel_lt.symm.trans (by rw [← same]; exact compare_lt_iff_lt)⟩
  · exact iff_of_false (b.new_not_own different best) (ne_of_lt growing)


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels
