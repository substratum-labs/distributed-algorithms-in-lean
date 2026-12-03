import DistributedAlgorithms.SharedMemory.RegisterPrecedence

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

/-- The first two fields determine the order of records, while the
publication count distinguishes records from the same writer using an
unchanged visible tag. -/
structure Entry (Val : Type) where
  stamp : Nat
  published : Nat
  value : Val

def rank (w : Fin n) (entry : Entry Val) : Nat := entry.stamp * n + w.val

def version (w : Fin n) (entry : Entry Val) : Nat × Nat :=
  (rank w entry, entry.published)

def VersionLT (src dst : Nat × Nat) : Prop :=
  src.1 < dst.1 ∨ (src.1 = dst.1 ∧ src.2 < dst.2)

theorem rank_tie {p q : Fin n} {left right : Entry Val}
    (same : rank p left = rank q right) : p = q := by
  have modSame := congrArg (fun x => x % n) same
  unfold rank at modSame
  simpa [Nat.add_mod, Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt, Fin.ext_iff] using modSame

theorem top_stamp {all : Fin n → Entry Val} {p top : Fin n}
    (greatest : ∀ q, rank q (all q) ≤ rank top (all top)) :
    (all p).stamp ≤ (all top).stamp := by
  by_contra! bigger
  have byStamp : ((all top).stamp + 1) * n ≤ (all p).stamp * n :=
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt bigger)
  have belowNext : rank top (all top) < ((all top).stamp + 1) * n := by
    unfold rank
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left top.isLt _
  have higher : rank top (all top) < rank p (all p) :=
    (belowNext.trans_le byStamp).trans_le (Nat.le_add_right _ _)
  exact (Nat.not_lt_of_ge (greatest p)) higher

/-- A writer whose previous slot is currently maximal can keep its tag.
Otherwise it chooses a fresh number above all sampled slots. -/
def stampFrom (all : Fin n → Entry Val) (p top : Fin n) : Nat :=
  if p = top then (all top).stamp else (all top).stamp + 1

def replaceEntry (all : Fin n → Entry Val) (p top : Fin n) (value : Val) : Entry Val :=
  ⟨stampFrom all p top, (all p).published + 1, value⟩

/-- Both branches place the new write above the whole sampled snapshot.
In the reuse branch, only the writer's own slot can have equal rank. -/
theorem replacement_above_snapshot {all : Fin n → Entry Val} {p top : Fin n} (value : Val)
    (greatest : ∀ q, rank q (all q) ≤ rank top (all top)) (q : Fin n) :
    VersionLT (version q (all q)) (version p (replaceEntry all p top value)) := by
  by_cases own : p = top
  · subst top
    have noGreater := greatest q
    by_cases same : rank q (all q) = rank p (all p)
    · have samePort := rank_tie same
      subst q
      apply Or.inr
      constructor
      · simp [version, rank, replaceEntry, stampFrom]
      · exact Nat.lt_succ_self _
    · apply Or.inl
      simpa [version, rank, replaceEntry, stampFrom] using Nat.lt_of_le_of_ne noGreater same
  · apply Or.inl
    have leStamp := top_stamp greatest (p := q)
    change rank q (all q) < stampFrom all p top * n + p.val
    rw [stampFrom, ite_eq_right own]
    have lower : rank q (all q) < ((all q).stamp + 1) * n := by
      unfold rank
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left q.isLt _
    exact (lower.trans_le (Nat.mul_le_mul_right n (Nat.add_le_add_right leStamp 1))).trans_le (Nat.le_add_right _ _)

end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

private theorem exists_top (all : Fin n → Entry Val) (positive : 0 < n) :
    ∃ top, ∀ w, rank w (all w) ≤ rank top (all top) := by
  obtain ⟨top, _, highest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun w => rank w (all w)) ⟨⟨0, positive⟩, Finset.mem_univ _⟩
  exact ⟨top, fun w => highest w (Finset.mem_univ _)⟩

noncomputable def top (all : Fin n → Entry Val) (positive : 0 < n) : Fin n :=
  Classical.choose (exists_top all positive)

theorem top_max (all : Fin n → Entry Val) (positive : 0 < n) (w : Fin n) :
    rank w (all w) ≤ rank (top all positive) (all (top all positive)) :=
  Classical.choose_spec (exists_top all positive) w

noncomputable def prepare (all : Fin n → Entry Val) (p : Fin n) (value : Val) : Entry Val :=
  replaceEntry all p (top all (Nat.zero_lt_of_lt p.isLt)) value

theorem prepare_above_sample (all : Fin n → Entry Val) (p : Fin n) (value : Val) (w : Fin n) :
    VersionLT (version w (all w)) (version p (prepare all p value)) :=
  replacement_above_snapshot value (top_max all _) w

/-- The recorded stamp is proof data extracted from the snapshot action.
The keep branch and the strict growth branch are precisely its admissible cases. -/
def GoodStamp (all : Fin n → Entry Val) (p : Fin n) (stamp : Nat) : Prop :=
  let winner := top all (Nat.zero_lt_of_lt p.isLt)
  if p = winner then stamp = (all winner).stamp else (all winner).stamp < stamp

def prepareWith (all : Fin n → Entry Val) (p : Fin n) (value : Val) (stamp : Nat) : Entry Val :=
  ⟨stamp, (all p).published + 1, value⟩

theorem canonical_good (all : Fin n → Entry Val) (p : Fin n) :
    GoodStamp all p (stampFrom all p (top all (Nat.zero_lt_of_lt p.isLt))) := by
  unfold GoodStamp stampFrom
  split <;> simp_all

theorem prepareWith_above_sample {all : Fin n → Entry Val} {p : Fin n} {stamp : Nat}
    (good : GoodStamp all p stamp) (value : Val) (w : Fin n) :
    VersionLT (version w (all w)) (version p (prepareWith all p value stamp)) := by
  let winner := top all (Nat.zero_lt_of_lt p.isLt)
  have greatest := top_max all (Nat.zero_lt_of_lt p.isLt)
  by_cases own : p = winner
  · have stampEq : stamp = (all winner).stamp := by simpa [GoodStamp, winner, own] using good
    have same : prepareWith all p value stamp = replaceEntry all p winner value := by
      simp [prepareWith, replaceEntry, stampFrom, own, stampEq]
    rw [same]
    exact replacement_above_snapshot value greatest w
  · have larger : (all winner).stamp < stamp := by simpa [GoodStamp, winner, own] using good
    have dominates := top_stamp (p := w) greatest
    have above : ((all w).stamp + 1) * n ≤ stamp * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_of_lt (dominates.trans_lt larger))
    have lower : rank w (all w) < ((all w).stamp + 1) * n := by
      unfold rank
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left w.isLt _
    exact Or.inl ((lower.trans_le above).trans_le (Nat.le_add_right _ _))

noncomputable def observed (all : Fin n → Entry Val) (initial : Val) : Val :=
  if positive : 0 < n then (all (top all positive)).value else initial

abbrev Port (writers readers : Nat) := Sum (Fin writers) (Fin readers)

inductive WriterPhase (Val : Type) where
  | idle
  | survey (value : Val)
  | commit (entry : Entry Val)
  | ready

inductive ReaderPhase (Val : Type) where
  | idle
  | survey
  | ready (value : Val)

structure State (writers readers : Nat) (Val : Type) where
  initial : Val
  slots : Fin writers → Entry Val
  writer : Fin writers → WriterPhase Val
  reader : Fin readers → ReaderPhase Val
  serial : Port writers readers → Nat

def State.start (initial : Val) : State writers readers Val :=
  ⟨initial, fun _ => ⟨0, 0, initial⟩, fun _ => .idle, fun _ => .idle, fun _ => 0⟩

def State.key (s : State writers readers Val) (port : Port writers readers) : Key :=
  ⟨(match port with | .inl p => p.val | .inr p => writers + p.val), s.serial port⟩

inductive Action (Val : Type) (writers : Nat) where
  | external (e : Event (Input Val) (Output Val))
  | snapshot
  | writeSnapshot (stamp : Nat)
  | update (writer : Fin writers)

/-- Snapshot and single-slot update are separate atomic primitive
operations. A writer retains only the prepared record between them. -/
inductive Step {writers readers : Nat} {Val : Type} (port : Port writers readers) :
    State writers readers Val → Action Val writers → State writers readers Val → Prop where
  | invokeWrite {s p value} (owner : port = .inl p) (idle : s.writer p = .idle) :
    Step port s (.external (.invoke (s.key port) (.write value)))
      {s with writer := Function.update s.writer p (.survey value)}
  | surveyWrite {s p value stamp} (owner : port = .inl p) (pending : s.writer p = .survey value)
      (chosen : GoodStamp s.slots p stamp) :
    Step port s (.writeSnapshot stamp)
      {s with writer := Function.update s.writer p (.commit (prepareWith s.slots p value stamp))}
  | publish {s p entry} (owner : port = .inl p) (pending : s.writer p = .commit entry) :
    Step port s (.update p)
      {s with slots := Function.update s.slots p entry
              writer := Function.update s.writer p .ready}
  | replyWrite {s p} (owner : port = .inl p) (pending : s.writer p = .ready) :
    Step port s (.external (.respond (s.key port) .ack))
      {s with writer := Function.update s.writer p .idle
              serial := Function.update s.serial port (s.serial port + 1)}
  | invokeRead {s p} (owner : port = .inr p) (idle : s.reader p = .idle) :
    Step port s (.external (.invoke (s.key port) .read))
      {s with reader := Function.update s.reader p .survey}
  | surveyRead {s p} (owner : port = .inr p) (pending : s.reader p = .survey) :
    Step port s .snapshot
      {s with reader := Function.update s.reader p (.ready (observed s.slots s.initial))}
  | replyRead {s p value} (owner : port = .inr p) (pending : s.reader p = .ready value) :
    Step port s (.external (.respond (s.key port) (.value value)))
      {s with reader := Function.update s.reader p .idle
              serial := Function.update s.serial port (s.serial port + 1)}

theorem Step.snapshot_reads_only {s t : State writers readers Val} {port}
    (step : Step port s .snapshot t) : t.slots = s.slots := by
  cases step; rfl

theorem Step.update_owns_slot {s t : State writers readers Val} {port p}
    (step : Step port s (.update p) t) :
    port = .inl p ∧ ∃ entry, t.slots = Function.update s.slots p entry := by
  cases step with
  | publish owner pending => exact ⟨owner, _, rfl⟩

/-- A cached write is ahead of the writer's current slot. The invariant
uses that other writers cannot update this slot. -/
def State.prepared (s : State writers readers Val) : Prop :=
  ∀ p entry, s.writer p = .commit entry → VersionLT (version p (s.slots p)) (version p entry)

theorem initial_prepared (value : Val) : (State.start (writers := writers) (readers := readers) value).prepared := by
  intro p entry pending
  cases pending

theorem Step.prepared {s t : State writers readers Val} {port action}
    (step : Step port s action t) (valid : s.prepared) : t.prepared := by
  intro p entry pending
  cases step with
  | invokeWrite owner idle =>
    rename_i actor value
    by_cases same : p = actor
    · subst p
      simp at pending
    · exact valid p entry (by simpa [same] using pending)
  | surveyWrite owner phase chosen =>
    rename_i actor value stamp
    by_cases same : p = actor
    · subst p
      simp only [Function.update_self, WriterPhase.commit.injEq] at pending
      subst entry
      exact prepareWith_above_sample chosen _ actor
    · exact valid p entry (by simpa [same] using pending)
  | publish owner phase =>
    rename_i actor nextEntry
    by_cases same : p = actor
    · subst p
      simp at pending
    · simpa [same] using valid p entry (by simpa [same] using pending)
  | replyWrite owner phase =>
    rename_i actor
    by_cases same : p = actor
    · subst p
      simp at pending
    · exact valid p entry (by simpa [same] using pending)
  | invokeRead | surveyRead | replyRead => exact valid p entry pending

theorem Step.update_increases {s t : State writers readers Val} {port p}
    (step : Step port s (.update p) t) (valid : s.prepared) :
    VersionLT (version p (s.slots p)) (version p (t.slots p)) := by
  cases step with
  | publish owner phase => simpa using valid p _ phase

def VersionLE (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem VersionLE.refl (a : Nat × Nat) : VersionLE a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem VersionLE.trans {a b c} (left : VersionLE a b) (right : VersionLE b c) :
    VersionLE a c := by unfold VersionLE at *; omega

theorem VersionLE.trans_lt {a b c} (left : VersionLE a b) (right : VersionLT b c) :
    VersionLT a c := by unfold VersionLE VersionLT at *; omega

theorem VersionLT.le {a b} (order : VersionLT a b) : VersionLE a b := by
  unfold VersionLT VersionLE at *
  omega

theorem Step.slot_nondecreasing {s t : State writers readers Val} {port action}
    (step : Step port s action t) (valid : s.prepared) (p : Fin writers) :
    VersionLE (version p (s.slots p)) (version p (t.slots p)) := by
  cases step with
  | publish owner phase =>
    rename_i actor entry
    by_cases same : p = actor
    · subst p
      simpa using (valid actor entry phase).le
    · simp [same, VersionLE.refl]
  | invokeWrite | surveyWrite | replyWrite | invokeRead | surveyRead | replyRead =>
    exact VersionLE.refl _

abbrev Label (writers readers : Nat) (Val : Type) := Port writers readers × Action Val writers

inductive Run {writers readers : Nat} {Val : Type} :
    State writers readers Val → List (Label writers readers Val) → State writers readers Val → Prop where
  | nil (s) : Run s [] s
  | cons (step : Step actor s action mid) (tail : Run mid rest t) :
    Run s ((actor, action) :: rest) t

theorem Run.prepared {s t : State writers readers Val} {word}
    (run : Run s word t) (valid : s.prepared) : t.prepared := by
  induction run with
  | nil => exact valid
  | cons step tail ih => exact ih (step.prepared valid)

theorem Run.slot_nondecreasing {s t : State writers readers Val} {word}
    (run : Run s word t) (valid : s.prepared) (p : Fin writers) :
    VersionLE (version p (s.slots p)) (version p (t.slots p)) := by
  induction run with
  | nil => exact VersionLE.refl _
  | cons step tail ih => exact (step.slot_nondecreasing valid p).trans (ih (step.prepared valid))

/-- Capturing a snapshot after a baseline produces a new entry ahead of
every baseline slot. Later steps can carry that entry until publication. -/
def State.preparedAfter (s : State writers readers Val) (baseline : Fin writers → Entry Val) (p : Fin writers) : Prop :=
  ∀ candidate, s.writer p = .commit candidate →
    ∀ q, VersionLT (version q (baseline q)) (version p candidate)

theorem Step.preparedAfter {s t : State writers readers Val} {port action}
    (step : Step port s action t) {baseline : Fin writers → Entry Val} {p : Fin writers}
    (past : ∀ q, VersionLE (version q (baseline q)) (version q (s.slots q)))
    (valid : s.preparedAfter baseline p) : t.preparedAfter baseline p := by
  intro entry pending q
  cases step with
  | invokeWrite owner idle =>
    rename_i actor value
    by_cases same : p = actor
    · subst p
      simp at pending
    · exact valid entry (by simpa [same] using pending) q
  | surveyWrite owner phase chosen =>
    rename_i actor value stamp
    by_cases same : p = actor
    · subst p
      simp only [Function.update_self, WriterPhase.commit.injEq] at pending
      subst entry
      exact (past q).trans_lt (prepareWith_above_sample chosen value q)
    · exact valid entry (by simpa [same] using pending) q
  | publish owner phase =>
    rename_i actor candidate
    by_cases same : p = actor
    · subst p
      simp at pending
    · exact valid entry (by simpa [same] using pending) q
  | replyWrite owner phase =>
    rename_i actor
    by_cases same : p = actor
    · subst p
      simp at pending
    · exact valid entry (by simpa [same] using pending) q
  | invokeRead | surveyRead | replyRead => exact valid entry pending q

theorem Run.preparedAfter {s t : State writers readers Val} {word}
    (run : Run s word t) (valid : s.prepared) {baseline : Fin writers → Entry Val}
    {p : Fin writers} (past : ∀ q, VersionLE (version q (baseline q)) (version q (s.slots q)))
    (candidate : s.preparedAfter baseline p) : t.preparedAfter baseline p := by
  induction run with
  | nil => exact candidate
  | cons step tail ih =>
    exact ih (step.prepared valid)
      (fun q => (past q).trans (step.slot_nondecreasing valid q)) (step.preparedAfter past candidate)


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

theorem top_version (slots : Fin n → Entry Val) (positive : 0 < n) (w : Fin n) :
    VersionLE (version w (slots w)) (version (top slots positive) (slots (top slots positive))) := by
  have maxRank := top_max slots positive w
  by_cases equal : rank w (slots w) = rank (top slots positive) (slots (top slots positive))
  · have same := rank_tie equal
    rw [same]
    exact VersionLE.refl _
  · exact Or.inl (Nat.lt_of_le_of_ne maxRank equal)

/-- The actual atomic read-snapshot has a source whose version exceeds
or matches every slot from before that read began. -/
theorem Run.survey_source_ge_baseline {s before after : State writers readers Val} {word port}
    (valid : s.prepared) (prior : Run s word before)
    (sample : Step port before .snapshot after)
    {p : Fin readers} (owner : port = .inr p) (positive : 0 < writers) :
    ∃ w, after.reader p = .ready (before.slots w).value ∧
      after.slots = before.slots ∧
      ∀ q, VersionLE (version q (s.slots q)) (version w (before.slots w)) := by
  cases sample with
  | surveyRead actor phase =>
    rw [actor] at owner
    have same := Sum.inr.inj owner
    subst p
    refine ⟨top before.slots positive, ?_, rfl, fun q => ?_⟩
    · simp [observed, positive]
    · exact (prior.slot_nondecreasing valid q).trans (top_version _ _ _)

/-- A publication is strictly above all versions present at the matching
invocation, even if other writers publish between its scan and update. -/
theorem Run.publication_above_baseline {s afterInvoke before after : State writers readers Val}
    {word p aKey value} (valid : s.prepared)
    (invoked : Step (.inl p) s (.external (.invoke aKey (.write value))) afterInvoke)
    (inside : Run afterInvoke word before) (publish : Step (.inl p) before (.update p) after) :
    ∀ q, VersionLT (version q (s.slots q)) (version p (after.slots p)) := by
  have starts : afterInvoke.preparedAfter s.slots p := by
    intro candidate pending
    cases invoked with
    | invokeWrite actor idle =>
      have same := Sum.inl.inj actor
      subst p
      simp at pending
  have unchanged : ∀ q, VersionLE (version q (s.slots q)) (version q (afterInvoke.slots q)) :=
    fun q => invoked.slot_nondecreasing valid q
  have stays := inside.preparedAfter (invoked.prepared valid) unchanged starts
  cases publish with
  | publish _ current =>
    intro q
    simpa using stays _ current q


end DistributedAlgorithms.SharedMemory.SnapshotRegister
