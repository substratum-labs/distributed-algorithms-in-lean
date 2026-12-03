import DistributedAlgorithms.SharedMemory.SnapshotRegister.CoreProgress
import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Correctness

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

theorem Step.slot_unchanged {s t : State writers readers Val} {port action}
    (step : Step port s action t) (p : Fin writers) (notPublication : action ≠ .update p) :
    t.slots p = s.slots p := by
  cases step with
  | publish owner pending =>
    rename_i actor entry
    have distinct : p ≠ actor := by
      intro same
      subst p
      exact notPublication rfl
    simp [distinct]
  | invokeWrite | surveyWrite | replyWrite | invokeRead | surveyRead | replyRead => rfl

/-- Every slot record is the original record or the exact record after a
physical publication by that slot's owner. -/
theorem Run.slot_origin {s t : State writers readers Val} {word}
    (run : Run s word t) (p : Fin writers) :
    t.slots p = s.slots p ∨
      ∃ front suffix before after,
        word = front ++ (.inl p, .update p) :: suffix ∧
        Run s front before ∧ Step (.inl p) before (.update p) after ∧
        Run after suffix t ∧ t.slots p = after.slots p := by
  induction run with
  | nil => exact Or.inl rfl
  | @cons port s action mid rest t step tail ih =>
    rcases ih with earlier | ⟨front, suffix, before, after, split, init, published, endRun, value⟩
    · by_cases writes : action = .update p
      · subst action
        have actor := step.update_owns_slot.1
        subst port
        exact Or.inr ⟨[], rest, s, mid, rfl, .nil s, step, tail, earlier⟩
      · exact Or.inl (earlier.trans (step.slot_unchanged p writes))
    · exact Or.inr ⟨(port, action) :: front, suffix, before, after,
        congrArg ((port, action) :: ·) split, .cons step init, published, endRun, value⟩

theorem Run.initial_eq {s t : State writers readers Val} {word}
    (run : Run s word t) : t.initial = s.initial := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    exact ih.trans (by cases step <;> rfl)

/-- A reader captures either the initial register value or a value from an
actual prior publication. The latter identifies the entire immutable record. -/
theorem Run.read_source {s t after : State writers readers Val} {word p}
    (run : Run s word t) (step : Step (.inr p) t .snapshot after)
    (initialSlot : ∀ q, s.slots q = ⟨0, 0, s.initial⟩) :
    after.reader p = .ready s.initial ∨
      ∃ w front suffix before published,
        word = front ++ (.inl w, .update w) :: suffix ∧
        Run s front before ∧ Step (.inl w) before (.update w) published ∧
        Run published suffix t ∧
        t.slots w = published.slots w ∧ after.reader p = .ready (published.slots w).value ∧
        ∀ q, VersionLE (version q (t.slots q)) (version w (published.slots w)) := by
  cases step with
  | surveyRead owner pending =>
    have same := Sum.inr.inj owner
    subst p
    simp only [Function.update_self]
    by_cases positive : 0 < writers
    · let w := top t.slots positive
      change ReaderPhase.ready (observed t.slots t.initial) = .ready s.initial ∨ _
      rcases run.slot_origin w with first | ⟨front, suffix, before, published, split, init, update, rest, entry⟩
      · exact Or.inl (by simp [observed, positive, ← show w = top t.slots positive from rfl, first, initialSlot])
      · exact Or.inr ⟨w, front, suffix, before, published, split, init, update, rest, entry,
          by simp [observed, positive, ← show w = top t.slots positive from rfl, entry],
          fun q => by rw [← entry]; exact top_version _ _ _⟩
    · exact Or.inl (by simp [observed, positive, run.initial_eq])

/-- The value associated with an in-flight write before publication. -/
def WriterPhase.payload : WriterPhase Val → Option Val
  | .survey value => some value
  | .commit entry => some entry.value
  | .idle | .ready => none

private theorem Step.payload_origin {s t : State writers readers Val} {actor action}
    (step : Step actor s action t) (p : Fin writers)
    (noNew : actor = .inl p → action.isInvocation = false) {value : Val}
    (payload : (t.writer p).payload = some value) : (s.writer p).payload = some value := by
  cases step with
  | invokeWrite owner idle =>
    rename_i w input
    by_cases same : p = w
    · subst w
      have := noNew owner
      simp [Action.isInvocation] at this
    · simpa [same] using payload
  | surveyWrite owner pending _ =>
    rename_i w input stamp valid
    by_cases same : p = w
    · subst w
      simpa [WriterPhase.payload, prepareWith, pending] using payload
    · simpa [same] using payload
  | publish owner pending =>
    rename_i w entry
    by_cases same : p = w
    · subst w
      simp [WriterPhase.payload] at payload
    · simpa [same] using payload
  | replyWrite owner pending =>
    rename_i w
    by_cases same : p = w
    · subst w
      simp [WriterPhase.payload] at payload
    · simpa [same] using payload
  | invokeRead | surveyRead | replyRead => exact payload

private theorem Run.payload_origin {s t : State writers readers Val} {word}
    (run : Run s word t) (p : Fin writers)
    (noNew : ∀ label ∈ word, label.1 = .inl p → label.2.isInvocation = false)
    {value : Val} (payload : (t.writer p).payload = some value) :
    (s.writer p).payload = some value := by
  induction run with
  | nil => exact payload
  | cons step _ ih =>
    exact step.payload_origin p (noNew _ List.mem_cons_self)
      (ih (fun label member => noNew label (List.mem_cons_of_mem _ member)) payload)

/-- The owned slot receives the argument of the original write call, even
when other ports take steps between the invocation and its publication. -/
theorem Run.publication_value {s first before after : State writers readers Val}
    {word p key value} (invoked : Step (.inl p) s (.external (.invoke key (.write value))) first)
    (body : Run first word before)
    (noNew : ∀ label ∈ word, label.1 = .inl p → label.2.isInvocation = false)
    (published : Step (.inl p) before (.update p) after) :
    (after.slots p).value = value := by
  cases published with
  | publish _ phase =>
    have original := body.payload_origin p noNew (by rw [phase]; rfl)
    cases invoked with
    | invokeWrite owner idle =>
      have same := Sum.inl.inj owner
      subst_vars
      simpa [WriterPhase.payload, eq_comm] using original


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

local instance (a b : Nat × Nat) : Decidable (VersionLE a b) := by
  unfold VersionLE
  infer_instance

/-- Initial slots are copies of the same abstract initial value. Their
distinct raw ranks collapse to the single initial tag in the register proof. -/
def normalizeVersion (writers : Nat) (raw : Nat × Nat) : Nat × Nat :=
  if VersionLE raw (writers - 1, 0) then (0, 0) else (raw.1 + 1, raw.2)

theorem normalizeVersion_mono {writers : Nat} {a b : Nat × Nat} (order : VersionLE a b) :
    VersionLE (normalizeVersion writers a) (normalizeVersion writers b) := by
  unfold normalizeVersion
  split
  · split <;> (unfold VersionLE; omega)
  · split
    · next above below => exact (above (order.trans below)).elim
    · unfold VersionLE at *
      omega

theorem normalizeVersion_strict {writers : Nat} {a b : Nat × Nat} (order : VersionLT a b)
    (real : VersionLT (writers - 1, 0) b) :
    VersionLT (normalizeVersion writers a) (normalizeVersion writers b) := by
  have above : ¬ VersionLE b (writers - 1, 0) := by
    unfold VersionLE VersionLT at *
    omega
  unfold normalizeVersion
  rw [ite_eq_right above]
  split <;> (unfold VersionLT at *; omega)

theorem normalizeVersion_injective_on_publications {writers : Nat} {a b : Nat × Nat}
    (first : VersionLT (writers - 1, 0) a) (second : VersionLT (writers - 1, 0) b)
    (eq : normalizeVersion writers a = normalizeVersion writers b) : a = b := by
  have aboveA : ¬ VersionLE a (writers - 1, 0) := by
    unfold VersionLE VersionLT at *
    omega
  have aboveB : ¬ VersionLE b (writers - 1, 0) := by
    unfold VersionLE VersionLT at *
    omega
  simp only [normalizeVersion, ite_eq_right aboveA, ite_eq_right aboveB, Prod.mk.injEq,
    Nat.add_right_cancel_iff] at eq
  exact Prod.ext eq.1 eq.2

@[simp] theorem initial_version {writers readers : Nat} {p : Fin writers} (initial : Val) :
    version p ((State.start (readers := readers) initial).slots p) = (p.val, 0) := by
  simp [version, rank, State.start]

theorem normalizeVersion_initial (p : Fin writers) :
    normalizeVersion writers (p.val, 0) = (0, 0) := by
  have enough : p.val ≤ writers - 1 := by have := p.isLt; omega
  have order : VersionLE (p.val, 0) (writers - 1, 0) := by
    unfold VersionLE
    omega
  simp [normalizeVersion, order]

/-- Any actual publication in an initialized run has a version above
every initial slot. This holds even when the visible stamp is reused. -/
theorem Run.publication_real {initial : Val} {before after : State writers readers Val}
    {word p} (run : Run (State.start initial) word before)
    (published : Step (.inl p) before (.update p) after) :
    VersionLT (writers - 1, 0) (version p (after.slots p)) := by
  let baseline := State.start (writers := writers) (readers := readers) initial
  have cached : baseline.preparedAfter baseline.slots p := by
    intro entry phase
    cases phase
  have retained := run.preparedAfter (initial_prepared initial) (fun q => VersionLE.refl _) cached
  let last : Fin writers := ⟨writers - 1, by have := p.isLt; omega⟩
  cases published with
  | publish _ phase =>
    have bound := retained _ phase last
    simpa only [initial_version, Function.update_self, last] using bound

theorem normalizeVersion_publication_pos {writers : Nat} {v : Nat × Nat}
    (real : VersionLT (writers - 1, 0) v) :
    0 < (normalizeVersion writers v).1 := by
  have above : ¬ VersionLE v (writers - 1, 0) := by
    unfold VersionLE VersionLT at *
    omega
  simp [normalizeVersion, above]

/-- Two different publication events have different versions. Different
writers are separated by their rank residues. At one writer, a later
publication strictly increases its slot's lexicographic version. -/
theorem Run.separate_publications {a b c d : State writers readers Val} {word p q}
    (initiallyPrepared : a.prepared)
    (earlier : Step (.inl p) a (.update p) b)
    (between : Run b word c) (later : Step (.inl q) c (.update q) d) :
    version p (b.slots p) ≠ version q (d.slots q) := by
  intro sameVersion
  have sameRank : rank p (b.slots p) = rank q (d.slots q) :=
    congrArg Prod.fst sameVersion
  have owner := rank_tie sameRank
  subst q
  have initialB := earlier.prepared initiallyPrepared
  have grew := (between.slot_nondecreasing initialB p).trans_lt
    (later.update_increases (between.prepared initialB))
  rw [sameVersion] at grew
  unfold VersionLT at grew
  omega


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

def slotRecord (p : Fin writers) (entry : Entry Val) : VitanyiAwerbuch.Record Val :=
  let key := normalizeVersion writers (version p entry)
  ⟨key.1, key.2, entry.value⟩

noncomputable def State.currentRecord (s : State writers readers Val) : VitanyiAwerbuch.Record Val :=
  if positive : 0 < writers then
    let p := top s.slots positive
    slotRecord p (s.slots p)
  else .phantom s.initial

theorem State.currentRecord_value (s : State writers readers Val) :
    s.currentRecord.value = observed s.slots s.initial := by
  by_cases positive : 0 < writers <;>
    simp [State.currentRecord, observed, positive, slotRecord, VitanyiAwerbuch.Record.phantom]

theorem slotRecord_atMost_of_versionLE {p q : Fin writers} {left right : Entry Val}
    (le : VersionLE (version p left) (version q right)) :
    (slotRecord p left).atMost (slotRecord q right) :=
  normalizeVersion_mono le

theorem slotRecord_before_of_versionLT {p q : Fin writers} {left right : Entry Val}
    (lt : VersionLT (version p left) (version q right))
    (real : VersionLT (writers - 1, 0) (version q right)) :
    (slotRecord p left).before (slotRecord q right) :=
  normalizeVersion_strict lt real

theorem State.slotRecord_atMost_current (s : State writers readers Val) (p : Fin writers) :
    (slotRecord p (s.slots p)).atMost s.currentRecord := by
  have positive := Nat.zero_lt_of_lt p.isLt
  rw [State.currentRecord, dite_eq_left positive]
  exact slotRecord_atMost_of_versionLE (top_version s.slots positive p)

theorem Run.currentRecord_nondecreasing {s t : State writers readers Val} {word}
    (run : Run s word t) (valid : s.prepared) : s.currentRecord.atMost t.currentRecord := by
  by_cases positive : 0 < writers
  · rw [State.currentRecord, dite_eq_left positive]
    exact VitanyiAwerbuch.Record.atMost_trans
      (slotRecord_atMost_of_versionLE (run.slot_nondecreasing valid _))
      (t.slotRecord_atMost_current _)
  · simp [State.currentRecord, positive, VitanyiAwerbuch.Record.atMost, VitanyiAwerbuch.Record.phantom]

theorem Run.currentRecord_source {t : State writers readers Val} {word initial}
    (run : Run (State.start initial) word t) :
    t.currentRecord = .phantom initial ∨
      ∃ p front back before after,
        word = front ++ (.inl p, .update p) :: back ∧
        Run (State.start initial) front before ∧ Step (.inl p) before (.update p) after ∧
        Run after back t ∧ t.currentRecord = slotRecord p (after.slots p) := by
  by_cases positive : 0 < writers
  · let p := top t.slots positive
    rw [State.currentRecord, dite_eq_left positive]
    rcases run.slot_origin p with init | ⟨front, back, before, after, split, prior, access, later, source⟩
    · apply Or.inl
      change slotRecord p (t.slots p) = _
      rw [init]
      unfold slotRecord
      rw [initial_version, normalizeVersion_initial]
      rfl
    · exact Or.inr ⟨p, front, back, before, after, split, prior, access, later,
        congrArg (slotRecord p) source⟩
  · exact Or.inl (by simp [State.currentRecord, positive, run.initial_eq, State.start])


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

/-- Between any two states bracketing the drop to the reply-ready phase,
the port executes its final primitive. The split remembers the exact step. -/
theorem Run.last_primitive {s t : State writers readers Val} {word}
    (run : Run s word t) (p : Port writers readers)
    (noVisible : ∀ label ∈ word, label.1 = p → label.2.event = none)
    (beforeReady : 1 < s.instructions p) (ready : t.instructions p = 1) :
    ∃ front back previous next action,
      word = front ++ (p, action) :: back ∧
      Run s front previous ∧ Step p previous action next ∧ Run next back t ∧
      previous.instructions p = 2 ∧ next.instructions p = 1 ∧
      action.event = none ∧ (∀ label ∈ back, label.1 ≠ p) := by
  have noOwnAfterReady {s t : State writers readers Val} {word} (tail : Run s word t)
      (idleOthers : ∀ label ∈ word, label.1 = p → label.2.event = none)
      (startReady : s.instructions p = 1) :
      ∀ label ∈ word, label.1 ≠ p := by
    induction tail with
    | nil => simp
    | @cons q a0 action a1 rest endState step tail ih =>
      have notOwn : q ≠ p := by
        intro owned
        subst q
        have hidden := idleOthers _ List.mem_cons_self rfl
        obtain ⟨positive, _, spent⟩ := step.internal_credit hidden
        omega
      intro label member
      rcases List.mem_cons.mp member with first | later
      · subst label
        exact notOwn
      · exact ih (fun lbl present => idleOthers lbl (List.mem_cons_of_mem _ present))
          ((step.other_local (Ne.symm notOwn)).1.trans startReady) _ later
  induction run with
  | nil => omega
  | @cons actor s action mid tail t step rest ih =>
    have tailHidden (label) (member : label ∈ tail) :=
      noVisible label (List.mem_cons_of_mem _ member)
    by_cases own : actor = p
    · subst actor
      have hidden := noVisible _ List.mem_cons_self rfl
      obtain ⟨positive, _, spent⟩ := step.internal_credit hidden
      by_cases atReady : mid.instructions p = 1
      · exact ⟨[], tail, s, mid, action, rfl, .nil s, step, rest, by omega,
          atReady, hidden, noOwnAfterReady rest tailHidden atReady⟩
      · obtain ⟨front, back, previous, next, effect, eq, before, access, after,
            two, one, silent, noMore⟩ := ih tailHidden (by omega) ready
        exact ⟨(p, action) :: front, back, previous, next, effect,
          congrArg ((p, action) :: ·) eq, .cons step before, access, after, two, one, silent, noMore⟩
    · have remains := (step.other_local (Ne.symm own)).1
      obtain ⟨front, back, previous, next, effect, eq, before, access, after,
          two, one, silent, noMore⟩ := ih tailHidden (by omega) ready
      exact ⟨(actor, action) :: front, back, previous, next, effect,
        congrArg ((actor, action) :: ·) eq, .cons step before, access, after, two, one, silent, noMore⟩

theorem Step.writer_last {s t : State writers readers Val} {p action}
    (step : Step (.inl p) s action t) (two : s.instructions (.inl p) = 2) :
    action = .update p ∧ t.writer p = .ready := by
  cases step <;>
    simp_all [State.instructions, WriterPhase.instructions]

theorem Step.reader_last {s t : State writers readers Val} {p action}
    (step : Step (.inr p) s action t) (two : s.instructions (.inr p) = 2) :
    action = .snapshot ∧ t.reader p = .ready (observed s.slots s.initial) := by
  cases step <;>
    simp_all [State.instructions, ReaderPhase.instructions]

theorem Run.reader_untouched {s t : State writers readers Val} {word}
    (run : Run s word t) (p : Fin readers)
    (noOwn : ∀ label ∈ word, label.1 ≠ .inr p) : t.reader p = s.reader p := by
  induction run with
  | nil => rfl
  | @cons actor s action next word t step tail ih =>
    have other := noOwn _ List.mem_cons_self
    have unchanged : next.reader p = s.reader p := by
      cases step <;> subst_vars <;> simp_all [Function.update_of_ne, Ne.symm]
    exact (ih (fun label member => noOwn label (List.mem_cons_of_mem _ member))).trans unchanged


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

private theorem Step.invocation_instructions {s t : State writers readers Val} {port key input}
    (step : Step port s (.external (.invoke key input)) t) : 1 < t.instructions port := by
  cases step <;> subst_vars <;> simp [State.instructions, WriterPhase.instructions, ReaderPhase.instructions]

/-- The physical snapshot inside a matched read is the one whose result
the caller returns. Other ports may take steps between it and the reply. -/
theorem Run.read_effect {s first last t : State writers readers Val} {word p key output}
    (invoked : Step (.inr p) s (.external (.invoke key .read)) first)
    (body : Run first word last)
    (quiet : ∀ label ∈ word, label.1 = .inr p → label.2.event = none)
    (replied : Step (.inr p) last (.external (.respond key output)) t) :
    ∃ front back before after,
      word = front ++ (.inr p, .snapshot) :: back ∧
      Run first front before ∧ Step (.inr p) before .snapshot after ∧
      Run after back last ∧ output = .value (observed before.slots before.initial) := by
  obtain ⟨front, back, before, after, action, eq, prefixRun, access, suffixRun,
      two, _, _, noMore⟩ :=
    body.last_primitive (.inr p) quiet invoked.invocation_instructions replied.reply_credit.1
  obtain ⟨kind, snapshot⟩ := access.reader_last two
  subst action
  have responsePhase := (suffixRun.reader_untouched p noMore).trans snapshot
  refine ⟨front, back, before, after, eq, prefixRun, access, suffixRun, ?_⟩
  cases replied with
  | replyWrite owner _ => cases owner
  | replyRead owner phase =>
    have same := Sum.inr.inj owner
    subst_vars
    exact congrArg Output.value (ReaderPhase.ready.inj (phase.symm.trans responsePhase))

/-- The physical publication inside a matched write stores that
invocation's argument and strictly increases the invocation baseline. -/
theorem Run.write_effect {s first last t : State writers readers Val} {word p key value output}
    (valid : s.prepared)
    (invoked : Step (.inl p) s (.external (.invoke key (.write value))) first)
    (body : Run first word last)
    (quiet : ∀ label ∈ word, label.1 = .inl p → label.2.event = none)
    (replied : Step (.inl p) last (.external (.respond key output)) t) :
    ∃ front back before after,
      word = front ++ (.inl p, .update p) :: back ∧
      Run first front before ∧ Step (.inl p) before (.update p) after ∧
      Run after back last ∧ output = .ack ∧ (after.slots p).value = value ∧
      ∀ q, VersionLT (version q (s.slots q)) (version p (after.slots p)) := by
  obtain ⟨front, back, before, after, action, eq, prefixRun, access, suffixRun,
      two, _, _, _⟩ :=
    body.last_primitive (.inl p) quiet invoked.invocation_instructions replied.reply_credit.1
  have kind := (access.writer_last two).1
  subst action
  have noNew : ∀ label ∈ front, label.1 = .inl p → label.2.isInvocation = false := by
    intro label member owner
    have inBody : label ∈ word := by rw [eq]; exact List.mem_append_left _ member
    have hidden := quiet label inBody owner
    cases label with
    | mk actor action =>
      cases action <;> simp_all [Action.isInvocation, Action.event]
  have answer : output = .ack := by
    cases replied with
    | replyWrite => rfl
    | replyRead owner _ => cases owner
  exact ⟨front, back, before, after, eq, prefixRun, access, suffixRun, answer,
    prefixRun.publication_value invoked noNew access,
    prefixRun.publication_above_baseline valid invoked access⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

variable {writers readers : Nat} {Val : Type}

/-- Index-preserving correspondence between a filtered subsequence and the
original trace. -/
structure Projection {α β : Type} (f : α → Option β) (word : List α) where
  index : Fin (word.filterMap f).length → Fin word.length
  mono : ∀ {i j}, i < j → index i < index j
  event : ∀ j : Fin (word.filterMap f).length,
    f (word.get (index j)) = some ((word.filterMap f).get j)
  covers : ∀ (i : Fin word.length) (b : β), f (word.get i) = some b →
    ∃ j : Fin (word.filterMap f).length, index j = i

theorem Projection.lt_iff {α β : Type} {f : α → Option β} {word : List α}
    (proj : Projection f word) {i j : Fin (word.filterMap f).length} :
    proj.index i < proj.index j ↔ i < j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with lt | eq | gt
    · exact lt
    · subst eq
      have h' : (proj.index i).val < (proj.index i).val := h
      omega
    · have h1 : (proj.index i).val < (proj.index j).val := h
      have h2 : (proj.index j).val < (proj.index i).val := proj.mono gt
      omega
  · exact proj.mono

private def projection_of_eq {α β : Type} {f : α → Option β} {word : List α}
    {ys : List β} (eq : word.filterMap f = ys)
    (index : Fin ys.length → Fin word.length)
    (mono : ∀ {i j}, i < j → index i < index j)
    (event : ∀ j : Fin ys.length, f (word.get (index j)) = some (ys.get j))
    (covers : ∀ (i : Fin word.length) (b : β), f (word.get i) = some b →
      ∃ j : Fin ys.length, index j = i) :
    Projection f word := by
  subst eq
  exact ⟨index, mono, event, covers⟩

theorem projection_exists {α β : Type} (f : α → Option β) (word : List α) :
    Nonempty (Projection f word) := by
  induction word with
  | nil =>
    have eq : ([] : List α).filterMap f = [] := by simp
    exact ⟨projection_of_eq eq
      (fun j => Fin.elim0 j)
      (fun {i} => Fin.elim0 i)
      (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 i)⟩
  | cons a rest ih =>
    obtain ⟨tail⟩ := ih
    cases h : f a with
    | none =>
      have eq : (a :: rest).filterMap f = rest.filterMap f := by
        simp [List.filterMap, h]
      refine ⟨projection_of_eq eq
        (fun j => ⟨(tail.index j).val + 1, Nat.succ_lt_succ (tail.index j).isLt⟩)
        (fun {i j} lt => Nat.succ_lt_succ (tail.mono lt))
        (fun j => tail.event j)
        ?_⟩
      intro i b hi
      rcases i with ⟨i, isLt⟩
      cases i with
      | zero =>
        change f a = some b at hi
        rw [h] at hi
        cases hi
      | succ k =>
        obtain ⟨j, hj⟩ := tail.covers ⟨k, Nat.lt_of_succ_lt_succ isLt⟩ b hi
        exact ⟨j, Fin.ext (congrArg (· + 1) (congrArg Fin.val hj))⟩
    | some b =>
      have eq : (a :: rest).filterMap f = b :: rest.filterMap f := by
        simp [List.filterMap, h]
      let idx : Fin (b :: rest.filterMap f).length → Fin (a :: rest).length := fun j =>
        match j with
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨k + 1, hk⟩ => ⟨(tail.index ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
            Nat.succ_lt_succ (tail.index ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩
      refine ⟨projection_of_eq eq idx ?_ ?_ ?_⟩
      · intro i j lt
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        cases i with
        | zero =>
          cases j with
          | zero =>
            have h0 : (0 : Nat) < 0 := lt
            omega
          | succ j => exact Nat.zero_lt_succ _
        | succ i =>
          cases j with
          | zero =>
            have h0 : i + 1 < 0 := lt
            omega
          | succ j =>
            exact Nat.succ_lt_succ (tail.mono (Nat.lt_of_succ_lt_succ lt))
      · intro j
        rcases j with ⟨j, hj⟩
        cases j with
        | zero => exact h
        | succ k => exact tail.event ⟨k, Nat.lt_of_succ_lt_succ hj⟩
      · intro i b' hi
        rcases i with ⟨i, isLt⟩
        cases i with
        | zero => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        | succ k =>
          obtain ⟨j, hj⟩ := tail.covers ⟨k, Nat.lt_of_succ_lt_succ isLt⟩ b' hi
          exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
            Fin.ext (congrArg (· + 1) (congrArg Fin.val hj))⟩

abbrev Visible (word : List (Label writers readers Val)) :=
  Projection (fun label : Label writers readers Val => label.2.event) word

theorem Visible.emitted {word : List (Label writers readers Val)}
    (projection : Visible word) (j : Fin (observe word).length) :
    (word.get (projection.index j)).2 = .external ((observe word).get j) := by
  have found := projection.event j
  change (word.get (projection.index j)).2.event = some ((observe word).get j) at found
  cases kind : (word.get (projection.index j)).2 <;> simp_all [Action.event]

theorem Visible.cover {word : List (Label writers readers Val)}
    (projection : Visible word) {i : Fin word.length}
    {e : Event (Input Val) (Output Val)} (event : (word.get i).2 = .external e) :
    ∃ j : Fin (observe word).length, projection.index j = i ∧ (observe word).get j = e := by
  have found : (word.get i).2.event = some e := by rw [event]; rfl
  obtain ⟨j, same⟩ := projection.covers i e found
  have image := projection.event j
  rw [same, found] at image
  exact ⟨j, same, (Option.some.inj image).symm⟩

def portNumber : Port writers readers → Nat
  | .inl p => p.val
  | .inr p => writers + p.val

theorem portNumber_injective : Function.Injective (@portNumber writers readers) := by
  intro p q eq
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      apply congrArg Sum.inl
      exact Fin.ext eq
    | inr q =>
      simp only [portNumber] at eq
      have hp := p.isLt
      omega
  | inr p =>
    cases q with
    | inl q =>
      simp only [portNumber] at eq
      have hq := q.isLt
      omega
    | inr q =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [portNumber] at eq
      omega

private theorem key_process (s : State writers readers Val) (p : Port writers readers) :
    (s.key p).process = portNumber p := by
  cases p <;> rfl

/-- Between calls a port is at an even cursor. Its invocation advances
to the next odd cursor and its reply advances to the next even cursor. -/
def State.cursor (s : State writers readers Val) (p : Port writers readers) : Nat :=
  2 * s.serial p + if 0 < s.instructions p then 1 else 0

theorem State.cursor_start (initial : Val) (p : Port writers readers) :
    (State.start (writers := writers) (readers := readers) initial).cursor p = 0 := by
  cases p <;>
    simp [State.cursor, State.start, State.instructions, WriterPhase.instructions,
      ReaderPhase.instructions]

theorem Step.cursor_external {s t : State writers readers Val} {p e}
    (step : Step p s (.external e) t) :
    e.key.process = portNumber p ∧
      s.cursor p = 2 * e.key.id + (if e.isInvocation then 0 else 1) ∧
      t.cursor p = s.cursor p + 1 := by
  cases e with
  | invoke k input =>
    obtain ⟨idle, active, nextKey, same⟩ := step.invoke_credit
    have serial : t.serial p = s.serial p := congrArg Key.id (nextKey.trans same)
    subst k
    refine ⟨key_process s p, ?_, ?_⟩
    · simp [State.cursor, idle, Event.key, Event.isInvocation, State.key, serial]
    · simp [State.cursor, idle, active, serial]
  | respond k out =>
    obtain ⟨active, idle, same, serial⟩ := step.reply_credit
    subst k
    refine ⟨key_process s p, ?_, ?_⟩
    · simp [State.cursor, active, Event.key, Event.isInvocation, State.key]
    · simp [State.cursor, idle, active, serial]
      omega

theorem Step.cursor_preserved {s t : State writers readers Val} {p q a}
    (step : Step q s a t) (noEvent : q = p → a.event = none) :
    t.cursor p = s.cursor p := by
  by_cases own : q = p
  · subst q
    obtain ⟨still, serial, spends⟩ := step.internal_credit (noEvent rfl)
    have prior : 0 < s.instructions p := by omega
    simp [State.cursor, prior, still, serial]
  · obtain ⟨same, serial⟩ := step.other_local (Ne.symm own)
    simp only [State.cursor, same, serial]

/-- Physical positions retain the exact actor, action, and state. -/
structure Positions {s t : State writers readers Val}
    (word : List (Label writers readers Val)) where
  state : Nat → State writers readers Val
  first : state 0 = s
  last : state word.length = t
  step : ∀ i (within : i < word.length),
    Step (word[i]'within).1 (state i) (word[i]'within).2 (state (i + 1))

theorem Run.positions {s t : State writers readers Val} {word}
    (run : Run s word t) : Nonempty (Positions (s := s) (t := t) word) := by
  induction run with
  | nil s =>
    exact ⟨⟨fun _ => s, rfl, rfl, fun i within => (Nat.not_lt_zero i within).elim⟩⟩
  | @cons actor start action mid rest done move tail ih =>
    obtain ⟨later⟩ := ih
    let states : Nat → State writers readers Val
      | 0 => start
      | i + 1 => later.state i
    refine ⟨⟨states, rfl, later.last, ?_⟩⟩
    intro i within
    cases i with
    | zero =>
      change Step actor start action (later.state 0)
      rw [later.first]
      exact move
    | succ j =>
      exact later.step j (Nat.lt_of_succ_lt_succ within)

namespace Positions

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable (trace : Positions (s := s) (t := t) word)

private theorem run_length (lo length : Nat) (bounds : lo + length ≤ word.length) :
    ∃ labels, Run (trace.state lo) labels (trace.state (lo + length)) := by
  induction length generalizing lo with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨[], .nil _⟩
  | succ n ih =>
    have inside : lo < word.length := by omega
    obtain ⟨rest, run⟩ := ih (lo + 1) (by omega)
    have followed := Run.cons (trace.step lo inside) run
    have endpoint : lo + 1 + n = lo + (n + 1) := by omega
    rw [endpoint] at followed
    exact ⟨_, followed⟩

theorem segment (lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ word.length) :
    ∃ labels, Run (trace.state lo) labels (trace.state hi) := by
  have equal := Nat.add_sub_of_le ordered
  have run := trace.run_length lo (hi - lo) (by omega)
  simpa only [equal] using run

theorem cursor_progress (p : Port writers readers) (i : Nat) (within : i < word.length) :
    (trace.state i).cursor p ≤ (trace.state (i + 1)).cursor p ∧
      (trace.state (i + 1)).cursor p ≤ (trace.state i).cursor p + 1 := by
  have step := trace.step i within
  by_cases own : (word[i]'within).1 = p
  · cases seen : (word[i]'within).2.event with
    | none =>
      have same := step.cursor_preserved (p := p) (fun _ => seen)
      omega
    | some e =>
      have ext : (word[i]'within).2 = .external e := by
        cases h : (word[i]'within).2 <;> simp_all [Action.event]
      rw [own, ext] at step
      have advance := step.cursor_external
      omega
  · have same := step.cursor_preserved (fun eq => (own eq).elim)
    omega

theorem cursor_monotone (p : Port writers readers) {i j : Nat}
    (ordered : i ≤ j) (bounded : j ≤ word.length) :
    (trace.state i).cursor p ≤ (trace.state j).cursor p := by
  induction ordered with
  | refl => exact Nat.le_refl _
  | @step k earlier ih =>
    exact (ih (by omega)).trans (trace.cursor_progress p k (by omega)).1

private theorem step_at_crossing (p : Port writers readers) {lo hi cursor : Nat}
    (ordered : lo ≤ hi) (bounded : hi ≤ word.length)
    (lower : (trace.state lo).cursor p ≤ cursor)
    (upper : cursor < (trace.state hi).cursor p) :
    ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ (trace.state i.val).cursor p = cursor ∧
      (word.get i).1 = p ∧ ∃ e, (word.get i).2 = .external e := by
  have find_cross : ∀ {distance hi : Nat}, lo + distance = hi → hi ≤ word.length →
      cursor < (trace.state hi).cursor p →
      ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ (trace.state i.val).cursor p = cursor ∧
        (word.get i).1 = p ∧ ∃ e, (word.get i).2 = .external e := by
    intro distance
    induction distance with
    | zero =>
      intro hi between _ upper'
      have same : lo = hi := by omega
      subst hi
      simp only [Nat.add_zero] at upper'
      omega
    | succ d ih =>
      intro hi between bounded' upper'
      have last : lo + d + 1 = hi := by omega
      by_cases already : cursor < (trace.state (lo + d)).cursor p
      · obtain ⟨i, after, before, rest⟩ := ih rfl (by omega) already
        exact ⟨i, after, by omega, rest⟩
      · let i : Fin word.length := ⟨lo + d, by omega⟩
        have progress := trace.cursor_progress p i.val i.isLt
        have curr : (trace.state i.val).cursor p = cursor := by
          change (trace.state (lo + d)).cursor p = cursor
          rw [← last] at upper'
          change _ ∧ (trace.state (lo + d + 1)).cursor p ≤ (trace.state (lo + d)).cursor p + 1 at progress
          omega
        have step := trace.step i.val i.isLt
        change Step (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
        have increases : (trace.state i.val).cursor p < (trace.state (i.val + 1)).cursor p := by
          change (trace.state (lo + d)).cursor p < (trace.state (lo + d + 1)).cursor p
          rw [last]
          exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt already) upper'
        have own : (word.get i).1 = p := by
          by_contra! other
          exact (Nat.ne_of_lt increases) (step.cursor_preserved (fun eq => (other eq).elim)).symm
        have some : ∃ e, (word.get i).2 = .external e := by
          cases event : (word.get i).2 with
          | external e => exact ⟨e, rfl⟩
          | snapshot | writeSnapshot | update _ =>
            have same := step.cursor_preserved (p := p) (fun _ => by
              rw [event]
              rfl)
            exact ((Nat.ne_of_lt increases) same.symm).elim
        exact ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, curr, own, some⟩
  exact find_cross (Nat.add_sub_of_le ordered) bounded upper

theorem event_at (i : Fin word.length) {e : Event (Input Val) (Output Val)}
    (event : (word.get i).2 = .external e) :
    let p := (word.get i).1
    e.key.process = portNumber p ∧
      (trace.state i.val).cursor p = 2 * e.key.id + (if e.isInvocation then 0 else 1) ∧
      (trace.state (i.val + 1)).cursor p = (trace.state i.val).cursor p + 1 := by
  have step := trace.step i.val i.isLt
  change Step (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
  rw [event] at step
  exact step.cursor_external

include trace in
theorem external_unique {i j : Fin word.length} {ei ej : Event (Input Val) (Output Val)}
    (atI : (word.get i).2 = .external ei) (atJ : (word.get j).2 = .external ej)
    (sameKey : ei.key = ej.key) (sameKind : ei.isInvocation = ej.isInvocation) :
    i = j := by
  obtain ⟨iOwner, iCursor, iNext⟩ := trace.event_at i atI
  obtain ⟨jOwner, jCursor, jNext⟩ := trace.event_at j atJ
  have samePort : (word.get i).1 = (word.get j).1 :=
    portNumber_injective (iOwner.symm.trans ((congrArg Key.process sameKey).trans jOwner))
  rw [samePort] at iCursor iNext
  rcases lt_trichotomy i j with lt | eq | gt
  · have mono := trace.cursor_monotone (word.get j).1 (Nat.succ_le_of_lt lt) j.isLt.le
    change (trace.state (i.val + 1)).cursor (word.get j).1 ≤ _ at mono
    rw [sameKey, sameKind] at iCursor
    omega
  · exact eq
  · have mono := trace.cursor_monotone (word.get j).1 (Nat.succ_le_of_lt gt) i.isLt.le
    change (trace.state (j.val + 1)).cursor (word.get j).1 ≤ _ at mono
    rw [sameKey, sameKind] at iCursor
    omega

theorem cross_at_key (p : Port writers readers) {k : Key} (owner : k.process = portNumber p)
    {lo hi : Nat} (ordered : lo ≤ hi) (bounded : hi ≤ word.length) (isInvoke : Bool)
    (lower : (trace.state lo).cursor p ≤ 2 * k.id + (if isInvoke then 0 else 1))
    (upper : 2 * k.id + (if isInvoke then 0 else 1) < (trace.state hi).cursor p) :
    ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ (word.get i).1 = p ∧ ∃ e,
      (word.get i).2 = .external e ∧ e.key = k ∧ e.isInvocation = isInvoke := by
  obtain ⟨i, after, before, cursor, own, e, external⟩ :=
    trace.step_at_crossing p ordered bounded lower upper
  obtain ⟨actor, count, _⟩ := trace.event_at i external
  rw [own] at actor count
  have parity : e.isInvocation = isInvoke := by
    cases he : e.isInvocation <;> cases isInvoke <;> simp_all <;> omega
  have sameId : e.key.id = k.id := by rw [parity] at count; omega
  have sameKey : e.key = k := by
    have sameProcess := actor.trans owner.symm
    generalize h : e.key = old at sameProcess sameId ⊢
    cases old
    cases k
    cases sameId
    cases sameProcess
    rfl
  exact ⟨i, after, before, own, e, external, sameKey, parity⟩

private theorem visible_cursor (projection : Visible word) (j : Fin (observe word).length) :
    let p := (word.get (projection.index j)).1
    let e := (observe word).get j
    e.key.process = portNumber p ∧
      (trace.state (projection.index j).val).cursor p =
        2 * e.key.id + (if e.isInvocation then 0 else 1) ∧
      (trace.state ((projection.index j).val + 1)).cursor p =
        (trace.state (projection.index j).val).cursor p + 1 :=
  trace.event_at _ (projection.emitted j)

include trace in
private theorem visible_cursors_order (projection : Visible word) {i j : Fin (observe word).length}
    (earlier : i < j)
    (samePort : ((observe word).get i).key.process = ((observe word).get j).key.process) :
    let ei := (observe word).get i
    let ej := (observe word).get j
    2 * ei.key.id + (if ei.isInvocation then 0 else 1) <
      2 * ej.key.id + (if ej.isInvocation then 0 else 1) := by
  obtain ⟨iOwner, iCount, iStep⟩ := visible_cursor trace projection i
  obtain ⟨jOwner, jCount, _⟩ := visible_cursor trace projection j
  have p : (word.get (projection.index i)).1 = (word.get (projection.index j)).1 :=
    portNumber_injective (iOwner.symm.trans (samePort.trans jOwner))
  rw [p] at iCount iStep
  have before := projection.mono earlier
  have mono := trace.cursor_monotone (word.get (projection.index j)).1
    (Nat.succ_le_of_lt before) (projection.index j).isLt.le
  change (trace.state ((projection.index i).val + 1)).cursor (word.get (projection.index j)).1 ≤
    (trace.state (projection.index j).val).cursor (word.get (projection.index j)).1 at mono
  dsimp only
  omega

/-- Histories are well formed because each port advances its cursor once
per invocation and once per reply, with no other cursor changes. -/
theorem visible_wellFormed (projection : Visible word)
    (starts : ∀ p, (trace.state 0).cursor p = 0) :
    WellFormed (observe word) := by
  constructor
  · intro i j keys kind
    have samePort := congrArg Key.process keys
    rcases lt_trichotomy i j with early | same | late
    · have ordering := visible_cursors_order trace projection early samePort
      dsimp only at ordering
      rw [keys, kind] at ordering
      exact (Nat.lt_irrefl _ ordering).elim
    · exact same
    · have ordering := visible_cursors_order trace projection late samePort.symm
      dsimp only at ordering
      rw [keys, kind] at ordering
      exact (Nat.lt_irrefl _ ordering).elim
  · constructor
    · intro r response
      let rPos := projection.index r
      let p := (word.get rPos).1
      have evidence := visible_cursor trace projection r
      change _ = portNumber p ∧ (trace.state rPos.val).cursor p = _ ∧ _ at evidence
      simp only [response, Bool.false_eq_true, ite_false] at evidence
      obtain ⟨i, _, prior, _, e, atI, keyEq, isInv⟩ := trace.cross_at_key p evidence.1
        (Nat.zero_le _) rPos.isLt.le true
        (by simp only [ite_true, Nat.add_zero]; rw [starts]; omega)
        (by simp only [ite_true, Nat.add_zero]; rw [evidence.2.1]; exact Nat.lt_succ_self _)
      obtain ⟨j, image, emitted⟩ := projection.cover atI
      have before : j < r := projection.lt_iff.mp (by rw [image]; exact prior)
      exact ⟨j, before, by rw [emitted]; exact keyEq, by rw [emitted]; exact isInv⟩
    · intro i j ⟨earlier, firstInv, secondInv, samePort⟩
      let iPos := projection.index i
      let jPos := projection.index j
      let p := (word.get iPos).1
      obtain ⟨iOwner, iCount, iStep⟩ := visible_cursor trace projection i
      obtain ⟨jOwner, jCount, _⟩ := visible_cursor trace projection j
      have same : (word.get jPos).1 = p :=
        portNumber_injective (jOwner.symm.trans (samePort.symm.trans iOwner))
      change (trace.state jPos.val).cursor (word.get jPos).1 = _ at jCount
      simp only [same, secondInv, ite_true, Nat.add_zero] at jCount
      simp only [firstInv, ite_true, Nat.add_zero] at iCount
      change (trace.state (iPos.val + 1)).cursor p = (trace.state iPos.val).cursor p + 1 at iStep
      have serialOrder := visible_cursors_order trace projection earlier samePort
      dsimp only at serialOrder
      simp only [firstInv, secondInv, ite_true, Nat.add_zero] at serialOrder
      have physical : iPos.val + 1 ≤ jPos.val := Nat.succ_le_of_lt (projection.mono earlier)
      obtain ⟨r, afterI, beforeJ, _, e, atR, keyEq, responded⟩ :=
        trace.cross_at_key p iOwner physical jPos.isLt.le false
          (by simp only [Bool.false_eq_true, ite_false]; rw [iStep, iCount])
          (by simp only [Bool.false_eq_true, ite_false]; omega)
      obtain ⟨k, image, event⟩ := projection.cover atR
      have after : i < k := projection.lt_iff.mp (by rw [image]; exact Nat.lt_of_succ_le afterI)
      have before : k < j := projection.lt_iff.mp (by rw [image]; exact beforeJ)
      exact ⟨k, after, before, by rw [event]; exact keyEq, by rw [event]; exact responded⟩

include trace in
theorem visible_complete (projection : Visible word) (idle : ∀ p, t.instructions p = 0) :
    AllCompleted (observe word) := by
  intro i invoked
  let iPos := projection.index i
  let p := (word.get iPos).1
  obtain ⟨owner, count, next⟩ := visible_cursor trace projection i
  simp only [invoked, ite_true, Nat.add_zero] at count
  change (trace.state (iPos.val + 1)).cursor p = (trace.state iPos.val).cursor p + 1 at next
  have after : iPos.val + 1 ≤ word.length := iPos.isLt
  have monotone := trace.cursor_monotone p after (Nat.le_refl _)
  rw [next, count] at monotone
  have even : (trace.state word.length).cursor p = 2 * t.serial p := by
    rw [trace.last]
    simp [State.cursor, idle p]
  obtain ⟨r, _, _, _, e, atR, k, replied⟩ := trace.cross_at_key p owner after (Nat.le_refl _) false
    (by simp only [Bool.false_eq_true, ite_false]; rw [next, count])
    (by simp only [Bool.false_eq_true, ite_false]; omega)
  obtain ⟨j, _, event⟩ := projection.cover atR
  exact ⟨j, by rw [event]; exact k, by rw [event]; exact replied⟩

end Positions

/-- Occurrence-level span connecting a port's invocation and matching
response over the actual trace labels. -/
structure CallSpan {s t : State writers readers Val} {word : List (Label writers readers Val)}
    (trace : Positions (s := s) (t := t) word) (p : Port writers readers)
    (call : Key) (input : Input Val) (out : Output Val) where
  issued : Fin word.length
  answered : Fin word.length
  before : issued < answered
  invokeOwner : (word.get issued).1 = p
  replyOwner : (word.get answered).1 = p
  invokeAction : (word.get issued).2 = .external (.invoke call input)
  replyAction : (word.get answered).2 = .external (.respond call out)

namespace CallSpan

def invocationInstructions : Input Val → Nat
  | .write _ => 3
  | .read => 2

private theorem invoke_instructions {s t : State writers readers Val} {p k input}
    (step : Step p s (.external (.invoke k input)) t) :
    t.instructions p = invocationInstructions input := by
  cases step <;> subst_vars <;>
    simp [State.instructions, WriterPhase.instructions, ReaderPhase.instructions,
      invocationInstructions]

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := s) (t := t) word} {p call input out}
variable (span : CallSpan trace p call input out)

theorem invoke_step :
    Step p (trace.state span.issued.val) (.external (.invoke call input))
      (trace.state (span.issued.val + 1)) := by
  have step := trace.step span.issued.val span.issued.isLt
  change Step (word.get span.issued).1 _ (word.get span.issued).2 _ at step
  rw [span.invokeOwner, span.invokeAction] at step
  exact step

theorem reply_step :
    Step p (trace.state span.answered.val) (.external (.respond call out))
      (trace.state (span.answered.val + 1)) := by
  have step := trace.step span.answered.val span.answered.isLt
  change Step (word.get span.answered).1 _ (word.get span.answered).2 _ at step
  rw [span.replyOwner, span.replyAction] at step
  exact step

theorem invoke_key : call = (trace.state span.issued.val).key p :=
  span.invoke_step.invoke_credit.2.2.2

theorem reply_key : call = (trace.state span.answered.val).key p :=
  span.reply_step.reply_credit.2.2.1

theorem cursor_in_window (i : Nat) (later : span.issued.val + 1 ≤ i)
    (earlier : i ≤ span.answered.val) :
    (trace.state i).cursor p = 2 * call.id + 1 := by
  have left := trace.event_at span.issued span.invokeAction
  have right := trace.event_at span.answered span.replyAction
  simp only [span.invokeOwner, span.replyOwner, Event.key, Event.isInvocation,
    Bool.false_eq_true, ite_true, ite_false, Nat.add_zero] at left right
  have low := trace.cursor_monotone p later (earlier.trans span.answered.isLt.le)
  have high := trace.cursor_monotone p earlier span.answered.isLt.le
  omega

theorem key_in_window (i : Nat) (later : span.issued.val ≤ i)
    (earlier : i ≤ span.answered.val) :
    (trace.state i).key p = call := by
  rcases Nat.eq_or_lt_of_le later with rfl | strict
  · exact span.invoke_key.symm
  · have cur := span.cursor_in_window i (Nat.succ_le_of_lt strict) earlier
    have serialEq : (trace.state i).serial p = call.id := by
      unfold State.cursor at cur
      split at cur <;> omega
    have baseId : call.id = (trace.state span.issued.val).serial p :=
      congrArg Key.id span.invoke_key
    have ser : (trace.state i).serial p = (trace.state span.issued.val).serial p :=
      serialEq.trans baseId
    rw [span.invoke_key]
    simp [State.key, ser]

theorem isInternal (i : Fin word.length) (later : span.issued.val + 1 ≤ i.val)
    (earlier : i < span.answered) (own : (word.get i).1 = p) :
    (word.get i).2.event = none := by
  cases h : (word.get i).2 with
  | external e =>
    have realStep := trace.event_at i h
    rw [own] at realStep
    have curr := span.cursor_in_window i.val later earlier.le
    have next := span.cursor_in_window (i.val + 1) (by omega) (Nat.succ_le_of_lt earlier)
    omega
  | snapshot | writeSnapshot | update _ => rfl

theorem no_intervening_external (i : Fin word.length)
    (later : span.issued < i) (earlier : i < span.answered)
    (own : (word.get i).1 = p) (e : Event (Input Val) (Output Val)) :
    (word.get i).2 ≠ .external e := by
  intro eq
  have silent := span.isInternal i (Nat.succ_le_of_lt later) earlier own
  rw [eq] at silent
  cases silent

theorem no_intervening_same_process (i : Fin word.length)
    (later : span.issued < i) (earlier : i < span.answered)
    {e : Event (Input Val) (Output Val)} (atI : (word.get i).2 = .external e) :
    e.key.process ≠ portNumber p := by
  intro sameProc
  have own : (word.get i).1 = p :=
    portNumber_injective ((trace.event_at i atI).1.symm.trans sameProc)
  exact span.no_intervening_external i later earlier own e atI

theorem unique_issued {i : Fin word.length} {input' : Input Val}
    (atI : (word.get i).2 = .external (.invoke call input')) :
    i = span.issued ∧ input' = input := by
  have eq : i = span.issued :=
    trace.external_unique atI span.invokeAction rfl rfl
  subst eq
  have evEq : Event.invoke call input' = Event.invoke call input :=
    Action.external.inj (atI.symm.trans span.invokeAction)
  exact ⟨rfl, (Event.invoke.inj evEq).2⟩

theorem unique_answered {r : Fin word.length} {out' : Output Val}
    (atR : (word.get r).2 = .external (.respond call out')) :
    r = span.answered ∧ out' = out := by
  have eq : r = span.answered :=
    trace.external_unique atR span.replyAction rfl rfl
  subst eq
  have evEq : Event.respond call out' = Event.respond call out :=
    Action.external.inj (atR.symm.trans span.replyAction)
  exact ⟨rfl, (Event.respond.inj evEq).2⟩

theorem credit_step (i : Fin word.length) (later : span.issued.val + 1 ≤ i.val)
    (earlier : i < span.answered) :
    (trace.state (i.val + 1)).instructions p +
      (if (word.get i).1 = p then 1 else 0) = (trace.state i.val).instructions p := by
  have step := trace.step i.val i.isLt
  change Step (word.get i).1 _ (word.get i).2 _ at step
  by_cases own : (word.get i).1 = p
  · have silent := span.isInternal i later earlier own
    rw [own] at step
    simpa only [ite_eq_left own] using (step.internal_credit silent).2.2
  · rw [ite_eq_right own, Nat.add_zero]
    exact (step.other_local (Ne.symm own)).1

theorem input_credit :
    (trace.state (span.issued.val + 1)).instructions p = invocationInstructions input :=
  invoke_instructions span.invoke_step

theorem reply_credit : (trace.state span.answered.val).instructions p = 1 :=
  span.reply_step.reply_credit.1

/-- Every internal instruction of a completed call can be retrieved at
its own physical position. Other ports are allowed to interleave. -/
theorem find_instruction (remaining : Nat)
    (lower : (trace.state (span.issued.val + 1)).instructions p ≥ remaining)
    (upper : 1 < remaining) :
    ∃ i : Fin word.length, span.issued.val + 1 ≤ i.val ∧ i < span.answered ∧
      (word.get i).1 = p ∧ (trace.state i.val).instructions p = remaining := by
  let after := span.issued.val + 1
  have upperEnd : (trace.state span.answered.val).instructions p < remaining := by
    rw [span.reply_credit]; exact upper
  have crossing : ∀ {j : Nat}, after ≤ j → j ≤ span.answered.val →
      (trace.state j).instructions p < remaining →
      ∃ i : Fin word.length, after ≤ i.val ∧ i.val < j ∧
        (word.get i).1 = p ∧ (trace.state i.val).instructions p = remaining := by
    intro j
    induction j with
    | zero =>
      intro later _ _
      dsimp only [after] at later
      omega
    | succ j ih =>
      intro later bounded below
      have prior : after ≤ j := by
        by_contra! not
        have equal : after = j + 1 := by omega
        change remaining ≤ (trace.state after).instructions p at lower
        rw [equal] at lower
        omega
      by_cases already : (trace.state j).instructions p < remaining
      · obtain ⟨i, afterI, beforeI, own, atI⟩ := ih prior (by omega) already
        exact ⟨i, afterI, by omega, own, atI⟩
      · let i : Fin word.length :=
          ⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le bounded) span.answered.isLt.le⟩
        have before : i < span.answered := Nat.lt_of_succ_le bounded
        have step := span.credit_step i prior before
        change (trace.state (j + 1)).instructions p + _ = (trace.state j).instructions p at step
        by_cases own : (word.get i).1 = p
        · rw [ite_eq_left own] at step
          exact ⟨i, prior, Nat.lt_succ_self _, own,
            by change (trace.state j).instructions p = remaining; omega⟩
        · rw [ite_eq_right own] at step
          omega
  exact crossing (Nat.succ_le_of_lt span.before) (Nat.le_refl _) upperEnd

end CallSpan

namespace Positions

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable (trace : Positions (s := s) (t := t) word)

/-- Every invocation in a drained run matches a unique later response of
the same port and key, forming a complete call span. -/
theorem span_of_invocation (issued : Fin word.length) {call : Key} {input : Input Val}
    (atIssued : (word.get issued).2 = .external (.invoke call input))
    (idle : ∀ p, t.instructions p = 0) :
    let p := (word.get issued).1
    call = (trace.state issued.val).key p ∧
      ∃ out, ∃ span : CallSpan trace p call input out, span.issued = issued := by
  dsimp only
  let p := (word.get issued).1
  have step := trace.step issued.val issued.isLt
  change Step p (trace.state issued.val) (word.get issued).2 (trace.state (issued.val + 1)) at step
  rw [atIssued] at step
  have keyEq : call = (trace.state issued.val).key p := step.invoke_credit.2.2.2
  obtain ⟨owner, count, next⟩ := trace.event_at issued atIssued
  simp only [Event.key, Event.isInvocation, ite_true, Nat.add_zero] at owner count
  have after : issued.val + 1 ≤ word.length := issued.isLt
  have mono := trace.cursor_monotone p after (Nat.le_refl _)
  rw [next, count] at mono
  have even : (trace.state word.length).cursor p = 2 * t.serial p := by
    rw [trace.last]
    simp [State.cursor, idle p]
  obtain ⟨answered, afterIssued, _, replyOwner, replyEvent, atAnswered, sameKey, isReply⟩ :=
    trace.cross_at_key p owner after (Nat.le_refl _) false
      (by simp only [Bool.false_eq_true, ite_false]; rw [next, count])
      (by simp only [Bool.false_eq_true, ite_false]; omega)
  cases replyEvent with
  | invoke => cases isReply
  | respond k out =>
    change k = call at sameKey
    rw [sameKey] at atAnswered
    exact ⟨keyEq, out, ⟨issued, answered, Nat.lt_of_succ_le afterIssued,
      rfl, replyOwner, atIssued, atAnswered⟩, rfl⟩

/-- Every response in an initialized run matches a unique earlier
invocation of the same port and key, forming a complete call span. -/
theorem span_of_response (answered : Fin word.length) {call : Key} {out : Output Val}
    (atAnswered : (word.get answered).2 = .external (.respond call out))
    (starts : ∀ p, (trace.state 0).cursor p = 0) :
    let p := (word.get answered).1
    call = (trace.state answered.val).key p ∧
      ∃ input, ∃ span : CallSpan trace p call input out, span.answered = answered := by
  dsimp only
  let p := (word.get answered).1
  have step := trace.step answered.val answered.isLt
  change Step p (trace.state answered.val) (word.get answered).2 (trace.state (answered.val + 1)) at step
  rw [atAnswered] at step
  have keyEq : call = (trace.state answered.val).key p := step.reply_credit.2.2.1
  obtain ⟨owner, count, _⟩ := trace.event_at answered atAnswered
  simp only [Event.key, Event.isInvocation, Bool.false_eq_true, ite_false] at owner count
  obtain ⟨issued, _, prior, invokeOwner, invEvent, atIssued, sameKey, isInv⟩ :=
    trace.cross_at_key p owner (Nat.zero_le _) answered.isLt.le true
      (by simp only [ite_true, Nat.add_zero]; rw [starts]; omega)
      (by simp only [ite_true, Nat.add_zero]; rw [count]; exact Nat.lt_succ_self _)
  cases invEvent with
  | respond => cases isInv
  | invoke k input =>
    change k = call at sameKey
    rw [sameKey] at atIssued
    exact ⟨keyEq, input, ⟨issued, answered, prior,
      invokeOwner, rfl, atIssued, atAnswered⟩, rfl⟩

/-- Every internal action of a drained initialized run lies strictly
inside the unique matching call span of its port and current key. -/
theorem span_of_internal (i : Fin word.length) (internal : (word.get i).2.event = none)
    (starts : ∀ p, (trace.state 0).cursor p = 0) (idle : ∀ p, t.instructions p = 0) :
    let p := (word.get i).1
    let call := (trace.state i.val).key p
    ∃ input out, ∃ span : CallSpan trace p call input out,
      span.issued < i ∧ i < span.answered := by
  dsimp only
  let p := (word.get i).1
  let call := (trace.state i.val).key p
  have step := trace.step i.val i.isLt
  change Step p (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
  obtain ⟨still, serial, spends⟩ := step.internal_credit internal
  have pending : 0 < (trace.state i.val).instructions p := by omega
  have count : (trace.state i.val).cursor p = 2 * call.id + 1 := by
    simp [State.cursor, pending, call, State.key]
  have next : (trace.state (i.val + 1)).cursor p = 2 * call.id + 1 := by
    simp [State.cursor, still, call, State.key, serial]
  have proc : call.process = portNumber p := key_process (trace.state i.val) p
  obtain ⟨before, _, prior, beforeOwner, inputEvent, invocation, sameInput, isInvoke⟩ :=
    trace.cross_at_key p proc (Nat.zero_le _) i.isLt.le true
      (by simp only [ite_true, Nat.add_zero]; rw [starts]; omega)
      (by simp only [ite_true, Nat.add_zero]; rw [count]; exact Nat.lt_succ_self _)
  have even : (trace.state word.length).cursor p = 2 * t.serial p := by
    rw [trace.last]
    simp [State.cursor, idle p]
  have mono := trace.cursor_monotone p i.isLt (Nat.le_refl _)
  change (trace.state (i.val + 1)).cursor p ≤ (trace.state word.length).cursor p at mono
  rw [next, even] at mono
  obtain ⟨after, later, _, afterOwner, replyEvent, response, sameReply, isReply⟩ :=
    trace.cross_at_key p proc i.isLt (Nat.le_refl _) false
      (by simp only [Bool.false_eq_true, ite_false]; rw [next])
      (by simp only [Bool.false_eq_true, ite_false, even]; omega)
  cases inputEvent with
  | respond => cases isInvoke
  | invoke k input =>
    cases replyEvent with
    | invoke => cases isReply
    | respond j out =>
      change k = call at sameInput
      change j = call at sameReply
      rw [sameInput] at invocation
      rw [sameReply] at response
      have priorLt : before < i := prior
      have afterLt : i < after := Nat.lt_of_succ_le later
      exact ⟨input, out,
        ⟨before, after, Nat.lt_trans priorLt afterLt, beforeOwner, afterOwner, invocation, response⟩,
        priorLt, afterLt⟩

/-- An actual internal action of a drained run is surrounded by the
invocation and response of that same call, with no synthetic events. -/
theorem surround_internal (i : Fin word.length) (internal : (word.get i).2.event = none)
    (starts : ∀ p, (trace.state 0).cursor p = 0) (idle : ∀ p, t.instructions p = 0) :
    let p := (word.get i).1
    let call := (trace.state i.val).key p
    ∃ issued answered : Fin word.length, issued < i ∧ i < answered ∧
      ∃ input out, (word.get issued).1 = p ∧ (word.get answered).1 = p ∧
        (word.get issued).2 = .external (.invoke call input) ∧
        (word.get answered).2 = .external (.respond call out) := by
  obtain ⟨input, out, span, before, after⟩ := trace.span_of_internal i internal starts idle
  exact ⟨span.issued, span.answered, before, after, input, out,
    span.invokeOwner, span.replyOwner, span.invokeAction, span.replyAction⟩

end Positions

theorem Run.wellFormed {initial : Val} {t : State writers readers Val} {word}
    (run : Run (State.start (writers := writers) (readers := readers) initial) word t) :
    WellFormed (observe word) := by
  obtain ⟨trace⟩ := run.positions
  obtain ⟨projection⟩ := projection_exists (fun label : Label writers readers Val => label.2.event) word
  apply trace.visible_wellFormed projection
  intro p
  rw [trace.first]
  exact State.cursor_start initial p

theorem Run.complete {s t : State writers readers Val} {word}
    (run : Run s word t) (idle : ∀ p, t.instructions p = 0) :
    AllCompleted (observe word) := by
  obtain ⟨trace⟩ := run.positions
  obtain ⟨projection⟩ := projection_exists (fun label : Label writers readers Val => label.2.event) word
  exact trace.visible_complete projection idle


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace Positions

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable (trace : Positions (s := s) (t := t) word)

def labelsBetween (word : List (Label writers readers Val)) (start length : Nat)
    (bounded : start + length ≤ word.length) : List (Label writers readers Val) :=
  List.ofFn fun offset : Fin length => word[start + offset.val]'(by have := offset.isLt; omega)

theorem segment_exact (start length : Nat) (bounded : start + length ≤ word.length) :
    Run (trace.state start) (labelsBetween word start length bounded) (trace.state (start + length)) := by
  induction length generalizing start with
  | zero =>
    simpa [labelsBetween] using Run.nil (trace.state start)
  | succ n ih =>
    have interior : start < word.length := by omega
    have remaining := ih (start + 1) (by omega)
    have joined := Run.cons (trace.step start interior) remaining
    have sameEnd : start + 1 + n = start + (n + 1) := by omega
    have stateEq := congrArg trace.state sameEnd
    have labelsEq : labelsBetween word start (n + 1) bounded =
        word[start]'interior :: labelsBetween word (start + 1) n (by omega) := by
      simp only [labelsBetween, List.ofFn_succ]
      congr 2
      funext i
      exact congrArg (fun k : Fin word.length => word.get k) (Fin.ext (by dsimp; omega))
    rw [labelsEq]
    exact stateEq ▸ joined

theorem labelsBetween_at_offset {start length : Nat} (bounded : start + length ≤ word.length)
    (i : Fin length) :
    (labelsBetween word start length bounded)[i.val]? = some (word[start + i.val]'(by have := i.isLt; omega)) := by
  have inRange : i.val < (labelsBetween word start length bounded).length := by
    simp [labelsBetween]
  rw [List.getElem?_eq_getElem inRange]
  simp [labelsBetween]

theorem labelsBetween_mem {start length : Nat} {bounded : start + length ≤ word.length} {label}
    (member : label ∈ labelsBetween word start length bounded) :
    ∃ i : Fin word.length, start ≤ i.val ∧ i.val < start + length ∧ word.get i = label := by
  obtain ⟨offset, eq⟩ := List.mem_ofFn.mp member
  exact ⟨⟨start + offset.val, by have := offset.isLt; omega⟩, Nat.le_add_right _ _,
    Nat.add_lt_add_left offset.isLt _, eq⟩

end Positions

namespace CallSpan

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := s) (t := t) word} {p key input output}
variable (span : CallSpan trace p key input output)

def between : List (Label writers readers Val) :=
  Positions.labelsBetween word (span.issued.val + 1) (span.answered.val - (span.issued.val + 1))
    (by have := span.before; have := span.answered.isLt; omega)

theorem between_run : Run (trace.state (span.issued.val + 1)) span.between
    (trace.state span.answered.val) := by
  have eq := Nat.add_sub_of_le (Nat.succ_le_of_lt span.before)
  simpa only [between, eq] using trace.segment_exact (span.issued.val + 1)
    (span.answered.val - (span.issued.val + 1)) (by rw [eq]; exact span.answered.isLt.le)

theorem between_quiet :
    ∀ label ∈ span.between, label.1 = p → label.2.event = none := by
  intro label member owner
  obtain ⟨i, lower, upper, eq⟩ := Positions.labelsBetween_mem member
  rw [← eq] at owner ⊢
  have endEq := Nat.add_sub_of_le (Nat.succ_le_of_lt span.before)
  rw [endEq] at upper
  exact span.isInternal i lower upper owner

end CallSpan


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

theorem Step.deterministic {s t u : State writers readers Val} {p action}
    (first : Step p s action t) (second : Step p s action u) : t = u := by
  cases first <;> cases second <;> subst_vars <;> simp_all

theorem Run.deterministic {s t u : State writers readers Val} {word}
    (first : Run s word t) (second : Run s word u) : t = u := by
  induction first generalizing u with
  | nil =>
    cases second
    rfl
  | cons step _ ih =>
    cases second with
    | cons other rest =>
      have same := step.deterministic other
      subst_vars
      exact ih rest


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace Positions

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable (trace : Positions (s := s) (t := t) word)

theorem indexed_cut {lo length : Nat} {bounded : lo + length ≤ word.length}
    {front back : List (Label writers readers Val)} {actor action before after}
    (split : labelsBetween word lo length bounded = front ++ (actor, action) :: back)
    (start : Run (trace.state lo) front before) (access : Step actor before action after) :
    ∃ i : Fin word.length, i.val = lo + front.length ∧ i.val < lo + length ∧
      word.get i = (actor, action) ∧ trace.state i.val = before ∧ trace.state (i.val + 1) = after := by
  have lengthEq : length = front.length + (back.length + 1) := by
    simpa [labelsBetween, Nat.add_comm] using congrArg List.length split
  have offset : front.length < length := by omega
  have within : lo + front.length < word.length := by omega
  let i : Fin word.length := ⟨lo + front.length, within⟩
  have exactLabel : word.get i = (actor, action) := by
    have found := labelsBetween_at_offset (word := word) bounded ⟨front.length, offset⟩
    rw [split] at found
    have atJoin : (front ++ (actor, action) :: back)[front.length]? = some (actor, action) := by simp
    exact (Option.some.inj (atJoin.symm.trans found)).symm
  have exactBefore : trace.state i.val = before := by
    have frontBound : lo + front.length ≤ word.length := by omega
    have sameFront : labelsBetween word lo front.length frontBound = front := by
      apply List.ext_get
      · simp [labelsBetween]
      · intro j lhs rhs
        have fromSmall := labelsBetween_at_offset (word := word) frontBound ⟨j, rhs⟩
        have fromBig := labelsBetween_at_offset (word := word) bounded ⟨j, by omega⟩
        rw [split, List.getElem?_append_left rhs] at fromBig
        rw [List.getElem?_eq_getElem lhs] at fromSmall
        rw [List.getElem?_eq_getElem rhs] at fromBig
        exact Option.some.inj (fromSmall.trans fromBig.symm)
    have prefixRun := trace.segment_exact lo front.length frontBound
    rw [sameFront] at prefixRun
    exact prefixRun.deterministic start
  have indexed := trace.step i.val i.isLt
  change Step (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at indexed
  rw [exactLabel, exactBefore] at indexed
  exact ⟨i, rfl, by dsimp [i]; omega, exactLabel, exactBefore, indexed.deterministic access⟩

theorem initial_segment {initial : Val} (started : s = State.start initial)
    (i : Nat) (bound : i ≤ word.length) :
    Run (State.start initial) (labelsBetween word 0 i (by simpa using bound)) (trace.state i) := by
  have run := trace.segment_exact 0 i (by simpa using bound)
  simpa only [trace.first.trans started, Nat.zero_add] using run

end Positions


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace CallSpan

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := s) (t := t) word}

theorem cut_of_split {p key input output} (span : CallSpan trace p key input output)
    {front back actor action before after}
    (split : span.between = front ++ (actor, action) :: back)
    (starts : Run (trace.state (span.issued.val + 1)) front before)
    (primitive : Step actor before action after) :
    ∃ i : Fin word.length, span.issued < i ∧ i < span.answered ∧
      word.get i = (actor, action) ∧ trace.state i.val = before ∧ trace.state (i.val + 1) = after := by
  obtain ⟨i, exactIdx, bound, label, pre, post⟩ := trace.indexed_cut split starts primitive
  have eq := Nat.add_sub_of_le (Nat.succ_le_of_lt span.before)
  exact ⟨i, by change span.issued.val < i.val; omega, by rwa [eq] at bound, label, pre, post⟩

theorem indexed_read {p key output} (span : CallSpan trace (.inr p) key .read output) :
    ∃ i : Fin word.length, span.issued < i ∧ i < span.answered ∧
      word.get i = (.inr p, .snapshot) ∧
      output = .value (trace.state i.val).currentRecord.value := by
  obtain ⟨front, back, before, after, split, starts, primitive, ends, reply⟩ :=
    span.between_run.read_effect span.invoke_step span.between_quiet span.reply_step
  obtain ⟨i, later, earlier, label, pre, _⟩ := span.cut_of_split split starts primitive
  exact ⟨i, later, earlier, label, by rw [pre, State.currentRecord_value, reply]⟩

theorem indexed_write {p key value output} (span : CallSpan trace (.inl p) key (.write value) output)
    (valid : (trace.state span.issued.val).prepared) :
    ∃ i : Fin word.length, span.issued < i ∧ i < span.answered ∧
      word.get i = (.inl p, .update p) ∧ output = .ack ∧
      ((trace.state (i.val + 1)).slots p).value = value ∧
      ∀ q, VersionLT (version q ((trace.state span.issued.val).slots q))
        (version p ((trace.state (i.val + 1)).slots p)) := by
  obtain ⟨front, back, before, after, split, starts, primitive, ends, reply, valueEq, greater⟩ :=
    span.between_run.write_effect valid span.invoke_step span.between_quiet span.reply_step
  obtain ⟨i, later, earlier, label, _, post⟩ := span.cut_of_split split starts primitive
  exact ⟨i, later, earlier, label, reply, by rwa [post], by rwa [post]⟩

end CallSpan

theorem Step.invoke_write_port {s t : State writers readers Val} {p key value}
    (step : Step p s (.external (.invoke key (.write value))) t) :
    ∃ w, p = .inl w := by
  cases step with
  | invokeWrite owner _ => exact ⟨_, owner⟩

theorem Step.invoke_read_port {s t : State writers readers Val} {p key}
    (step : Step p s (.external (.invoke key .read)) t) :
    ∃ r, p = .inr r := by
  cases step with
  | invokeRead owner _ => exact ⟨_, owner⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace Positions

variable {t : State writers readers Val} {word : List (Label writers readers Val)} {initial : Val}
variable (trace : Positions (s := State.start initial) (t := t) word)

theorem prepared_at (i : Nat) (bound : i ≤ word.length) : (trace.state i).prepared :=
  (trace.initial_segment rfl i bound).prepared (initial_prepared initial)

theorem source_at (i : Nat) (bound : i ≤ word.length) :
    (trace.state i).currentRecord = .phantom initial ∨
      ∃ j : Fin word.length, j.val < i ∧ ∃ p : Fin writers,
        word.get j = (.inl p, .update p) ∧
        (trace.state i).currentRecord = slotRecord p ((trace.state (j.val + 1)).slots p) := by
  rcases (trace.initial_segment rfl i bound).currentRecord_source with phantom |
      ⟨p, front, back, before, after, split, prior, publication, _, record⟩
  · exact Or.inl phantom
  · have beforeAt : trace.state 0 = State.start initial := trace.first
    have prior' : Run (trace.state 0) front before := beforeAt.symm ▸ prior
    obtain ⟨j, _, earlier, label, _, post⟩ := trace.indexed_cut split prior' publication
    exact Or.inr ⟨j, by simpa only [Nat.zero_add] using earlier, p, label, by rwa [post]⟩

theorem slot_nondecreasing_at {i j : Nat} (order : i ≤ j) (bound : j ≤ word.length) (p : Fin writers) :
    (slotRecord p ((trace.state i).slots p)).atMost (slotRecord p ((trace.state j).slots p)) := by
  obtain ⟨labels, run⟩ := trace.segment i j order bound
  exact slotRecord_atMost_of_versionLE (run.slot_nondecreasing (trace.prepared_at i (order.trans bound)) p)

theorem current_nondecreasing_at {i j : Nat} (order : i ≤ j) (bound : j ≤ word.length) :
    (trace.state i).currentRecord.atMost (trace.state j).currentRecord := by
  obtain ⟨labels, run⟩ := trace.segment i j order bound
  exact run.currentRecord_nondecreasing (trace.prepared_at i (order.trans bound))

theorem published_at (i : Fin word.length) {p : Fin writers}
    (label : word.get i = (.inl p, .update p)) :
    Step (.inl p) (trace.state i.val) (.update p) (trace.state (i.val + 1)) := by
  have actual := trace.step i.val i.isLt
  change Step (word.get i).1 _ (word.get i).2 _ at actual
  rwa [label] at actual

theorem real_at (i : Fin word.length) {p : Fin writers}
    (label : word.get i = (.inl p, .update p)) :
    VersionLT (writers - 1, 0) (version p ((trace.state (i.val + 1)).slots p)) :=
  (trace.initial_segment rfl i.val i.isLt.le).publication_real (trace.published_at i label)

theorem unequal_publications_at {i j : Fin word.length} {p q : Fin writers}
    (first : word.get i = (.inl p, .update p)) (second : word.get j = (.inl q, .update q))
    (earlier : i < j) :
    (slotRecord p ((trace.state (i.val + 1)).slots p)).tag ≠
      (slotRecord q ((trace.state (j.val + 1)).slots q)).tag := by
  obtain ⟨labels, transition⟩ := trace.segment (i.val + 1) j.val (Nat.succ_le_of_lt earlier) j.isLt.le
  intro same
  have raw := normalizeVersion_injective_on_publications (trace.real_at i first) (trace.real_at j second) same
  exact transition.separate_publications (trace.prepared_at i.val i.isLt.le)
    (trace.published_at i first) (trace.published_at j second) raw

end Positions


end DistributedAlgorithms.SharedMemory.SnapshotRegister

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace CallSpan

variable {s t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := s) (t := t) word} {p key input output}
variable (span : CallSpan trace p key input output)

theorem credit_monotone {lo hi : Nat} (after : span.issued.val + 1 ≤ lo)
    (ordered : lo ≤ hi) (before : hi ≤ span.answered.val) :
    (trace.state hi).instructions p ≤ (trace.state lo).instructions p := by
  induction ordered with
  | refl => exact Nat.le_refl _
  | @step k earlier ih =>
    let i : Fin word.length := ⟨k, by have := span.answered.isLt; omega⟩
    have bounds : i < span.answered := Nat.lt_of_succ_le before
    have credit := span.credit_step i (after.trans earlier) bounds
    have old := ih (by omega)
    change (trace.state (k + 1)).instructions p ≤ (trace.state lo).instructions p
    change (trace.state (k + 1)).instructions p + _ = (trace.state k).instructions p at credit
    omega

theorem effect_unique {i j : Fin word.length}
    (iAfter : span.issued.val + 1 ≤ i.val) (iBefore : i < span.answered)
    (jAfter : span.issued.val + 1 ≤ j.val) (jBefore : j < span.answered)
    (iOwn : (word.get i).1 = p) (jOwn : (word.get j).1 = p)
    (iCredit : (trace.state i.val).instructions p = 2)
    (jCredit : (trace.state j.val).instructions p = 2) : i = j := by
  have noEarly {a b : Fin word.length} (afterA : span.issued.val + 1 ≤ a.val)
      (beforeB : b < span.answered) (own : (word.get a).1 = p)
      (creditA : (trace.state a.val).instructions p = 2)
      (creditB : (trace.state b.val).instructions p = 2) (early : a < b) : False := by
    have spend := span.credit_step a afterA (early.trans beforeB)
    rw [ite_eq_left own] at spend
    have bound := span.credit_monotone (lo := a.val + 1) (hi := b.val)
      (by omega) (Nat.succ_le_of_lt early) beforeB.le
    omega
  rcases lt_trichotomy i j with earlier | same | later
  · exact (noEarly iAfter jBefore iOwn iCredit jCredit earlier).elim
  · exact same
  · exact (noEarly jAfter iBefore jOwn jCredit iCredit later).elim

end CallSpan

private theorem Step.publication_instructions {s t : State writers readers Val} {port p}
    (step : Step port s (.update p) t) :
    s.instructions (.inl p) = 2 := by
  cases step with
  | publish _ pending => simp [State.instructions, pending, WriterPhase.instructions]

theorem Positions.publication_credit {s t : State writers readers Val} {word}
    (trace : Positions (s := s) (t := t) word) {i : Fin word.length} {p : Fin writers}
    (label : (word.get i).2 = .update p) :
    (word.get i).1 = .inl p ∧ (trace.state i.val).instructions (.inl p) = 2 := by
  have step := trace.step i.val i.isLt
  change Step (word.get i).1 _ (word.get i).2 _ at step
  rw [label] at step
  exact ⟨step.update_owns_slot.1, step.publication_instructions⟩

structure ChosenEffect {t : State writers readers Val} {word : List (Label writers readers Val)} {initial : Val}
    (trace : Positions (s := State.start initial) (t := t) word)
    (projection : Visible word) (op : Chosen (observe word)) where
  owner : Port writers readers
  span : CallSpan trace owner op.key op.input op.output
  reply : Fin (observe word).length
  invocationIndex : span.issued = projection.index op.invocation
  replyIndex : span.answered = projection.index reply
  access : Fin word.length
  afterInvocation : span.issued < access
  beforeReply : access < span.answered
  record : VitanyiAwerbuch.Record Val
  kind :
    (∃ p value, owner = .inl p ∧ op.input = .write value ∧
      word.get access = (.inl p, .update p) ∧ op.output = .ack ∧
      ((trace.state (access.val + 1)).slots p).value = value ∧
      record = slotRecord p ((trace.state (access.val + 1)).slots p) ∧
      ∀ q, VersionLT (version q ((trace.state span.issued.val).slots q))
        (version p ((trace.state (access.val + 1)).slots p))) ∨
    (∃ r, owner = .inr r ∧ op.input = .read ∧ word.get access = (.inr r, .snapshot) ∧
      record = (trace.state access.val).currentRecord ∧ op.output = .value record.value)

theorem ChosenEffect.exists_of_valid {t : State writers readers Val} {word : List (Label writers readers Val)}
    {initial : Val} (trace : Positions (s := State.start initial) (t := t) word)
    (projection : Visible word) (op : Chosen (observe word)) (valid : op.Valid)
    (reply : Fin (observe word).length) (found : op.response = some reply) :
    Nonempty (ChosenEffect trace projection op) := by
  have response := valid.2
  rw [found] at response
  let issued := projection.index op.invocation
  let answered := projection.index reply
  have issuedEvent := projection.emitted op.invocation
  have answeredEvent := projection.emitted reply
  rw [valid.1] at issuedEvent
  rw [response.2] at answeredEvent
  have actorInvoke := (trace.event_at issued issuedEvent).1
  have actorReply := (trace.event_at answered answeredEvent).1
  have actor : (word.get answered).1 = (word.get issued).1 :=
    portNumber_injective (actorReply.symm.trans actorInvoke)
  let span : CallSpan trace (word.get issued).1 op.key op.input op.output :=
    ⟨issued, answered, projection.mono response.1, rfl, actor, issuedEvent, answeredEvent⟩
  cases kind : op.input with
  | read =>
    have invoked := span.invoke_step
    change Step (word.get issued).1 (trace.state issued.val)
      (.external (.invoke op.key op.input)) (trace.state (issued.val + 1)) at invoked
    rw [kind] at invoked
    obtain ⟨reader, owner⟩ := invoked.invoke_read_port
    let readerSpan : CallSpan trace (.inr reader) op.key .read op.output :=
      ⟨issued, answered, span.before, owner, actor.trans owner, by rwa [← kind], answeredEvent⟩
    obtain ⟨i, lower, upper, label, result⟩ := readerSpan.indexed_read
    refine ⟨⟨_, span, reply, rfl, rfl, i, ?_, ?_, (trace.state i.val).currentRecord,
      Or.inr ⟨reader, owner, kind, label, rfl, result⟩⟩⟩
    · exact lower
    · exact upper
  | write value =>
    have invoked := span.invoke_step
    change Step (word.get issued).1 (trace.state issued.val)
      (.external (.invoke op.key op.input)) (trace.state (issued.val + 1)) at invoked
    rw [kind] at invoked
    obtain ⟨writer, owner⟩ := invoked.invoke_write_port
    let writerSpan : CallSpan trace (.inl writer) op.key (.write value) op.output :=
      ⟨issued, answered, span.before, owner, actor.trans owner, by rwa [← kind], answeredEvent⟩
    obtain ⟨i, lower, upper, label, result, published, grows⟩ :=
      writerSpan.indexed_write (trace.prepared_at _ writerSpan.issued.isLt.le)
    refine ⟨⟨_, span, reply, rfl, rfl, i, ?_, ?_, slotRecord writer ((trace.state (i.val + 1)).slots writer),
      Or.inl ⟨writer, value, owner, kind, label, result, published, rfl, ?_⟩⟩⟩
    · exact lower
    · exact upper
    · exact grows


end DistributedAlgorithms.SharedMemory.SnapshotRegister
