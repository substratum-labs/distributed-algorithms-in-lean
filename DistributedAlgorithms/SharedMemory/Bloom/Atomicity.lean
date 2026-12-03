import DistributedAlgorithms.SharedMemory.Bloom.Versions
import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Correctness
import DistributedAlgorithms.IOA.Word

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence
open scoped BigOperators

section

/-- The two initially present cells represent the same initial value.
Real publications have positive stamp and generation, so their distinct
lexicographic versions are preserved. -/
def normalize (version : Nat × Nat) : Nat × Nat :=
  if VersionLE version (1, 0) then (0, 0) else version

private theorem normalize_le {a b : Nat × Nat} (order : VersionLE a b) :
    VersionLE (normalize a) (normalize b) := by
  unfold normalize
  split
  · split
    · exact VersionLE.refl _
    · unfold VersionLE
      omega
  · split
    · rename_i above below
      exact (above (order.trans below)).elim
    · exact order

private theorem normalize_lt {a b : Nat × Nat} (order : VersionLT a b)
    (bound : ¬ VersionLE b (1, 0)) : VersionLT (normalize a) (normalize b) := by
  unfold normalize
  rw [ite_eq_right bound]
  split
  · unfold VersionLT VersionLE at *
    omega
  · exact order

namespace ChosenEffect

variable {initial : Val} {t : Protocol Nat Val readers} {word : List (Label readers Val)}
variable {trace : Positions integer (s := Protocol.initial integer initial) (t := t) word}
variable {projection : PhysicalProjection word} {op : Chosen (observe word)}
variable (e : ChosenEffect trace projection op)

def version : Nat × Nat := e.post.version e.source

/-- The shared precedence proof expects a lexicographic key with two
coordinates. The second coordinate is Bloom's publication generation. -/
def precedenceRecord : VitanyiAwerbuch.Record Val :=
  ⟨(normalize e.version).1, (normalize e.version).2, (e.post.cell e.source).value⟩

theorem write_minimum {v : Val} (written : writtenValue op.input = some v) :
    0 < e.version.1 ∧ 0 < e.version.2 := by
  obtain ⟨_, actual, _, _⟩ := e.write_kind written
  have step := trace.step e.access.val e.access.isLt
  change Step integer Val readers (word.get e.access).1 _ (word.get e.access).2 _ at step
  rw [actual] at step
  obtain ⟨_, value, peer, _, postState⟩ := step.of_publish rfl
  constructor
  · change 0 < ((trace.state (e.access.val + 1)).cell e.source).tag
    rw [postState]
    simp [integer]
  · change 0 < (trace.state (e.access.val + 1)).generation e.source
    have generation := step.generation e.source
    simp only [ite_true] at generation
    omega

theorem write_raw {v : Val} (written : writtenValue op.input = some v) :
    normalize e.version = e.version := by
  obtain ⟨stamp, generation⟩ := e.write_minimum written
  have above : ¬ VersionLE e.version (1, 0) := by
    unfold VersionLE
    omega
  exact ite_eq_right above

theorem reply_is_event (e : ChosenEffect trace projection op) :
    (observe word).get e.reply = .respond op.key op.output := by
  have raw := projection.event e.reply
  rw [← e.replyIndex, e.span.replyAction] at raw
  exact (Option.some.inj raw).symm

theorem precedes {op2 : Chosen (observe word)} (later : ChosenEffect trace projection op2)
    (wf : WellFormed (observe word)) (time : RealTime (observe word) op op2) :
    e.precedenceRecord.atMost later.precedenceRecord ∧
      ∀ v, op2.input = .write v → e.precedenceRecord.before later.precedenceRecord := by
  obtain ⟨r, reply, earlier⟩ := time
  have same : r = e.reply := by
    apply wf.1
    · rw [e.reply_is_event]; exact reply.1
    · rw [e.reply_is_event]; exact reply.2
  subst r
  have physical : e.span.answered < later.span.issued := by
    rw [e.replyIndex, later.invocationIndex]
    exact projection.mono earlier
  have after : e.access.val + 1 ≤ later.span.issued.val :=
    (Nat.succ_le_of_lt e.beforeReply).trans physical.le
  have mono := trace.version_mono after later.span.issued.isLt.le e.source
  have atStart := mono.trans ((trace.state later.span.issued.val).version_le_maxVersion e.source)
  refine ⟨normalize_le (atStart.trans later.raw_after_invocation), ?_⟩
  intro v written
  have writes : writtenValue op2.input = some v := by rw [written]; rfl
  obtain ⟨stamp, generation⟩ := later.write_minimum writes
  have above : ¬ VersionLE later.version (1, 0) := by unfold VersionLE; omega
  exact normalize_lt (atStart.trans_lt (later.raw_strict_after_invocation writes)) above

end ChosenEffect

end

section

namespace Complete

variable {initial : Val} {t : Protocol Nat Val readers} {word : List (Label readers Val)}
variable {trace : Positions integer (s := Protocol.initial integer initial) (t := t) word}
variable {projection : PhysicalProjection word} {ops : List (Chosen (observe word))}
variable (eff : (a : Fin ops.length) → ChosenEffect trace projection (ops.get a))

include eff in
private theorem same_key_of_same_access {a b : Fin ops.length} (same : (eff a).access = (eff b).access) :
    (ops.get a).key = (ops.get b).key := by
  have own := (eff a).accessOwner
  rw [same] at own
  have owner := own.symm.trans (eff b).accessOwner
  have first := (eff a).span.cursor_in_window (eff a).access.val
    (eff a).afterInvocation (eff a).beforeReply.le
  have second := (eff b).span.cursor_in_window (eff b).access.val
    (eff b).afterInvocation (eff b).beforeReply.le
  rw [same, owner] at first
  have sameSerial : (ops.get a).key.id = (ops.get b).key.id := by omega
  have firstKey := (trace.event_at (eff a).span.issued (eff a).span.invokeAction).1
  have secondKey := (trace.event_at (eff b).span.issued (eff b).span.invokeAction).1
  rw [(eff a).span.invokeOwner, owner] at firstKey
  rw [(eff b).span.invokeOwner] at secondKey
  have sameProcess := firstKey.trans secondKey.symm
  generalize h1 : (ops.get a).key = k1 at sameSerial sameProcess ⊢
  generalize h2 : (ops.get b).key = k2 at sameSerial sameProcess ⊢
  cases k1
  cases k2
  cases sameSerial
  cases sameProcess
  rfl

private theorem selected_key_injective (selection : Selection (observe word) ops) :
    Function.Injective fun a : Fin ops.length => (ops.get a).key := by
  intro a b same
  have va := selection.2.1 (ops.get a) (List.get_mem _ _)
  have vb := selection.2.1 (ops.get b) (List.get_mem _ _)
  have indices : (ops.get a).invocation = (ops.get b).invocation := by
    apply selection.1.1
    · rw [va.1, vb.1]; exact same
    · rw [va.1, vb.1]; rfl
  have len := List.length_map (f := @Chosen.invocation _ _ (observe word)) (as := ops)
  have eq : (ops.map Chosen.invocation).get (a.cast len.symm) =
      (ops.map Chosen.invocation).get (b.cast len.symm) := by simpa using indices
  have castEq := congrArg Fin.val (selection.2.2.1.injective_get eq)
  exact Fin.ext castEq

include eff in
private theorem publication_covered (selection : Selection (observe word) ops)
    (covers : ∀ i : Fin (observe word).length, ((observe word).get i).isInvocation = true →
      ∃ a ∈ ops, a.invocation = i)
    (idle : ∀ p, t.instructions p = 0) (k : Fin word.length) (w : Writer)
    (publication : (word.get k).2 = .writeCell w) :
    ∃ a : Fin ops.length, (eff a).access = k ∧ (eff a).source = w ∧
      ∃ value, writtenValue (ops.get a).input = some value ∧
        ((trace.state (k.val + 1)).cell w).value = value := by
  have hidden : (word.get k).2.event = none := by rw [publication]; rfl
  have starts (p : Port readers) : (trace.state 0).cursor p = 0 := by
    rw [trace.first]
    cases p <;> rfl
  obtain ⟨issued, answered, prior, later, input, out, ownerI, ownerR, invoked, responded⟩ :=
    trace.surround_internal k hidden starts idle
  obtain ⟨i, beforePos, invocation⟩ := Positions.Visible.cover (projection := projection) invoked
  obtain ⟨j, afterPos, response⟩ := Positions.Visible.cover (projection := projection) responded
  obtain ⟨op, present, invokeId⟩ := covers i (by rw [invocation]; rfl)
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp present
  have issuedEq : (eff a).span.issued = issued := by
    rw [(eff a).invocationIndex, invokeId, beforePos]
  have realKey := (selection.2.1 (ops.get a) present).1
  rw [invokeId, invocation] at realKey
  have keyEq := (AtomicHistory.Event.invoke.inj realKey).1
  have atReply := (eff a).reply_is_event
  have sameReply : (eff a).reply = j := by
    apply selection.1.1
    · rw [atReply, response]; exact keyEq.symm
    · rw [atReply, response]; rfl
  have answeredEq : (eff a).span.answered = answered := by
    rw [(eff a).replyIndex, sameReply, afterPos]
  have sameActor : (word.get k).1 = (eff a).owner := by
    have owner := (eff a).span.invokeOwner
    rw [issuedEq, ownerI] at owner
    exact owner
  have step := trace.step k.val k.isLt
  change Step integer Val readers (word.get k).1 _ (word.get k).2 _ at step
  obtain ⟨_, credits⟩ := step.publication_credit publication
  rw [sameActor] at credits
  have equal : (eff a).access = k := by
    apply (eff a).span.effect_unique (eff a).afterInvocation (eff a).beforeReply
      (by rw [issuedEq]; exact Nat.succ_le_of_lt prior)
      (by rw [answeredEq]; exact later)
      (eff a).accessOwner sameActor (eff a).accessCredit credits
  rcases (eff a).kind with ⟨value, _, inputEq, action, _, stored⟩ |
    ⟨reader, _, _, action, _⟩
  · rw [equal, publication] at action
    have writer := Action.writeCell.inj action
    refine ⟨a, equal, writer.symm, value, by rw [inputEq]; rfl, ?_⟩
    simpa only [equal, ← writer] using stored
  · rw [equal, publication] at action
    cases action

include eff in
private theorem tags_unique (selection : Selection (observe word) ops)
    (a b : Fin ops.length) (v w : Val)
    (wa : writtenValue (ops.get a).input = some v) (wb : writtenValue (ops.get b).input = some w)
    (same : (eff a).precedenceRecord.tag = (eff b).precedenceRecord.tag) : a = b := by
  change normalize (eff a).version = normalize (eff b).version at same
  rw [(eff a).write_raw wa, (eff b).write_raw wb] at same
  have validA := trace.integer_invariant ((eff a).access.val + 1) (eff a).access.isLt
  have validB := trace.integer_invariant ((eff b).access.val + 1) (eff b).access.isLt
  have owner := version_writer validA validB same
  have actualA := ((eff a).write_kind wa).2.1
  have actualB := ((eff b).write_kind wb).2.1
  have generation := congrArg Prod.snd same
  change (trace.state ((eff a).access.val + 1)).generation (eff a).source =
    (trace.state ((eff b).access.val + 1)).generation (eff b).source at generation
  rw [owner] at actualA generation
  have access := trace.publication_unique actualA actualB generation
  exact selected_key_injective selection (same_key_of_same_access eff access)

include eff in
private theorem read_back (selection : Selection (observe word) ops)
    (covers : ∀ i : Fin (observe word).length, ((observe word).get i).isInvocation = true →
      ∃ a ∈ ops, a.invocation = i)
    (idle : ∀ p, t.instructions p = 0) (a : Fin ops.length) (read : (ops.get a).input = .read) :
    (ops.get a).output = .value (eff a).precedenceRecord.value ∧
      ((eff a).precedenceRecord = .phantom initial ∨
        ∃ w, writtenValue (ops.get w).input = some (eff a).precedenceRecord.value ∧
          (eff w).precedenceRecord = (eff a).precedenceRecord) := by
  refine ⟨((eff a).read_kind read).2.2, ?_⟩
  rcases trace.cell_origin (eff a).source ((eff a).access.val + 1) (eff a).access.isLt with
    ⟨noWrites, initialTag, initialValue⟩ | ⟨k, earlier, publication, sameCell, sameGeneration⟩
  · apply Or.inl
    have v : (eff a).version = ((eff a).source.parity, 0) := Prod.ext initialTag noWrites
    have zero : normalize (eff a).version = (0, 0) := by
      rw [v]
      cases (eff a).source <;> decide
    unfold ChosenEffect.precedenceRecord
    rw [zero]
    change VitanyiAwerbuch.Record.mk 0 0 _ = _
    change ((eff a).post.cell (eff a).source).value = initial at initialValue
    rw [initialValue]
    rfl
  · obtain ⟨b, effectAt, writer, v, written, value⟩ :=
      publication_covered eff selection covers idle k (eff a).source publication
    have sameRecord : (eff b).post.cell (eff b).source = (eff a).post.cell (eff a).source := by
      unfold ChosenEffect.post
      rw [effectAt, writer]
      exact sameCell
    have sameVersion : (eff b).version = (eff a).version := by
      apply Prod.ext
      · exact congrArg Register.tag sameRecord
      · change (trace.state ((eff b).access.val + 1)).generation (eff b).source =
          (trace.state ((eff a).access.val + 1)).generation (eff a).source
        rw [effectAt, writer]
        exact sameGeneration
    refine Or.inr ⟨b, ?_, ?_⟩
    · have vEq := value.symm.trans (congrArg Register.value sameCell)
      change writtenValue (ops.get b).input = some ((trace.state ((eff a).access.val + 1)).cell (eff a).source).value
      rw [← vEq]
      exact written
    · unfold ChosenEffect.precedenceRecord
      rw [sameVersion, sameRecord]

end Complete

/-- Completed finite integer Bloom executions are atomic, including
runs where a writer repeats its tag. -/
theorem Run.completed_linearizable {initial : Val} {t : Protocol Nat Val readers} {word}
    (run : Run integer (Protocol.initial integer initial) word t)
    (idle : ∀ p, t.instructions p = 0) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  classical
  obtain ⟨trace⟩ := run.positions
  obtain ⟨projection⟩ := VitanyiAwerbuch.projection_exists (fun label : Label readers Val => label.2.event) word
  have wf := run.wellFormed
  have complete := trace.visible_complete projection idle
  let ops := VitanyiAwerbuch.callsOfReplies wf
  have selection := VitanyiAwerbuch.callsOfReplies_selection wf
  have covers := VitanyiAwerbuch.callsOfReplies_cover wf complete
  have effects (a : Fin ops.length) : Nonempty (ChosenEffect trace projection (ops.get a)) := by
    have present : ops.get a ∈ ops := List.get_mem _ _
    obtain ⟨reply, found⟩ := VitanyiAwerbuch.callsOfReplies_response wf (ops.get a) present
    exact ChosenEffect.exists_of_valid trace projection _ (selection.2.1 _ present) reply found
  let eff (a : Fin ops.length) := Classical.choice (effects a)
  have evidence : VitanyiAwerbuch.TagEvidence initial ops (fun a => (eff a).precedenceRecord) := by
    refine ⟨selection, complete, fun time => (eff _).precedes (eff _) wf time, ?_,
      Complete.tags_unique eff selection, ?_, Complete.read_back eff selection covers idle⟩
    · intro w v written
      have positive := ((eff w).write_minimum written).1
      simpa only [ChosenEffect.precedenceRecord, (eff w).write_raw written] using positive
    · intro w v written
      exact ((eff w).write_kind (v := v) (by rw [written]; rfl)).2.2.1
  exact evidence.linearizable

end

section

variable {rules : Rules Tag} {Val : Type} {readers : Nat}

theorem Run.finite_linearizable {initial : Val} {t : Protocol Nat Val readers} {word}
    (run : Run integer (Protocol.initial integer initial) word t) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  classical
  obtain ⟨suffix, endState, drain, allIdle, _⟩ := Run.drain_ports integer_read_enabled
    (Finset.univ : Finset (Port readers)).toList t
  obtain ⟨points, witness⟩ := (run.append drain).completed_linearizable
    (fun p => allIdle p (by simp))
  obtain ⟨limit, restricted⟩ := intervalWitness_take witness (observe word).length
  have same : (observe (word ++ suffix)).take (observe word).length = observe word := by simp [observe]
  exact same ▸ ⟨limit, restricted⟩

theorem Run.boolean_finite_linearizable {initial : Val} {t : Protocol Bool Val readers} {word}
    (run : Run boolean (Protocol.initial boolean initial) word t) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  obtain ⟨v, lifted, _⟩ := run.lift_initialized
  exact lifted.finite_linearizable

def InfiniteRun.prefixLabels (run : InfiniteRun rules Val readers) (n : Nat) :
    List (Label readers Val) := List.ofFn (fun i : Fin n => run.label i.val)

theorem InfiniteRun.prefixLabels_succ (run : InfiniteRun rules Val readers) (n : Nat) :
    run.prefixLabels (n + 1) = run.prefixLabels n ++ [run.label n] := by
  simp only [prefixLabels, List.ofFn_succ_last]; rfl

theorem InfiniteRun.prefixRun (run : InfiniteRun rules Val readers) (n : Nat) :
    Run rules (run.state 0) (run.prefixLabels n) (run.state n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [prefixLabels_succ]
    exact ih.append (.cons (run.step n) (.nil _))

private def credit (s : Protocol Tag Val readers) : Nat :=
  ∑ p : Port readers, s.instructions p

private theorem silent_step_decreases {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (silent : a.event = none) : credit t < credit s := by
  classical
  obtain ⟨_, _, spent⟩ := step.internal_local (by
    intro e ext
    rw [ext] at silent
    cases silent)
  unfold credit
  let others := (Finset.univ : Finset (Port readers)).erase p
  have same : (∑ q ∈ others, t.instructions q) = ∑ q ∈ others, s.instructions q := by
    apply Finset.sum_congr rfl
    intro q member
    rw [(step.other_local (Finset.ne_of_mem_erase member)).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  change (∑ q ∈ others, t.instructions q) + t.instructions p <
    (∑ q ∈ others, s.instructions q) + s.instructions p
  rw [same]
  omega

/-- With finitely many ports, a silent suffix exhausts all outstanding
loads and stores. Observable events therefore occur arbitrarily late. -/
theorem InfiniteRun.visible_cofinal (run : InfiniteRun rules Val readers) (lo : Nat) :
    ∃ i, lo ≤ i ∧ (run.label i).2.event ≠ none := by
  by_contra! invisible
  have remaining (d : Nat) : credit (run.state (lo + d)) + d ≤ credit (run.state lo) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have less := silent_step_decreases (run.step (lo + d)) (invisible _ (Nat.le_add_right ..))
      change credit (run.state (lo + d + 1)) + (d + 1) ≤ credit (run.state lo)
      omega
  have impossible := remaining (credit (run.state lo) + 1)
  omega

private def observeLabel (label : Label readers Val) : Option (Event (Input Val) (Output Val)) :=
  label.2.event

private theorem InfiniteRun.prefix_get? (run : InfiniteRun rules Val readers) {n i : Nat}
    (within : i < n) : (run.prefixLabels n)[i]? = some (run.label i) := by
  have bounded : i < (run.prefixLabels n).length := by simpa [prefixLabels] using within
  rw [List.getElem?_eq_getElem bounded]
  simp [prefixLabels]

private theorem InfiniteRun.prefix_count (run : InfiniteRun rules Val readers) (n i : Nat) (inRange : i ≤ n) :
    (IOA.Word.ofList (run.prefixLabels n)).count observeLabel i =
      (IOA.Word.ofStream run.label).count observeLabel i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, IOA.Word.count_succ, ih (by omega)]
    change _ + (if (((run.prefixLabels n)[i]?).bind observeLabel).isSome then 1 else 0) = _
    rw [run.prefix_get? (by omega)]
    rfl

private theorem InfiniteRun.count_length (run : InfiniteRun rules Val readers) (i : Nat) :
    (IOA.Word.ofStream run.label).count observeLabel i = (observe (run.prefixLabels i)).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, ih, run.prefixLabels_succ]
    cases hv : (run.label i).2.event <;>
      simp [IOA.Word.ofStream, observeLabel, observe, hv]

private theorem InfiniteRun.visible_event_in_packed (run : InfiniteRun rules Val readers) (n : Nat)
    (j : Fin (observe (run.prefixLabels n)).length) :
    ((IOA.Word.ofStream run.label).filterMap observeLabel).get? j.val =
      some ((observe (run.prefixLabels n)).get j) := by
  let physical := IOA.Word.ofList (run.prefixLabels n)
  have selected : (physical.filterMap observeLabel).get? j.val =
      some ((observe (run.prefixLabels n)).get j) := by
    rw [IOA.Word.filterMap_ofList]
    exact List.getElem?_eq_getElem j.isLt
  obtain ⟨i, rank, value⟩ := (IOA.Word.filterMap_get?_iff ..).mp selected
  have bounded : i < n := by
    by_contra! outside
    have length : (run.prefixLabels n).length ≤ i := by simpa [prefixLabels] using outside
    change ((run.prefixLabels n)[i]?).bind observeLabel = some _ at value
    rw [List.getElem?_eq_none length] at value
    cases value
  apply (IOA.Word.filterMap_get?_iff ..).mpr
  refine ⟨i, (run.prefix_count n i bounded.le).symm.trans rank, ?_⟩
  change ((run.prefixLabels n)[i]?).bind observeLabel = some _ at value
  rw [run.prefix_get? bounded] at value
  exact value

/-- The packed infinite observable execution has a single linearization.
The proof uses finite prefix safety and requires no scheduling fairness. -/
private theorem InfiniteRun.packed_linearizable (run : InfiniteRun rules Val readers) {initial : Val}
    (verified : ∀ n, ∃ points : List (Placed (observe (run.prefixLabels n))),
      IntervalWitness (DeterministicStep transition) initial (observe (run.prefixLabels n)) points) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap observeLabel = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  let physical := IOA.Word.ofStream run.label
  obtain ⟨stream, packed⟩ := IOA.Word.filterMap_infinite_of_cofinal physical observeLabel
    (fun lo => by
      obtain ⟨i, after, some⟩ := run.visible_cofinal lo
      refine ⟨i, after, ?_⟩
      cases h : (run.label i).2.event
      · exact (some h).elim
      · simp [physical, IOA.Word.ofStream, observeLabel, h])
  refine ⟨stream, packed, ?_⟩
  apply infiniteIntervalWitness_of_prefixes
  intro n
  have nth : (physical.filterMap observeLabel).get? n = some (stream n) := by rw [packed]; rfl
  obtain ⟨i, rank, event⟩ := (IOA.Word.filterMap_get?_iff ..).mp nth
  let h := observe (run.prefixLabels i)
  have count : n = h.length := rank.symm.trans (run.count_length i)
  have same : h = streamPrefix stream n := by
    apply List.ext_get
    · simp [streamPrefix, count]
    · intro j left right
      have entry := run.visible_event_in_packed i ⟨j, left⟩
      change (physical.filterMap observeLabel).get? j = some (h.get ⟨j, left⟩) at entry
      rw [packed] at entry
      have found : stream j = h.get ⟨j, left⟩ := Option.some.inj entry
      simpa [streamPrefix, List.get_eq_getElem] using found.symm
  obtain ⟨points, witness⟩ := verified i
  exact same ▸ ⟨points, witness⟩

/-- The bounded Boolean Bloom execution has a coherent infinite
linearization. Safety is independent of the wait-freedom premise. -/
theorem InfiniteRun.boolean_infinite_linearizable (run : InfiniteRun boolean Val readers) {initial : Val}
    (initialized : run.state 0 = Protocol.initial boolean initial) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap observeLabel = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  apply run.packed_linearizable
  intro n
  have finite := run.prefixRun n
  rw [initialized] at finite
  exact finite.boolean_finite_linearizable

end

end DistributedAlgorithms.SharedMemory.Bloom
