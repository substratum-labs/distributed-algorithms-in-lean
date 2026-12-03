import DistributedAlgorithms.SharedMemory.SnapshotRegister.CoreHistory

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister

open AtomicHistory RegisterPrecedence

namespace ChosenEffect

variable {initial : Val} {t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := State.start initial) (t := t) word}
variable {projection : Visible word} {op : Chosen (observe word)}
variable (e : ChosenEffect trace projection op)

theorem reply_is_event :
    (observe word).get e.reply = .respond op.key op.output := by
  have physical := projection.emitted e.reply
  rw [← e.replyIndex, e.span.replyAction] at physical
  exact (Action.external.inj physical).symm

theorem write_record {value : Val} (written : writtenValue op.input = some value) :
    ∃ p : Fin writers, e.owner = .inl p ∧ word.get e.access = (.inl p, .update p) ∧
      op.output = .ack ∧ ((trace.state (e.access.val + 1)).slots p).value = value ∧
      e.record = slotRecord p ((trace.state (e.access.val + 1)).slots p) ∧
      ∀ q, VersionLT (version q ((trace.state e.span.issued.val).slots q))
        (version p ((trace.state (e.access.val + 1)).slots p)) := by
  rcases e.kind with ⟨p, stored, own, input, label, ack, valueEq, record, later⟩ |
    ⟨_, _, input, _⟩
  · rw [input] at written
    have equal := Option.some.inj written
    exact ⟨p, own, label, ack, valueEq.trans equal, record, later⟩
  · rw [input] at written
    cases written

theorem read_record (read : op.input = .read) :
    e.record = (trace.state e.access.val).currentRecord ∧ op.output = .value e.record.value := by
  rcases e.kind with ⟨_, _, _, input, _⟩ | ⟨_, _, _, _, record, result⟩
  · rw [read] at input
    cases input
  · exact ⟨record, result⟩

theorem precedes {op2 : Chosen (observe word)} (later : ChosenEffect trace projection op2)
    (wf : WellFormed (observe word)) (ordering : RealTime (observe word) op op2) :
    e.record.atMost later.record ∧ ∀ v, op2.input = .write v → e.record.before later.record := by
  obtain ⟨r, response, earlier⟩ := ordering
  have replyId : r = e.reply := by
    apply wf.1
    · rw [e.reply_is_event]; exact response.1
    · rw [e.reply_is_event]; exact response.2
  subst r
  have physical : e.span.answered < later.span.issued := by
    rw [e.replyIndex, later.invocationIndex]
    exact projection.mono earlier
  let start := trace.state later.span.issued.val
  have baseline : e.record.atMost start.currentRecord := by
    rcases e.kind with ⟨p, _, _, _, _, _, _, record, _⟩ | ⟨_, _, _, _, record, _⟩
    · rw [record]
      have after : e.access.val + 1 ≤ later.span.issued.val :=
        (Nat.succ_le_of_lt e.beforeReply).trans physical.le
      exact VitanyiAwerbuch.Record.atMost_trans
        (trace.slot_nondecreasing_at after later.span.issued.isLt.le p)
        (start.slotRecord_atMost_current p)
    · rw [record]
      have after : e.access.val ≤ later.span.issued.val :=
        e.beforeReply.le.trans physical.le
      exact trace.current_nondecreasing_at after later.span.issued.isLt.le
  have strict {value : Val} (written : writtenValue op2.input = some value) :
      e.record.before later.record := by
    obtain ⟨p, own, label, ack, result, record, grows⟩ := later.write_record written
    have positive := Nat.zero_lt_of_lt p.isLt
    have maxLt : start.currentRecord.before later.record := by
      rw [record, State.currentRecord, dite_eq_left positive]
      exact slotRecord_before_of_versionLT (grows _) (trace.real_at later.access label)
    unfold VitanyiAwerbuch.Record.atMost VitanyiAwerbuch.Record.before at *
    omega
  constructor
  · cases result : op2.input with
    | read =>
      rw [(later.read_record result).1]
      exact VitanyiAwerbuch.Record.atMost_trans baseline
        (trace.current_nondecreasing_at later.afterInvocation.le later.access.isLt.le)
    | write v =>
      exact VitanyiAwerbuch.Record.atMost_of_before (strict (by rw [result]; rfl))
  · intro v written
    exact strict (by rw [written]; rfl)

end ChosenEffect


namespace Complete

variable {initial : Val} {t : State writers readers Val} {word : List (Label writers readers Val)}
variable {trace : Positions (s := State.start initial) (t := t) word}
variable {projection : Visible word} {ops : List (Chosen (observe word))}
variable (eff : (a : Fin ops.length) → ChosenEffect trace projection (ops.get a))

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
theorem unique (selection : Selection (observe word) ops)
    (a b : Fin ops.length) (v w : Val)
    (wa : writtenValue (ops.get a).input = some v) (wb : writtenValue (ops.get b).input = some w)
    (same : (eff a).record.tag = (eff b).record.tag) : a = b := by
  obtain ⟨p, pa, first, _, _, ra, _⟩ := (eff a).write_record wa
  obtain ⟨q, qb, second, _, _, rb, _⟩ := (eff b).write_record wb
  rw [ra, rb] at same
  have accessEq : (eff a).access = (eff b).access := by
    rcases lt_trichotomy (eff a).access (eff b).access with earlier | samePos | later
    · exact (trace.unequal_publications_at first second earlier same).elim
    · exact samePos
    · exact (trace.unequal_publications_at second first later same.symm).elim
  have samePort : (eff a).owner = (eff b).owner := by
    rw [pa, qb]
    rw [accessEq, second] at first
    exact (congrArg Prod.fst first).symm
  have ak := (eff a).span.key_in_window _ (eff a).afterInvocation.le (eff a).beforeReply.le
  have bk := (eff b).span.key_in_window _ (eff b).afterInvocation.le (eff b).beforeReply.le
  rw [accessEq, samePort] at ak
  exact selected_key_injective selection (ak.symm.trans bk)

include eff in
private theorem publication_covered (selection : Selection (observe word) ops)
    (covers : ∀ i : Fin (observe word).length, ((observe word).get i).isInvocation = true →
      ∃ a ∈ ops, a.invocation = i)
    (idle : ∀ p, t.instructions p = 0) (k : Fin word.length) (w : Fin writers)
    (publication : word.get k = (.inl w, .update w)) :
    ∃ a : Fin ops.length, (eff a).record = slotRecord w ((trace.state (k.val + 1)).slots w) ∧
      writtenValue (ops.get a).input = some ((trace.state (k.val + 1)).slots w).value := by
  have hidden : (word.get k).2.event = none := by rw [publication]; rfl
  have starts (p : Port writers readers) : (trace.state 0).cursor p = 0 := by
    rw [trace.first]
    exact State.cursor_start initial p
  obtain ⟨input, out, span, prior, later⟩ := trace.span_of_internal k hidden starts idle
  obtain ⟨i, beforePos, invocation⟩ := projection.cover span.invokeAction
  obtain ⟨j, afterPos, response⟩ := projection.cover span.replyAction
  obtain ⟨op, present, invokeId⟩ := covers i (by rw [invocation]; rfl)
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp present
  let e := eff a
  have issuedEq : e.span.issued = span.issued := by
    rw [e.invocationIndex, invokeId, beforePos]
  have realKey := (selection.2.1 (ops.get a) present).1
  rw [invokeId, invocation] at realKey
  have keyEq := (Event.invoke.inj realKey).1
  have sameReply : e.reply = j := by
    apply selection.1.1
    · rw [e.reply_is_event, response]; exact keyEq.symm
    · rw [e.reply_is_event, response]; rfl
  have answeredEq : e.span.answered = span.answered := by
    rw [e.replyIndex, sameReply, afterPos]
  have ownK : (word.get k).1 = e.owner := by
    have owner := e.span.invokeOwner
    rw [issuedEq, span.invokeOwner] at owner
    exact owner
  have isWriter : e.owner = .inl w := by rw [publication] at ownK; exact ownK.symm
  rcases e.kind with ⟨p, value, owner, inputEq, actual, _, result, record, _⟩ |
    ⟨r, owner, _, _, _, _⟩
  · have creditK := (trace.publication_credit (i := k) (congrArg Prod.snd publication)).2
    have creditAccess := (trace.publication_credit (i := e.access) (congrArg Prod.snd actual)).2
    have same : e.access = k := by
      apply e.span.effect_unique (Nat.succ_le_of_lt e.afterInvocation) e.beforeReply
        (by rw [issuedEq]; exact Nat.succ_le_of_lt prior) (by rwa [answeredEq])
        (by rw [actual, owner]) ownK (by rwa [owner]) (by rwa [isWriter])
    have port : p = w := Sum.inl.inj (owner.symm.trans isWriter)
    rw [same, port] at record result
    exact ⟨a, record, by rw [inputEq, result]; rfl⟩
  · rw [isWriter] at owner
    cases owner

include eff in
theorem read_back (selection : Selection (observe word) ops)
    (covers : ∀ i : Fin (observe word).length, ((observe word).get i).isInvocation = true →
      ∃ a ∈ ops, a.invocation = i)
    (idle : ∀ p, t.instructions p = 0) (a : Fin ops.length) (read : (ops.get a).input = .read) :
    (ops.get a).output = .value (eff a).record.value ∧
      ((eff a).record = .phantom initial ∨
        ∃ w, writtenValue (ops.get w).input = some (eff a).record.value ∧ (eff w).record = (eff a).record) := by
  obtain ⟨record, reply⟩ := (eff a).read_record read
  refine ⟨reply, ?_⟩
  rw [record]
  rcases trace.source_at (eff a).access.val (eff a).access.isLt.le with phantom |
    ⟨k, _, w, publication, source⟩
  · exact Or.inl phantom
  · obtain ⟨b, writeRecord, written⟩ := publication_covered eff selection covers idle k w publication
    rw [source]
    exact Or.inr ⟨b, written, writeRecord⟩

end Complete

/-- The actual initialized snapshot-register execution implements a
linearizable register when all callers have completed. -/
theorem Run.completed_linearizable {initial : Val} {t : State writers readers Val} {word}
    (run : Run (State.start initial) word t) (idle : ∀ p, t.instructions p = 0) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  classical
  obtain ⟨trace⟩ := run.positions
  obtain ⟨projection⟩ := projection_exists (fun label : Label writers readers Val => label.2.event) word
  have wf := run.wellFormed
  have complete := run.complete idle
  let ops := VitanyiAwerbuch.callsOfReplies wf
  have selection := VitanyiAwerbuch.callsOfReplies_selection wf
  have covers := VitanyiAwerbuch.callsOfReplies_cover wf complete
  have effects (a : Fin ops.length) : Nonempty (ChosenEffect trace projection (ops.get a)) := by
    have present : ops.get a ∈ ops := List.get_mem _ _
    obtain ⟨reply, found⟩ := VitanyiAwerbuch.callsOfReplies_response wf (ops.get a) present
    exact ChosenEffect.exists_of_valid trace projection _ (selection.2.1 _ present) reply found
  let eff (a : Fin ops.length) := Classical.choice (effects a)
  have evidence : VitanyiAwerbuch.TagEvidence initial ops (fun a => (eff a).record) := by
    refine ⟨selection, complete, fun time => (eff _).precedes (eff _) wf time, ?_,
      Complete.unique eff selection, ?_, Complete.read_back eff selection covers idle⟩
    · intro a value written
      obtain ⟨writer, _, label, _, _, record, _⟩ := (eff a).write_record written
      rw [record]
      exact normalizeVersion_publication_pos (trace.real_at (eff a).access label)
    · intro a value written
      obtain ⟨_, _, _, ack, _, _, _⟩ := (eff a).write_record (value := value) (by rw [written]; rfl)
      exact ack
  exact evidence.linearizable

theorem Run.finite_linearizable {initial : Val} {t : State writers readers Val} {word}
    (run : Run (State.start initial) word t) :
    ∃ points : List (Placed (observe word)),
      IntervalWitness (DeterministicStep transition) initial (observe word) points := by
  classical
  obtain ⟨suffix, endState, drain, allIdle, _⟩ := Run.drain_ports
    (Finset.univ : Finset (Port writers readers)).toList t
  obtain ⟨points, witness⟩ := (run.append drain).completed_linearizable
    (fun p => allIdle p (by simp))
  obtain ⟨limit, restricted⟩ := intervalWitness_take witness (observe word).length
  have same : (observe (word ++ suffix)).take (observe word).length = observe word := by simp [observe]
  exact same ▸ ⟨limit, restricted⟩

theorem InfiniteRun.infinite_linearizable (run : InfiniteRun writers readers Val) {initial : Val}
    (initialized : run.state 0 = State.start initial) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap (fun label => label.2.event) = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  apply run.packed_linearizable
  intro n
  have prefixRun := run.prefixRun n
  rw [initialized] at prefixRun
  exact prefixRun.finite_linearizable


end DistributedAlgorithms.SharedMemory.SnapshotRegister
