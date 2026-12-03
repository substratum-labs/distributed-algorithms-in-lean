import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.History
import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Timing

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence

def operationRank : Input Val → Nat
  | .write _ => 0
  | .read => 1

theorem rank_le (input : Input Val) : operationRank input ≤ 1 := by
  cases input <;> simp [operationRank]

theorem rank_of_write {input : Input Val} {v : Val}
    (write : writtenValue input = some v) : operationRank input = 0 := by
  cases input with
  | read => cases write
  | write value => rfl

theorem Record.tag_eq_iff {r w : Record Val} :
    r.tag = w.tag ↔ r.stamp = w.stamp ∧ r.writer = w.writer := by simp [Record.tag]

/-- Compare the tag pair first, placing the write before its reads at
equal tags. Reads with the same tag remain incomparable. -/
def tagOrder (record : Op → Record Val) (input : Op → Input Val) (a b : Op) : Prop :=
  (record a).before (record b) ∨
    ((record a).tag = (record b).tag ∧ operationRank (input a) < operationRank (input b))

theorem tagOrder_irrefl {record : Op → Record Val} {input : Op → Input Val} (a : Op) :
    ¬ tagOrder record input a a := by
  simp [tagOrder, Record.before]

theorem tagOrder_trans {record : Op → Record Val} {input : Op → Input Val} {a b c : Op}
    (ab : tagOrder record input a b) (bc : tagOrder record input b c) :
    tagOrder record input a c := by
  simp only [tagOrder, Record.before, Record.tag_eq_iff] at *
  omega

/-- These assertions are about records emitted by the actual execution.
They suffice to instantiate the general register precedence criterion. -/
structure TagEvidence {Val : Type} (initial : Val) {h : History (Input Val) (Output Val)}
    (ops : List (Chosen h)) (record : Fin ops.length → Record Val) : Prop where
  selection : Selection h ops
  complete : AllCompleted h
  chronological : ∀ {a b}, RealTime h (ops.get a) (ops.get b) →
    (record a).atMost (record b) ∧
      ∀ v, (ops.get b).input = .write v → (record a).before (record b)
  positive : ∀ w v, writtenValue (ops.get w).input = some v → 0 < (record w).stamp
  unique : ∀ a b v w, writtenValue (ops.get a).input = some v →
    writtenValue (ops.get b).input = some w → (record a).tag = (record b).tag → a = b
  ack : ∀ a v, (ops.get a).input = .write v → (ops.get a).output = .ack
  readBack : ∀ r, (ops.get r).input = .read →
    (ops.get r).output = .value (record r).value ∧
      ((record r = .phantom initial) ∨
        ∃ w, writtenValue (ops.get w).input = some (record r).value ∧ record w = record r)

noncomputable def TagEvidence.criterion {Val : Type} {initial : Val} {h : History (Input Val) (Output Val)}
    {ops : List (Chosen h)} {record : Fin ops.length → Record Val}
    (e : TagEvidence initial ops record) : RegisterCriterion initial h ops where
  selection := e.selection
  allCompleted := e.complete
  before := tagOrder record (fun a => (ops.get a).input)
  trans := tagOrder_trans
  irrefl := tagOrder_irrefl
  writeComparable := by
    intro a b value written distinct
    by_cases forward : (record a).before (record b)
    · exact Or.inl (Or.inl forward)
    by_cases backward : (record b).before (record a)
    · exact Or.inr (Or.inl backward)
    have same : (record a).tag = (record b).tag := by
      simp only [Record.before, Record.tag_eq_iff] at *
      omega
    cases operation : (ops.get b).input with
    | read =>
      refine Or.inl (Or.inr ⟨same, ?_⟩)
      change operationRank (ops.get a).input < operationRank (ops.get b).input
      rw [rank_of_write written, operation]
      exact Nat.zero_lt_one
    | write payload =>
      exact (distinct (e.unique a b value payload written (by rw [operation]; rfl) same)).elim
  realTimeCompatible := by
    intro a b reverse before
    obtain ⟨le, writeGt⟩ := e.chronological reverse
    rcases before with smaller | ⟨same, ranks⟩
    · unfold Record.atMost at le
      unfold Record.before at smaller
      omega
    · cases kind : (ops.get a).input with
      | read =>
        have cap := rank_le (ops.get b).input
        change operationRank (ops.get a).input < operationRank (ops.get b).input at ranks
        rw [kind] at ranks
        change 1 < operationRank (ops.get b).input at ranks
        omega
      | write value =>
        have strict := writeGt value kind
        simp only [Record.before, Record.tag_eq_iff] at same strict
        omega
  writeAck := e.ack
  readLatest := by
    intro r read
    obtain ⟨output, initialOrWrite⟩ := e.readBack r read
    refine ⟨(record r).value, output, ?_⟩
    rcases initialOrWrite with initialRecord | ⟨w, wWrites, sameRecord⟩
    · refine Or.inl ⟨by rw [initialRecord]; rfl, ?_⟩
      intro w v written before
      have positive := e.positive w v written
      simp only [tagOrder, initialRecord, Record.before, Record.tag_eq_iff, Record.phantom] at before
      omega
    · have writeFirst : tagOrder record (fun a => (ops.get a).input) w r := by
        refine Or.inr ⟨congrArg Record.tag sameRecord, ?_⟩
        change operationRank (ops.get w).input < operationRank (ops.get r).input
        rw [rank_of_write wWrites, read]
        exact Nat.zero_lt_one
      refine Or.inr ⟨w, wWrites, writeFirst, ?_⟩
      intro a v written earlier
      rcases earlier with strictly | ⟨same, _⟩
      · exact Or.inr (Or.inl (sameRecord.symm ▸ strictly))
      · exact Or.inl (e.unique a w v _ written wWrites (same.trans (congrArg Record.tag sameRecord).symm))

theorem TagEvidence.linearizable {Val : Type} {initial : Val} {h : History (Input Val) (Output Val)}
    {ops : List (Chosen h)} {record : Fin ops.length → Record Val}
    (e : TagEvidence initial ops record) :
    ∃ points : List (Placed h), IntervalWitness (DeterministicStep transition) initial h points := by
  obtain ⟨points, _, result, _⟩ := atomic_register_criterion_witness e.criterion
  exact ⟨points, result⟩

private theorem eq_of_map_nodup {α β : Type} (f : α → β) {xs : List α}
    (distinct : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (same : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons head tail ih =>
    have parts := List.nodup_cons.mp (show (f head :: tail.map f).Nodup from distinct)
    rcases List.mem_cons.mp ha with aHead | aTail
    · subst a
      rcases List.mem_cons.mp hb with bHead | bTail
      · exact bHead.symm
      · exact (parts.1 (List.mem_map.mpr ⟨b, bTail, same.symm⟩)).elim
    · rcases List.mem_cons.mp hb with bHead | bTail
      · subst b
        exact (parts.1 (List.mem_map.mpr ⟨a, aTail, same⟩)).elim
      · exact ih parts.2 aTail bTail

private theorem Move.invoke_port {s t : State m readers Val} {p key input}
    (move : Move p s (.external (.invoke key input)) t) :
    key.process = p.val ∧ allowed m p input := by
  cases move with
  | invoke _ role => exact ⟨rfl, role⟩

private theorem Move.reply_role {s t : State m readers Val} {p k out}
    (move : Move p s (.external (.respond k out)) t) {log}
    (evidence : ReplyEvidence m p (s.key p) (s.cell p p) log (s.phase p)) :
    k.process = p.val ∧ (p.val < m ↔ out = .ack) := by
  obtain ⟨key, ready, _⟩ := move.reply_uses_diagonal
  rw [ready] at evidence
  refine ⟨congrArg Key.process key, ?_⟩
  cases out with
  | ack => exact ⟨fun _ => rfl, fun _ => evidence.1⟩
  | value v =>
    change m ≤ p.val ∧ _ = _ at evidence
    exact ⟨fun small => (Nat.not_lt_of_ge evidence.1 small).elim, fun no => by cases no⟩

private theorem actualCalls_member {word : List (Label n Val)} {key : Key} {input : Input Val}
    (present : (key, input) ∈ actualCalls word) :
    ∃ i : Fin word.length, (word.get i).2 = .external (.invoke key input) := by
  obtain ⟨label, listed, actual⟩ := List.mem_flatMap.mp present
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp listed
  refine ⟨i, ?_⟩
  change (key, input) ∈ (word.get i).2.call at actual
  generalize (word.get i).2 = action at actual ⊢
  cases action with
  | load | store => simp [Access.call] at actual
  | external e =>
    cases e with
    | respond => simp [Access.call] at actual
    | invoke k v =>
      simp only [Access.call, List.mem_singleton] at actual
      cases actual
      rfl

variable {m readers : Nat} {Val : Type} {word : List (Label (m + readers) Val)}

abbrev Visible (word : List (Label n Val)) := Projection (fun label => label.2.visible) word

private theorem Visible.external {p : Visible word} {i : Fin (visibleHistory word).length}
    {e : Event (Input Val) (Output Val)} (event : (visibleHistory word).get i = e) :
    (word.get (p.index i)).2 = .external e :=
  (visible_event_iff (p.index i)).mp ((p.event i).trans (congrArg some event))

private theorem Visible.coversExternal {p : Visible word} {i : Fin word.length}
    {event : Event (Input Val) (Output Val)}
    (actual : (word.get i).2 = .external event) :
    ∃ j : Fin (visibleHistory word).length, (visibleHistory word).get j = event := by
  have emitted := (visible_event_iff i).mpr actual
  obtain ⟨j, same⟩ := p.covers i event emitted
  have found := p.event j
  rw [same, emitted] at found
  exact ⟨j, (Option.some.inj found).symm⟩

structure ActualCalls (word : List (Label n Val)) (ops : List (Chosen (visibleHistory word))) where
  projection : Visible word
  reply : Fin ops.length → Fin (visibleHistory word).length
  valid : ∀ a : Fin ops.length, (ops.get a).Valid
  response : ∀ a, (ops.get a).response = some (reply a)

namespace ActualCalls

variable {initial : Val} {t : State m readers Val}
variable {ops : List (Chosen (visibleHistory word))} (calls : ActualCalls word ops)

def invocationPos (a : Fin ops.length) : Fin word.length :=
  calls.projection.index (ops.get a).invocation

def replyPos (a : Fin ops.length) : Fin word.length :=
  calls.projection.index (calls.reply a)

def actor (a : Fin ops.length) : Fin (m + readers) :=
  (word.get (calls.replyPos a)).1

def record (trace : Positions (State.start initial) t word) (a : Fin ops.length) : Record Val :=
  (trace.state (calls.replyPos a).val).cell (calls.actor a) (calls.actor a)

theorem observedInvocation (a : Fin ops.length) :
    (word.get (calls.invocationPos a)).2 = .external (.invoke (ops.get a).key (ops.get a).input) :=
  calls.projection.external (calls.valid a).1

theorem responseEvent (a : Fin ops.length) :
    (visibleHistory word).get (calls.reply a) = .respond (ops.get a).key (ops.get a).output := by
  have valid := (calls.valid a).2
  rw [calls.response a] at valid
  exact valid.2

theorem observedReply (a : Fin ops.length) :
    (word.get (calls.replyPos a)).2 = .external (.respond (ops.get a).key (ops.get a).output) :=
  calls.projection.external (calls.responseEvent a)

theorem physicalWindow (a : Fin ops.length) : calls.invocationPos a < calls.replyPos a := by
  have valid := (calls.valid a).2
  rw [calls.response a] at valid
  exact calls.projection.mono valid.1

theorem invocationRole (trace : Positions (State.start initial) t word) (a : Fin ops.length) :
    (ops.get a).key.process = (word.get (calls.invocationPos a)).1.val ∧
      allowed m (word.get (calls.invocationPos a)).1 (ops.get a).input := by
  have step := trace.step (calls.invocationPos a).val (calls.invocationPos a).isLt
  rw [← List.get_eq_getElem, calls.observedInvocation a] at step
  exact step.invoke_port

theorem replyRole (trace : Positions (State.start initial) t word) (a : Fin ops.length) :
    (ops.get a).key.process = (calls.actor a).val ∧
      ((calls.actor a).val < m ↔ (ops.get a).output = .ack) := by
  let i := calls.replyPos a
  have step := trace.step i.val i.isLt
  change Move (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
  rw [calls.observedReply a] at step
  exact step.reply_role ((trace.audit i.val i.isLt.le).replies _)

include calls in
theorem write_ack (trace : Positions (State.start initial) t word)
    (a : Fin ops.length) (v : Val) (write : (ops.get a).input = .write v) :
    (ops.get a).output = .ack := by
  obtain ⟨owner, allowed⟩ := calls.invocationRole trace a
  obtain ⟨destination, role⟩ := calls.replyRole trace a
  rw [write] at allowed
  change (word.get (calls.invocationPos a)).1.val < m at allowed
  rw [← owner, destination] at allowed
  exact role.mp allowed

theorem actualOrigin (trace : Positions (State.start initial) t word) (a : Fin ops.length) :
    ((ops.get a).output = .ack ∧ ((ops.get a).key, calls.record trace a) ∈ trace.mints word.length) ∨
      ∃ v, (ops.get a).output = .value v ∧ (calls.record trace a).value = v ∧
        Known initial (trace.mints word.length) (calls.record trace a) :=
  trace.reply_origin (calls.replyPos a).val (calls.replyPos a).isLt (calls.observedReply a)

theorem from_write (trace : Positions (State.start initial) t word)
    {a : Fin ops.length} {v : Val} (written : writtenValue (ops.get a).input = some v) :
    ((ops.get a).key, calls.record trace a) ∈ trace.mints word.length := by
  have input : (ops.get a).input = .write v := by
    cases e : (ops.get a).input <;> simp_all [writtenValue]
  rcases calls.actualOrigin trace a with minted | ⟨read, returned, _⟩
  · exact minted.2
  · rw [calls.write_ack trace a v input] at returned
    cases returned

include calls in
theorem key_injective (selection : Selection (visibleHistory word) ops) :
    Function.Injective fun a : Fin ops.length => (ops.get a).key := by
  intro a b same
  have ia := (calls.valid a).1
  have ib := (calls.valid b).1
  have equal : (ops.get a).invocation = (ops.get b).invocation := by
    apply selection.1.1
    · rw [ia, ib]
      exact same
    · rw [ia, ib]
      rfl
  have len := List.length_map (f := @Chosen.invocation _ _ (visibleHistory word)) (as := ops)
  have mapped : (ops.map Chosen.invocation).get (a.cast len.symm) =
      (ops.map Chosen.invocation).get (b.cast len.symm) := by simpa using equal
  have castEq := congrArg Fin.val (selection.2.2.1.injective_get mapped)
  exact Fin.ext castEq

theorem chronological (trace : Positions (State.start initial) t word)
    (wf : WellFormed (visibleHistory word)) {a b : Fin ops.length}
    (time : RealTime (visibleHistory word) (ops.get a) (ops.get b)) :
    (calls.record trace a).atMost (calls.record trace b) ∧
    ∀ v, (ops.get b).input = .write v → (calls.record trace a).before (calls.record trace b) := by
  obtain ⟨r, seen, earlier⟩ := time
  have same : r = calls.reply a := by
    apply wf.1
    · rw [calls.responseEvent a]
      exact seen.1
    · rw [calls.responseEvent a]
      exact seen.2
  subst r
  have earlierPhysical := calls.projection.mono earlier
  have window := calls.physicalWindow b
  have owner := (calls.invocationRole trace b).1
  have replyOwner := (calls.replyRole trace b).1
  have samePort : (word.get (calls.invocationPos b)).1 = calls.actor b :=
    Fin.ext (owner.symm.trans replyOwner)
  have result := trace.tag_real_time earlierPhysical window (calls.replyPos b).isLt
    (calls.observedReply a) (calls.observedInvocation b) (calls.observedReply b) samePort
  exact ⟨result.1, fun v write => result.2 (calls.write_ack trace b v write)⟩

theorem read_back (trace : Positions (State.start initial) t word)
    (covers : ∀ i : Fin (visibleHistory word).length,
      ((visibleHistory word).get i).isInvocation = true → ∃ a ∈ ops, a.invocation = i)
    (r : Fin ops.length) (read : (ops.get r).input = .read) :
    (ops.get r).output = .value (calls.record trace r).value ∧
    ((calls.record trace r = .phantom initial) ∨ ∃ w,
      writtenValue (ops.get w).input = some (calls.record trace r).value ∧
        calls.record trace w = calls.record trace r) := by
  rcases calls.actualOrigin trace r with ⟨ack, _⟩ | ⟨value, output, equality, known⟩
  · obtain ⟨key, role⟩ := calls.invocationRole trace r
    obtain ⟨replyKey, replyRole⟩ := calls.replyRole trace r
    have writer := replyRole.mpr ack
    rw [read] at role
    change m ≤ (word.get (calls.invocationPos r)).1.val at role
    rw [← key, replyKey] at role
    omega
  · refine ⟨by rw [output, equality], ?_⟩
    rcases known with initialTag | ⟨key, source⟩
    · exact Or.inl initialTag
    · apply Or.inr
      have audit := trace.audit word.length (Nat.le_refl _)
      have spoken := audit.calls.minted _ source
      rw [List.take_length] at spoken
      obtain ⟨physical, emitted⟩ := actualCalls_member spoken
      obtain ⟨i, invoke⟩ := calls.projection.coversExternal emitted
      obtain ⟨chosen, member, position⟩ := covers i (by rw [invoke]; rfl)
      obtain ⟨w, rfl⟩ := List.mem_iff_get.mp member
      have actual := (calls.valid w).1
      rw [position, invoke] at actual
      have pair := Event.invoke.inj actual
      have written : writtenValue (ops.get w).input = some (calls.record trace r).value := by
        rw [← pair.2]
        rfl
      have writeMint := calls.from_write trace written
      have same := eq_of_map_nodup Prod.fst audit.uniqueKeys writeMint source pair.1.symm
      exact ⟨w, written, congrArg Prod.snd same⟩

theorem evidence (trace : Positions (State.start initial) t word)
    (selection : Selection (visibleHistory word) ops)
    (complete : AllCompleted (visibleHistory word))
    (covers : ∀ i : Fin (visibleHistory word).length,
      ((visibleHistory word).get i).isInvocation = true → ∃ a ∈ ops, a.invocation = i) :
    TagEvidence initial ops (calls.record trace) := by
  have audit := trace.audit word.length (Nat.le_refl _)
  refine ⟨selection, complete, calls.chronological trace selection.1, ?_, ?_,
    calls.write_ack trace, calls.read_back trace covers⟩
  · intro w v written
    exact (audit.mintAudit.own _ (calls.from_write trace written)).2
  · intro a b v w aw bw same
    have sameMint := eq_of_map_nodup (fun m : Mint Val => m.2.tag) audit.mintAudit.distinct
      (calls.from_write trace aw) (calls.from_write trace bw) same
    exact calls.key_injective selection (congrArg Prod.fst sameMint)

end ActualCalls

/-- Every completed finite execution of the actual row/column protocol
has an atomic read/write-register interval witness. -/
theorem Run.completed_linearizable {initial : Val} {t : State m readers Val}
    (run : Run (State.start initial) word t) (idle : ∀ p, t.phase p = .idle) :
    ∃ points : List (Placed (visibleHistory word)),
      IntervalWitness (DeterministicStep transition) initial (visibleHistory word) points := by
  classical
  have wf : WellFormed (visibleHistory word) := run.wellFormed
  have complete : AllCompleted (visibleHistory word) := run.allCompleted idle
  let ops := callsOfReplies wf
  have selection := callsOfReplies_selection wf
  obtain ⟨trace⟩ := run.positions
  obtain ⟨proj⟩ := projection_exists (fun label : Label (m + readers) Val => label.2.visible) word
  have response (a : Fin ops.length) := callsOfReplies_response wf (ops.get a) (List.get_mem _ _)
  let calls : ActualCalls word ops :=
    ⟨proj, fun a => Classical.choose (response a),
      fun a => selection.2.1 _ (List.get_mem _ _), fun a => Classical.choose_spec (response a)⟩
  exact (calls.evidence trace selection complete (callsOfReplies_cover wf complete)).linearizable

/-- The actual finite projection is atomic even if its cut leaves calls
pending. Drain all pending ports without starting new calls, then
restrict the resulting interval witness to the original prefix. -/
theorem Run.finite_linearizable {initial : Val} {t : State m readers Val}
    (run : Run (State.start initial) word t) :
    ∃ points : List (Placed (visibleHistory word)),
      IntervalWitness (DeterministicStep transition) initial (visibleHistory word) points := by
  obtain ⟨suffix, done, drains, idle, _⟩ := Run.drain_ports (List.finRange (m + readers)) t
  have allIdle : ∀ p, done.phase p = .idle := fun p => idle p (List.mem_finRange p)
  obtain ⟨points, witness⟩ := (run.append drains).completed_linearizable allIdle
  obtain ⟨limited, restricted⟩ := intervalWitness_take witness (visibleHistory word).length
  have same : (visibleHistory (word ++ suffix)).take (visibleHistory word).length =
      visibleHistory word := by simp [visibleHistory]
  exact same ▸ ⟨limited, restricted⟩

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch
