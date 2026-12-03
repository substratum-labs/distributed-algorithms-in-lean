import DistributedAlgorithms.SharedMemory.RegisterPrecedence.DownsetReplay

namespace DistributedAlgorithms.SharedMemory.RegisterPrecedence

open AtomicHistory

variable {Op Val : Type} [DecidableEq Op]

/-- Completed operations in an observable register stream. Payloads and
indices are required to agree with the actual events. -/
structure CompleteCalls (stream : Nat → Event (Input Val) (Output Val)) where
  interval : Op → Interval
  key : Op → Key
  input : Op → Input Val
  output : Op → Output Val
  uniqueInvocation : Function.Injective fun a => (interval a).invoke
  invoked : ∀ a, stream (interval a).invoke = .invoke (key a) (input a)
  replied : ∀ a, stream (interval a).reply = .respond (key a) (output a)
  covers : ∀ r k v, stream r = .respond k v → ∃ a, (interval a).reply = r

private theorem prefix_get {stream : Nat → Event (Input Val) (Output Val)} {n : Nat}
    (i : Fin (streamPrefix stream n).length) : (streamPrefix stream n).get i = stream i.val := by
  rw [List.get_eq_getElem]
  exact List.getElem_ofFn _

private theorem prefix_well_formed {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (n : Nat) : WellFormed (streamPrefix stream n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j key kind
    simp only [prefix_get] at key kind
    exact Fin.ext (wf.1 _ _ key kind)
  · intro r response
    simp only [prefix_get] at response
    obtain ⟨i, earlier, key, invocation⟩ := wf.2.1 _ response
    exact ⟨⟨i, earlier.trans r.isLt⟩, earlier, by simpa only [prefix_get] using key,
      by simpa only [prefix_get] using invocation⟩
  · intro i j precedes
    simp only [prefix_get] at precedes
    obtain ⟨r, lo, hi, key, response⟩ := wf.2.2 i.val j.val precedes
    refine ⟨⟨r, hi.trans j.isLt⟩, lo, hi, ?_⟩
    simp only [ObservedResponse, prefix_get]
    exact ⟨key, response⟩

private def CutCalls {stream : Nat → Event (Input Val) (Output Val)}
    {calls : CompleteCalls (Op := Op) stream} (t : Timing calls.interval) (n : Nat) :=
  {a : Op // t.cut a ≤ n}

private theorem finite_cut_calls {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) (n : Nat) :
    Finite (CutCalls t n) := by
  let position (a : CutCalls t n) : Fin n :=
    ⟨(calls.interval a.val).invoke, (t.cut_after_invocation _).trans_le a.property⟩
  apply Finite.of_injective position
  intro a b equal
  exact Subtype.ext (calls.uniqueInvocation (congrArg Fin.val equal))

private noncomputable def operationsAtCut {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) (n : Nat) : List Op := by
  letI := finite_cut_calls calls t n
  letI := Fintype.ofFinite (CutCalls t n)
  let fromCut : CutCalls t n ↪ Op := ⟨Subtype.val, Subtype.val_injective⟩
  exact t.sort (Finset.univ.map fromCut).toList

private theorem mem_operationsAtCut {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) {n : Nat} {a : Op} :
    a ∈ operationsAtCut calls t n ↔ t.cut a ≤ n := by
  unfold operationsAtCut
  rw [(t.sort_perm _).mem_iff]
  simp only [Finset.mem_toList, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ x : CutCalls t n, x.val = a) ↔ t.cut a ≤ n
  exact ⟨fun ⟨x, eq⟩ => eq ▸ x.property, fun h => ⟨⟨a, h⟩, rfl⟩⟩

private theorem operationsAtCut_nodup {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) (n : Nat) :
    (operationsAtCut calls t n).Nodup := by
  unfold operationsAtCut
  exact (t.sort_perm _).nodup_iff.mpr (Finset.nodup_toList _)

private theorem operationsAtCut_sorted {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) (n : Nat) :
    (operationsAtCut calls t n).Pairwise t.linearBefore := by
  unfold operationsAtCut
  exact t.sort_pairwise calls.uniqueInvocation (Finset.nodup_toList _)

private theorem operationsAtCut_closed {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) {n : Nat}
    {a b : Op} (included : a ∈ operationsAtCut calls t n) (prior : t.before b a) :
    b ∈ operationsAtCut calls t n :=
  (mem_operationsAtCut calls t).mpr ((t.cuts_nondecreasing prior).trans ((mem_operationsAtCut calls t).mp included))

omit [DecidableEq Op] in
private theorem CompleteCalls.disjoint_positions {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) {a b : Op} :
    (calls.interval a).invoke ≠ (calls.interval b).reply := by
  intro same
  have begins := calls.invoked a
  rw [same, calls.replied b] at begins
  cases begins

private def prefixIndex {stream : Nat → Event (Input Val) (Output Val)} {n i : Nat} (bound : i < n) :
    Fin (streamPrefix stream n).length :=
  ⟨i, by simpa [streamPrefix] using bound⟩

private def choosePrefix {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) {n : Nat} (positive : 0 < n) (a : Op) :
    Chosen (streamPrefix stream n) where
  key := calls.key a
  input := calls.input a
  output := calls.output a
  invocation := if h : (calls.interval a).invoke < n then prefixIndex h else prefixIndex positive
  response := if h : (calls.interval a).reply < n then some (prefixIndex h) else none

omit [DecidableEq Op] in
private theorem choosePrefix_invocation {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) {n : Nat} (positive : 0 < n) {a : Op}
    (visible : (calls.interval a).invoke < n) :
    (choosePrefix calls positive a).invocation = prefixIndex visible := by
  simp [choosePrefix, visible]

omit [DecidableEq Op] in
private theorem choosePrefix_valid {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (calls : CompleteCalls (Op := Op) stream) {n : Nat}
    (positive : 0 < n) {a : Op} (visible : (calls.interval a).invoke < n) :
    (choosePrefix calls positive a).Valid := by
  constructor
  · rw [choosePrefix_invocation calls positive visible, prefix_get]
    exact calls.invoked a
  · by_cases replyInside : (calls.interval a).reply < n
    · have atIndex : (choosePrefix calls positive a).response = some (prefixIndex replyInside) := by
        simp [choosePrefix, replyInside]
      rw [atIndex, choosePrefix_invocation calls positive visible]
      exact ⟨(calls.interval a).endsLater, (prefix_get _).trans (calls.replied a)⟩
    · have absent : (choosePrefix calls positive a).response = none := by simp [choosePrefix, replyInside]
      rw [absent]
      intro r response
      obtain ⟨key, kind⟩ := response
      rw [prefix_get] at key kind
      have original := calls.replied a
      have sameKey : (stream r.val).key = (stream (calls.interval a).reply).key := by
        rw [original]
        exact key
      have sameKind : (stream r.val).isInvocation = (stream (calls.interval a).reply).isInvocation := by
        rw [original]
        exact kind
      have index := wf.1 r.val (calls.interval a).reply sameKey sameKind
      have inside : r.val < n := by simpa [streamPrefix] using r.isLt
      exact replyInside (index ▸ inside)

private theorem choosePrefix_window {stream : Nat → Event (Input Val) (Output Val)}
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) {n : Nat}
    (positive : 0 < n) {a : Op} (cut : t.cut a ≤ n) : InWindow (choosePrefix calls positive a, t.cut a) := by
  have invocation := t.cut_after_invocation a
  have invokeBound := invocation.trans_le cut
  constructor
  · change (choosePrefix calls positive a).invocation.val + 1 ≤ t.cut a
    rw [choosePrefix_invocation calls positive invokeBound]
    exact invocation
  · change t.cut a ≤ (choosePrefix calls positive a).upper
    by_cases replyInside : (calls.interval a).reply < n
    · simpa [Chosen.upper, choosePrefix, replyInside, prefixIndex] using
        t.cut_before_response calls.disjoint_positions a
    · simpa [Chosen.upper, choosePrefix, replyInside, streamPrefix] using cut

private theorem effects_select_prefix {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval)
    {n : Nat} (positive : 0 < n) :
    Selection (streamPrefix stream n) ((operationsAtCut calls t n).map (choosePrefix calls positive)) := by
  let ops := operationsAtCut calls t n
  let choose := choosePrefix calls positive
  refine ⟨prefix_well_formed wf n, ?_, ?_, ?_⟩
  · intro a listed
    obtain ⟨op, member, rfl⟩ := List.mem_map.mp listed
    exact choosePrefix_valid wf calls positive
      ((t.cut_after_invocation op).trans_le ((mem_operationsAtCut calls t).mp member))
  · change ((ops.map choose).map Chosen.invocation).Nodup
    rw [List.map_map]
    apply (operationsAtCut_nodup calls t n).map_on
    intro a ha b hb same
    have aBound := (t.cut_after_invocation a).trans_le ((mem_operationsAtCut calls t).mp ha)
    have bBound := (t.cut_after_invocation b).trans_le ((mem_operationsAtCut calls t).mp hb)
    change (choosePrefix calls positive a).invocation = (choosePrefix calls positive b).invocation at same
    rw [choosePrefix_invocation calls positive aBound, choosePrefix_invocation calls positive bBound] at same
    exact calls.uniqueInvocation (congrArg Fin.val same)
  · intro r response
    have index : r.val < n := by simpa [streamPrefix] using r.isLt
    simp only [prefix_get] at response
    cases label : stream r.val with
    | invoke key input => simp [label, Event.isInvocation] at response
    | respond key out =>
      obtain ⟨a, atReply⟩ := calls.covers r.val key out label
      have included := (mem_operationsAtCut calls t).mpr
        ((t.cut_before_response calls.disjoint_positions a).trans (atReply ▸ index.le))
      have actual : (choosePrefix calls positive a).response = some r := by
        unfold choosePrefix
        have bound : (calls.interval a).reply < n := atReply ▸ index
        rw [dite_eq_left bound]
        exact congrArg some (Fin.ext atReply)
      exact List.mem_map.mpr ⟨choose a, List.mem_map.mpr ⟨a, included, rfl⟩, actual⟩


private theorem prefix_zero_witness {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (initial : Val) :
    IntervalWitness (DeterministicStep transition) initial (streamPrefix stream 0) [] := by
  refine ⟨⟨prefix_well_formed wf 0, ?_, ?_, ?_⟩, trivial, ?_⟩
  · simp
  · simp
  · intro r _
    have inside : r.val < 0 := by simpa [streamPrefix] using r.isLt
    omega
  · simp [Placement]

/-- For a well-formed completed register stream, a strict partial order
with finite predecessor sets, no reversed real time, comparability with
writes and the latest-write read rule suffices for infinite atomicity. -/
theorem infinite_linearizable_of_precedence
    {stream : Nat → Event (Input Val) (Output Val)} (wf : StreamWellFormed stream)
    (calls : CompleteCalls (Op := Op) stream) (t : Timing calls.interval) (initial : Val)
    (comparesWrites : WriteComparable t calls.input)
    (writeReply : ∀ a v, calls.input a = .write v → calls.output a = .ack)
    (readReply : ∀ a, calls.input a = .read →
      ∃ v, calls.output a = .value v ∧ LatestWrite t calls.input a initial v) :
    Nonempty (InfiniteIntervalWitness transition initial stream) := by
  apply infiniteIntervalWitness_of_prefixes
  intro n
  by_cases zero : n = 0
  · subst n
    exact ⟨[], prefix_zero_witness wf initial⟩
  have positive : 0 < n := Nat.pos_of_ne_zero zero
  let ops := operationsAtCut calls t n
  let chosen := choosePrefix calls positive
  let points : List (Placed (streamPrefix stream n)) := ops.map (fun a => (chosen a, t.cut a))
  have listed : points.map Prod.fst = ops.map chosen := by simp [points, List.map_map, Function.comp_def]
  have ordered := operationsAtCut_sorted calls t n
  refine ⟨points, ?_, ?_, ?_⟩
  · rw [listed]
    exact effects_select_prefix wf calls t positive
  · rw [listed]
    exact replay_downset t calls.input calls.output initial comparesWrites writeReply readReply
      chosen (fun _ => rfl) (fun _ => rfl) ordered (fun a member w earlier => operationsAtCut_closed calls t member earlier)
  · refine ⟨?_, List.pairwise_map.mpr ?_⟩
    · intro point present
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp present
      exact choosePrefix_window calls t positive ((mem_operationsAtCut calls t).mp ha)
    · apply ordered.imp
      intro a b earlier
      rcases earlier with before | ⟨same, _⟩
      · exact before.le
      · exact same.le


/-- Invocation positions are the operation identities of a stream. -/
abbrev StreamCall (stream : Nat → Event (Input Val) (Output Val)) :=
  {i : Nat // (stream i).isInvocation = true}

/-- Every invocation eventually has a real matching reply. This is the
scope of the completed-history criterion from the lecture. -/
def AllCallsComplete (stream : Nat → Event (Input Val) (Output Val)) : Prop :=
  ∀ i, (stream i).isInvocation = true →
    ∃ r, i < r ∧ (stream r).key = (stream i).key ∧ (stream r).isInvocation = false

private def StreamCall.input {stream : Nat → Event (Input Val) (Output Val)} (a : StreamCall stream) : Input Val :=
  match stream a.val with
  | .invoke _ input => input
  | .respond _ _ => .read

private theorem StreamCall.actual_invocation {stream : Nat → Event (Input Val) (Output Val)}
    (a : StreamCall stream) : stream a.val = .invoke (stream a.val).key a.input := by
  have invoked := a.property
  cases label : stream a.val with
  | invoke k input => simp [label, StreamCall.input, Event.key]
  | respond k out => simp [label, Event.isInvocation] at invoked

private noncomputable def StreamCall.reply {stream : Nat → Event (Input Val) (Output Val)}
    (complete : AllCallsComplete stream) (a : StreamCall stream) : Nat :=
  Classical.choose (complete a.val a.property)

private theorem StreamCall.reply_spec {stream : Nat → Event (Input Val) (Output Val)}
    (complete : AllCallsComplete stream) (a : StreamCall stream) :
    a.val < a.reply complete ∧ (stream (a.reply complete)).key = (stream a.val).key ∧
      (stream (a.reply complete)).isInvocation = false :=
  Classical.choose_spec (complete a.val a.property)

private noncomputable def StreamCall.output {stream : Nat → Event (Input Val) (Output Val)}
    (complete : AllCallsComplete stream) (a : StreamCall stream) : Output Val :=
  match stream (a.reply complete) with
  | .respond _ out => out
  | .invoke _ _ => .ack

private theorem StreamCall.actual_reply {stream : Nat → Event (Input Val) (Output Val)}
    (complete : AllCallsComplete stream) (a : StreamCall stream) :
    stream (a.reply complete) = .respond (stream a.val).key (a.output complete) := by
  obtain ⟨_, key, kind⟩ := a.reply_spec complete
  cases label : stream (a.reply complete) with
  | invoke k input => simp [label, Event.isInvocation] at kind
  | respond k out => simpa [label, StreamCall.output, Event.key] using key

/-- Read complete operation intervals and payloads from a well-formed
stream with no pending invocations. -/
noncomputable def CompleteCalls.ofStream {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (complete : AllCallsComplete stream) :
    CompleteCalls (Op := StreamCall stream) stream where
  interval a := ⟨a.val, a.reply complete, (a.reply_spec complete).1⟩
  key a := (stream a.val).key
  input := StreamCall.input
  output := StreamCall.output complete
  uniqueInvocation := fun _ _ eq => Subtype.ext eq
  invoked := StreamCall.actual_invocation
  replied := StreamCall.actual_reply complete
  covers r k v actual := by
    have kind : (stream r).isInvocation = false := by simp [actual, Event.isInvocation]
    obtain ⟨i, _, sameKey, isInvocation⟩ := wf.2.1 r kind
    let a : StreamCall stream := ⟨i, isInvocation⟩
    have spec := a.reply_spec complete
    exact ⟨a, wf.1 _ _ (spec.2.1.trans sameKey) (spec.2.2.trans kind.symm)⟩


/-- The ordering premises for the actual completed invocations of a
well-formed stream. The predecessor sets follow from the physical indices
and real-time compatibility. -/
noncomputable def streamTiming {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (complete : AllCallsComplete stream)
    (before : StreamCall stream → StreamCall stream → Prop)
    (trans : ∀ {a b c}, before a b → before b c → before a c)
    (irrefl : ∀ a, ¬ before a a)
    (respects : ∀ {a b}, before a b →
      ((CompleteCalls.ofStream wf complete).interval a).invoke ≤
        ((CompleteCalls.ofStream wf complete).interval b).reply) :
    Timing (CompleteCalls.ofStream wf complete).interval :=
  Timing.ofCompleted _ before trans irrefl (CompleteCalls.ofStream wf complete).uniqueInvocation respects

/-- An actual completed register stream is linearizable when a strict
partial order respects real time, compares writes with other operations,
and accounts for each read's return value. -/
theorem completed_stream_linearizable_of_precedence
    {stream : Nat → Event (Input Val) (Output Val)}
    (wf : StreamWellFormed stream) (complete : AllCallsComplete stream)
    (initial : Val) (before : StreamCall stream → StreamCall stream → Prop)
    (trans : ∀ {a b c}, before a b → before b c → before a c)
    (irrefl : ∀ a, ¬ before a a)
    (respects : ∀ {a b}, before a b →
      ((CompleteCalls.ofStream wf complete).interval a).invoke ≤
        ((CompleteCalls.ofStream wf complete).interval b).reply)
    (comparesWrites : WriteComparable (streamTiming wf complete before trans irrefl respects)
      (CompleteCalls.ofStream wf complete).input)
    (writeReply : ∀ a v, (CompleteCalls.ofStream wf complete).input a = .write v →
      (CompleteCalls.ofStream wf complete).output a = .ack)
    (readReply : ∀ a, (CompleteCalls.ofStream wf complete).input a = .read →
      ∃ v, (CompleteCalls.ofStream wf complete).output a = .value v ∧
        LatestWrite (streamTiming wf complete before trans irrefl respects)
          (CompleteCalls.ofStream wf complete).input a initial v) :
    Nonempty (InfiniteIntervalWitness transition initial stream) :=
  infinite_linearizable_of_precedence wf _ _ initial comparesWrites writeReply readReply


end DistributedAlgorithms.SharedMemory.RegisterPrecedence
