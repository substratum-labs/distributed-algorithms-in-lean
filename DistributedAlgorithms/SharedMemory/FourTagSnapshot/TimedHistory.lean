import DistributedAlgorithms.IOA.Word
import DistributedAlgorithms.SharedMemory.AtomicHistory

/-! Translate physical step positions and state boundaries to the compressed
invocation/response history. Silent transitions contribute no event. -/
namespace DistributedAlgorithms.SharedMemory.FourTagSnapshot.TimedHistory

open IOA AtomicHistory

variable {Input Output : Type} {n : Nat}

abbrev Visibility (n : Nat) (Input Output : Type) := Fin n → Option (Event Input Output)

def history (visible : Visibility n Input Output) : History Input Output :=
  (List.ofFn visible).filterMap id

private def word (visible : Visibility n Input Output) : Word (Option (Event Input Output)) :=
  Word.ofList (List.ofFn visible)

def cut (visible : Visibility n Input Output) (boundary : Nat) : Nat :=
  (word visible).count id boundary

theorem cut_mono (visible : Visibility n Input Output) {a b : Nat} (ordered : a ≤ b) :
    cut visible a ≤ cut visible b := Word.rank_mono _ ordered

private theorem raw_event (visible : Visibility n Input Output) (t : Fin n) :
    (word visible).get? t.val = some (visible t) := by
  change (List.ofFn visible)[t.val]? = _
  rw [List.getElem?_eq_getElem (by simp)]
  simp

private theorem raw_origin {visible : Visibility n Input Output} {t : Nat}
    {event : Event Input Output}
    (hit : ((word visible).get? t).bind id = some event) :
    ∃ i : Fin n, i.val = t ∧ visible i = some event := by
  by_cases inside : t < n
  · let i : Fin n := ⟨t, inside⟩
    change ((word visible).get? i.val).bind id = some event at hit
    rw [raw_event] at hit
    exact ⟨i, rfl, hit⟩
  · have missing : (word visible).get? t = none := by
      change (List.ofFn visible)[t]? = none
      apply List.getElem?_eq_none
      simpa using Nat.le_of_not_gt inside
    simp [missing] at hit

theorem emitted_at_cut {visible : Visibility n Input Output} {t : Fin n}
    {event : Event Input Output} (emits : visible t = some event) :
    ∃ i : Fin (history visible).length, i.val = cut visible t.val ∧
      (history visible).get i = event := by
  have packed := (word visible).filterMap_at_count id
    (n := t.val) (b := event) (by rw [raw_event]; exact emits)
  change ((Word.ofList (List.ofFn visible)).filterMap id).get?
    (cut visible t.val) = some event at packed
  rw [Word.filterMap_ofList] at packed
  change (history visible)[cut visible t.val]? = some event at packed
  have within : cut visible t.val < (history visible).length := by
    by_cases inside : cut visible t.val < (history visible).length
    · exact inside
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)] at packed
      cases packed
  rw [List.getElem?_eq_getElem within] at packed
  exact ⟨⟨cut visible t.val, within⟩, rfl, Option.some.inj packed⟩

theorem event_has_raw_position {visible : Visibility n Input Output}
    (i : Fin (history visible).length) :
    ∃ t : Fin n, cut visible t.val = i.val ∧ visible t = some ((history visible).get i) := by
  have present : (Word.ofList (history visible)).get? i.val = some ((history visible).get i) := by
    change (history visible)[i.val]? = _
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  change (Word.ofList ((List.ofFn visible).filterMap id)).get? _ = _ at present
  rw [← Word.filterMap_ofList] at present
  obtain ⟨raw, number, emitted⟩ := (Word.filterMap_get?_iff ..).mp present
  obtain ⟨t, h, rawEvent⟩ := raw_origin (visible := visible) emitted
  exact ⟨t, h.symm ▸ number, rawEvent⟩

/-- A retained action is already counted at each boundary after that action. -/
theorem emitted_before_boundary {visible : Visibility n Input Output} {t : Fin n}
    {event : Event Input Output} (emits : visible t = some event)
    {boundary : Nat} (before : t.val < boundary) :
    cut visible t.val + 1 ≤ cut visible boundary := by
  have next : cut visible (t.val + 1) = cut visible t.val + 1 := by
    simp [cut, Word.count_succ, raw_event, emits]
  rw [← next]
  exact cut_mono visible (Nat.succ_le_of_lt before)

theorem cut_le_length (visible : Visibility n Input Output) (boundary : Nat) :
    cut visible boundary ≤ (history visible).length := by
  induction boundary with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases event : ((word visible).get? k).bind id with
    | none =>
      simpa [cut, Word.count_succ, event] using ih
    | some e =>
      obtain ⟨t, time, emitted⟩ := raw_origin event
      obtain ⟨i, rank, _⟩ := emitted_at_cut emitted
      have current : cut visible k = i.val := by rw [rank, time]
      have steps : cut visible (k + 1) = cut visible k + 1 := by
        simp [cut, Word.count_succ, event]
      rw [steps, current]
      exact i.isLt

/-- A selected call in the physical trace. A pending writer supplies its
abstract acknowledgement for replay while retaining its absent response. -/
structure PhysicalCall (visible : Visibility n Input Output) where
  key : Key
  input : Input
  output : Output
  invoke : Fin n
  reply : Option (Fin n)
  effectCut : Nat
  observedInvoke : visible invoke = some (.invoke key input)
  beginsBeforeEffect : invoke.val < effectCut
  observedReply : match reply with
    | some t => effectCut ≤ t.val ∧ visible t = some (.respond key output)
    | none => ∀ (t : Fin n) (out : Output), visible t ≠ some (.respond key out)

private noncomputable def PhysicalCall.replyIndex {visible : Visibility n Input Output}
    (call : PhysicalCall visible) : Option (Fin (history visible).length) :=
  match actual : call.reply with
  | none => none
  | some r =>
    have matched := call.observedReply
    have emits : visible r = some (.respond call.key call.output) := by
      rw [actual] at matched
      exact matched.2
    some (Classical.choose (emitted_at_cut emits))

/-- Keep call identity and both payloads, replacing physical indices with
indices in the compressed history. -/
noncomputable def PhysicalCall.toPlaced {visible : Visibility n Input Output}
    (call : PhysicalCall visible) : Placed (history visible) :=
  (⟨call.key, call.input, call.output, Classical.choose (emitted_at_cut call.observedInvoke),
    call.replyIndex⟩, cut visible call.effectCut)

theorem PhysicalCall.toPlaced_valid {visible : Visibility n Input Output}
    (call : PhysicalCall visible) : call.toPlaced.1.Valid ∧ InWindow call.toPlaced := by
  have invoked := Classical.choose_spec (emitted_at_cut call.observedInvoke)
  have lower := emitted_before_boundary call.observedInvoke call.beginsBeforeEffect
  have bounded : call.toPlaced.1.lower ≤ call.toPlaced.2 := by
    change (Classical.choose (emitted_at_cut call.observedInvoke)).val + 1 ≤ _
    rw [invoked.1]
    exact lower
  have response := call.observedReply
  cases actual : call.reply with
  | none =>
    have noReply : call.replyIndex = none := by
      unfold PhysicalCall.replyIndex
      split
      · rfl
      · rename_i r impossible
        rw [actual] at impossible
        cases impossible
    rw [actual] at response
    constructor
    · refine ⟨invoked.2, ?_⟩
      simp only [PhysicalCall.toPlaced, noReply]
      intro r observed
      obtain ⟨physical, _, emitted⟩ := event_has_raw_position r
      obtain ⟨key, isReply⟩ := observed
      cases hit : (history visible).get r with
      | invoke key input => rw [hit] at isReply; cases isReply
      | respond k out =>
        rw [hit] at key emitted
        change k = call.key at key
        rw [key] at emitted
        exact response physical out emitted
    · refine ⟨bounded, ?_⟩
      simp only [Chosen.upper, PhysicalCall.toPlaced, noReply]
      exact cut_le_length ..
  | some r =>
    rw [actual] at response
    let index := Classical.choose (emitted_at_cut response.2)
    have found := Classical.choose_spec (emitted_at_cut response.2)
    have replyIndex : call.replyIndex = some index := by
      unfold PhysicalCall.replyIndex
      split
      · rename_i impossible
        rw [actual] at impossible
        cases impossible
      · rename_i t actualT
        have same := Option.some.inj (actual.symm.trans actualT)
        subst t
        rfl
    constructor
    · refine ⟨invoked.2, ?_⟩
      simp only [PhysicalCall.toPlaced, replyIndex]
      refine ⟨?_, found.2⟩
      change (Classical.choose (emitted_at_cut call.observedInvoke)).val < index.val
      have upper := cut_mono visible response.1
      have indexCut : index.val = cut visible r.val := found.1
      rw [invoked.1, indexCut]
      omega
    · refine ⟨bounded, ?_⟩
      simp only [Chosen.upper, PhysicalCall.toPlaced, replyIndex]
      change cut visible call.effectCut ≤ index.val
      have indexCut : index.val = cut visible r.val := found.1
      rw [indexCut]
      exact cut_mono visible response.1

/-- Distinct retained physical actions have distinct history indices. -/
theorem emitted_cut_injective {visible : Visibility n Input Output}
    {a b : Fin n} {x y : Event Input Output}
    (emitA : visible a = some x) (emitB : visible b = some y)
    (same : cut visible a.val = cut visible b.val) : a = b := by
  apply Fin.ext
  by_cases before : a.val < b.val
  · have strict := emitted_before_boundary emitA before
    omega
  · by_cases after : b.val < a.val
    · have strict := emitted_before_boundary emitB after
      omega
    · omega

theorem PhysicalCall.toPlaced_invoke_index {visible : Visibility n Input Output}
    (call : PhysicalCall visible) :
    call.toPlaced.1.invocation.val = cut visible call.invoke.val :=
  (Classical.choose_spec (emitted_at_cut call.observedInvoke)).1

theorem PhysicalCall.toPlaced_preserves_invocation_identity {visible : Visibility n Input Output}
    {a b : PhysicalCall visible} (same : a.toPlaced.1.invocation = b.toPlaced.1.invocation) :
    a.invoke = b.invoke := by
  apply emitted_cut_injective a.observedInvoke b.observedInvoke
  rw [← a.toPlaced_invoke_index, ← b.toPlaced_invoke_index, same]

theorem PhysicalCall.toPlaced_reply_index {visible : Visibility n Input Output}
    (call : PhysicalCall visible) {t : Fin n} (reply : call.reply = some t) :
    ∃ i : Fin (history visible).length,
      call.toPlaced.1.response = some i ∧ i.val = cut visible t.val := by
  change ∃ i, call.replyIndex = some i ∧ _
  unfold PhysicalCall.replyIndex
  split
  · rename_i missing
    rw [reply] at missing
    cases missing
  · rename_i r matched
    have same := Option.some.inj (reply.symm.trans matched)
    subst r
    have evidence := call.observedReply
    rw [reply] at evidence
    exact ⟨_, rfl, (Classical.choose_spec (emitted_at_cut evidence.2)).1⟩

/-- Raw matching, source uniqueness, and response coverage carry over to
the compressed Lean history without losing a response or conflating calls. -/
theorem selection_from_physical_calls {visible : Visibility n Input Output}
    (wf : WellFormed (history visible)) (calls : List (PhysicalCall visible))
    (unique : (calls.map PhysicalCall.invoke).Nodup)
    (coverage : ∀ t key out, visible t = some (.respond key out) →
      ∃ call ∈ calls, call.reply = some t) :
    Selection (history visible) (calls.map (fun call => call.toPlaced.1)) := by
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro op member
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp member
    exact call.toPlaced_valid.1
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp unique).imp (fun different same =>
      different (PhysicalCall.toPlaced_preserves_invocation_identity same))
  · intro r isReply
    obtain ⟨t, atIndex, raw⟩ := event_has_raw_position r
    cases hit : (history visible).get r with
    | invoke key input =>
      rw [hit] at isReply
      cases isReply
    | respond key out =>
      rw [hit] at raw
      obtain ⟨call, member, responds⟩ := coverage t key out raw
      obtain ⟨r', chosen, rank⟩ := call.toPlaced_reply_index responds
      have same : r' = r := Fin.ext (rank.trans atIndex)
      subst r'
      exact List.mem_map.mpr ⟨call.toPlaced.1, List.mem_map.mpr ⟨call, member, rfl⟩, chosen⟩

/-- Well-formedness phrased directly over physical time, before silently
internal steps are filtered out. -/
structure RawWellFormed (visible : Visibility n Input Output) : Prop where
  unique : ∀ {i j} {x y}, visible i = some x → visible j = some y →
    x.key = y.key → x.isInvocation = y.isInvocation → i = j
  response : ∀ {r key out}, visible r = some (.respond key out) →
    ∃ i < r, ∃ input, visible i = some (.invoke key input)
  serialized : ∀ {i j first second input next}, i < j →
    visible i = some (.invoke first input) → visible j = some (.invoke second next) →
    first.process = second.process →
    ∃ r : Fin n, i < r ∧ r < j ∧ ∃ out, visible r = some (.respond first out)

/-- Removing invisible steps preserves matching and sequentiality at each port. -/
theorem RawWellFormed.compressed {visible : Visibility n Input Output} (wf : RawWellFormed visible) :
    WellFormed (history visible) := by
  have earlier {i j : Fin n} (ordered : cut visible i.val < cut visible j.val) : i < j := by
    by_cases time : i < j
    · exact time
    · exact (Nat.not_lt_of_ge (cut_mono visible (Nat.le_of_not_gt time)) ordered).elim
  constructor
  · intro i j key kind
    obtain ⟨x, atI, emitX⟩ := event_has_raw_position i
    obtain ⟨y, atJ, emitY⟩ := event_has_raw_position j
    have same := wf.unique emitX emitY key kind
    apply Fin.ext
    rw [← atI, ← atJ, same]
  constructor
  · intro r reply
    obtain ⟨raw, atR, emitted⟩ := event_has_raw_position r
    cases hit : (history visible).get r with
    | invoke key input => rw [hit] at reply; cases reply
    | respond key out =>
      rw [hit] at emitted
      obtain ⟨i, before, input, invoked⟩ := wf.response emitted
      obtain ⟨j, atJ, present⟩ := emitted_at_cut invoked
      have order := emitted_before_boundary invoked before
      refine ⟨j, ?_, ?_⟩
      · change j.val < r.val
        rw [← atR, atJ]
        omega
      · rw [present]
        exact ⟨rfl, rfl⟩
  · intro i j bounds
    obtain ⟨a, atI, emitA⟩ := event_has_raw_position i
    obtain ⟨b, atJ, emitB⟩ := event_has_raw_position j
    have rawOrder : a < b := earlier (by rw [atI, atJ]; exact bounds.1)
    cases first : (history visible).get i with
    | respond key out =>
      have impossible := bounds.2.1
      rw [first] at impossible
      cases impossible
    | invoke key input =>
      cases next : (history visible).get j with
      | respond k out =>
        have impossible := bounds.2.2.1
        rw [next] at impossible
        cases impossible
      | invoke k val =>
        rw [first] at emitA
        rw [next] at emitB
        have same := bounds.2.2.2
        rw [first, next] at same
        obtain ⟨r, after, before, out, emitted⟩ := wf.serialized rawOrder emitA emitB same
        obtain ⟨q, atQ, reply⟩ := emitted_at_cut emitted
        have lower := emitted_before_boundary emitA after
        have upper := emitted_before_boundary emitted before
        refine ⟨q, ?_, ?_, ?_⟩
        · change i.val < q.val
          rw [← atI, atQ]
          omega
        · change q.val < j.val
          rw [atQ, ← atJ]
          omega
        · unfold ObservedResponse
          rw [reply]
          exact ⟨rfl, rfl⟩

end DistributedAlgorithms.SharedMemory.FourTagSnapshot.TimedHistory
