import DistributedAlgorithms.SharedMemory.Bloom.Progress
import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.History

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence

section

def Action.event : Action Val → Option (Event (Input Val) (Output Val))
  | .external e => some e
  | _ => none

def observe (word : List (Label readers Val)) : History (Input Val) (Output Val) :=
  word.filterMap (fun label => label.2.event)

private def portNumber : Port readers → Nat
  | .inl .first => 0
  | .inl .second => 1
  | .inr p => p.val + 2

theorem portNumber_injective {readers : Nat} : Function.Injective (@portNumber readers) := by
  intro p q eq
  cases p with
  | inl p =>
    cases q with
    | inl q => cases p <;> cases q <;> simp_all [portNumber]
    | inr q => cases p <;> simp [portNumber] at eq
  | inr p =>
    cases q with
    | inl q => cases q <;> simp [portNumber] at eq
    | inr q =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [portNumber] at eq
      omega

private theorem key_process (s : Protocol Tag Val readers) (p : Port readers) :
    (key s p).process = portNumber p := rfl

/-- Between calls a port is at an even cursor. Its invocation advances
to the next odd cursor and its reply advances to the next even cursor. -/
def Protocol.cursor (s : Protocol Tag Val readers) (p : Port readers) : Nat :=
  2 * s.serial p + if s.pending p then 1 else 0

private theorem Step.cursor_external {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {p e} (step : Step rules Val readers p s (.external e) t) :
    e.key.process = portNumber p ∧
      s.cursor p = 2 * e.key.id + (if e.isInvocation then 0 else 1) ∧
      t.cursor p = s.cursor p + 1 := by
  cases e with
  | invoke k input =>
    obtain ⟨idle, active, nextKey, same⟩ := step.invoke_local
    have serial : t.serial p = s.serial p := congrArg Key.id (nextKey.trans same)
    rw [same]
    exact ⟨rfl, by simp [Protocol.cursor, idle, Event.key, Event.isInvocation, key],
      by simp [Protocol.cursor, idle, active, serial]⟩
  | respond k out =>
    obtain ⟨active, idle, same, serial⟩ := step.reply_local
    subst k
    exact ⟨rfl, by simp [Protocol.cursor, active, Event.key, Event.isInvocation, key],
      by simp [Protocol.cursor, idle, active, serial]; omega⟩

private theorem Step.cursor_preserved {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {p q a} (step : Step rules Val readers q s a t)
    (noEvent : q = p → a.event = none) : t.cursor p = s.cursor p := by
  by_cases own : q = p
  · subst q
    have internal : ∀ e, a ≠ .external e := by
      intro e same
      have none := noEvent rfl
      cases same
      cases none
    obtain ⟨still, serial, less⟩ := step.internal_local internal
    have prior : s.pending p := by omega
    simp [Protocol.cursor, prior, still, serial]
  · obtain ⟨same, serial⟩ := step.other_local (Ne.symm own)
    simp only [Protocol.cursor, Protocol.pending, same, serial]

/-- Physical positions retain the exact actor, action and state. -/
structure Positions (rules : Rules Tag) {s t : Protocol Tag Val readers}
    (word : List (Label readers Val)) where
  state : Nat → Protocol Tag Val readers
  first : state 0 = s
  last : state word.length = t
  step : ∀ i (within : i < word.length),
    Step rules Val readers (word[i]'within).1 (state i) (word[i]'within).2 (state (i + 1))

theorem Run.positions {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (run : Run rules s word t) : Nonempty (Positions rules (s := s) (t := t) word) := by
  induction run with
  | nil s => exact ⟨⟨fun _ => s, rfl, rfl, fun i within => (Nat.not_lt_zero i within).elim⟩⟩
  | @cons p s a mid rest t move tail ih =>
    obtain ⟨later⟩ := ih
    let states : Nat → Protocol Tag Val readers
      | 0 => s
      | i + 1 => later.state i
    refine ⟨⟨states, rfl, later.last, ?_⟩⟩
    intro i within
    cases i with
    | zero =>
      change Step rules Val readers p s a (later.state 0)
      rw [later.first]
      exact move
    | succ j => exact later.step j (Nat.lt_of_succ_lt_succ within)

namespace Positions

variable {rules : Rules Tag} {s t : Protocol Tag Val readers} {word : List (Label readers Val)}
variable (trace : Positions rules (s := s) (t := t) word)

private theorem run_length (lo length : Nat) (bounds : lo + length ≤ word.length) :
    ∃ labels, Run rules (trace.state lo) labels (trace.state (lo + length)) := by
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
    ∃ labels, Run rules (trace.state lo) labels (trace.state hi) := by
  have equal := Nat.add_sub_of_le ordered
  have run := trace.run_length lo (hi - lo) (by omega)
  simpa only [equal] using run

theorem cursor_progress (p : Port readers) (i : Nat) (within : i < word.length) :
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

theorem cursor_monotone (p : Port readers) {i j : Nat}
    (ordered : i ≤ j) (bounded : j ≤ word.length) :
    (trace.state i).cursor p ≤ (trace.state j).cursor p := by
  induction ordered with
  | refl => exact Nat.le_refl _
  | @step k earlier ih =>
    exact (ih (by omega)).trans (trace.cursor_progress p k (by omega)).1

private theorem step_at_crossing (p : Port readers) {lo hi cursor : Nat}
    (ordered : lo ≤ hi) (bounded : hi ≤ word.length)
    (lower : (trace.state lo).cursor p ≤ cursor)
    (upper : cursor < (trace.state hi).cursor p) :
    ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ (trace.state i.val).cursor p = cursor ∧
      (word.get i).1 = p ∧ ∃ e, (word.get i).2 = .external e := by
  have find_cross {distance : Nat} (between : lo + distance = hi) :
      ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ (trace.state i.val).cursor p = cursor ∧
        (word.get i).1 = p ∧ ∃ e, (word.get i).2 = .external e := by
    induction distance generalizing hi with
    | zero =>
      have same : lo = hi := by omega
      subst hi
      simp only [Nat.add_zero] at upper
      omega
    | succ d ih =>
      have last : lo + d + 1 = hi := by omega
      by_cases already : cursor < (trace.state (lo + d)).cursor p
      · obtain ⟨i, after, before, rest⟩ := ih (by omega) (by omega) already rfl
        exact ⟨i, after, by omega, rest⟩
      · let i : Fin word.length := ⟨lo + d, by omega⟩
        have progress := trace.cursor_progress p i.val i.isLt
        have curr : (trace.state i.val).cursor p = cursor := by
          change (trace.state (lo + d)).cursor p = cursor
          rw [← last] at upper
          change _ ∧ (trace.state (lo + d + 1)).cursor p ≤ (trace.state (lo + d)).cursor p + 1 at progress
          omega
        have step := trace.step i.val i.isLt
        change Step rules Val readers (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
        have increases : (trace.state i.val).cursor p < (trace.state (i.val + 1)).cursor p := by
          change (trace.state (lo + d)).cursor p < (trace.state (lo + d + 1)).cursor p
          rw [last]
          exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt already) upper
        have own : (word.get i).1 = p := by
          by_contra! other
          exact (Nat.ne_of_lt increases) (step.cursor_preserved (fun eq => (other eq).elim)).symm
        have some : ∃ e, (word.get i).2 = .external e := by
          cases event : (word.get i).2 with
          | external e => exact ⟨e, rfl⟩
          | readTag | readValue | writeCell =>
            have same := step.cursor_preserved (p := p) (fun _ => by
              rw [event]
              rfl)
            exact ((Nat.ne_of_lt increases) same.symm).elim
        exact ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, curr, own, some⟩
  exact find_cross (Nat.add_sub_of_le ordered)

theorem event_at (i : Fin word.length) {e : Event (Input Val) (Output Val)}
    (event : (word.get i).2 = .external e) :
    let p := (word.get i).1
    e.key.process = portNumber p ∧
      (trace.state i.val).cursor p = 2 * e.key.id + (if e.isInvocation then 0 else 1) ∧
      (trace.state (i.val + 1)).cursor p = (trace.state i.val).cursor p + 1 := by
  have step := trace.step i.val i.isLt
  change Step rules Val readers (word.get i).1 (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
  rw [event] at step
  exact step.cursor_external

private theorem cross_at_key (p : Port readers) {k : Key} (owner : k.process = portNumber p)
    {lo hi : Nat} (ordered : lo ≤ hi) (bounded : hi ≤ word.length) (isInvoke : Bool)
    (lower : (trace.state lo).cursor p ≤ 2 * k.id + (if isInvoke then 0 else 1))
    (upper : 2 * k.id + (if isInvoke then 0 else 1) < (trace.state hi).cursor p) :
    ∃ i : Fin word.length, lo ≤ i.val ∧ i.val < hi ∧ ∃ e,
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
  exact ⟨i, after, before, e, external, sameKey, parity⟩

abbrev Visible (word : List (Label readers Val)) :=
  VitanyiAwerbuch.Projection (fun label => label.2.event) word

theorem Visible.emitted {projection : Visible word} (j : Fin (observe word).length) :
    (word.get (projection.index j)).2 = .external ((observe word).get j) := by
  have found := projection.event j
  change (word.get (projection.index j)).2.event = some ((observe word).get j) at found
  cases kind : (word.get (projection.index j)).2 <;> simp_all [Action.event]

theorem Visible.cover {projection : Visible word} {i : Fin word.length}
    {e : Event (Input Val) (Output Val)} (event : (word.get i).2 = .external e) :
    ∃ j : Fin (observe word).length, projection.index j = i ∧ (observe word).get j = e := by
  have found : (word.get i).2.event = some e := by rw [event]; rfl
  obtain ⟨j, same⟩ := projection.covers i e found
  have image := projection.event j
  rw [same, found] at image
  exact ⟨j, same, (Option.some.inj image).symm⟩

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
    (earlier : i < j) (samePort : ((observe word).get i).key.process = ((observe word).get j).key.process) :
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
  have t := trace.cursor_monotone (word.get (projection.index j)).1
    (Nat.succ_le_of_lt before) (projection.index j).isLt.le
  change (trace.state ((projection.index i).val + 1)).cursor (word.get (projection.index j)).1 ≤
    (trace.state (projection.index j).val).cursor (word.get (projection.index j)).1 at t
  dsimp only
  omega

/-- Histories are well formed because an actual port advances its cursor
once per invocation and once per reply, with no other cursor changes. -/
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
      have lower : (trace.state 0).cursor p ≤ 2 * ((observe word).get r).key.id := by rw [starts]; omega
      have upper : 2 * ((observe word).get r).key.id < (trace.state rPos.val).cursor p := by
        rw [evidence.2.1]
        exact Nat.lt_succ_self _
      obtain ⟨i, _, prior, e, atI, keyEq, isInv⟩ := trace.cross_at_key p evidence.1
        (Nat.zero_le _) rPos.isLt.le true lower upper
      obtain ⟨j, image, emitted⟩ := projection.cover atI
      have before : j < r := projection.mono.lt_iff_lt.mp (image.symm ▸ prior)
      exact ⟨j, before, emitted ▸ keyEq, emitted ▸ isInv⟩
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
      rw [firstInv, secondInv] at serialOrder
      have physical : iPos.val + 1 ≤ jPos.val := Nat.succ_le_of_lt (projection.mono earlier)
      obtain ⟨r, afterI, beforeJ, e, atR, keyEq, responded⟩ :=
        trace.cross_at_key p iOwner physical jPos.isLt.le false (by simp only [Bool.false_eq_true, ite_false]; rw [iStep, iCount])
          (by simp only [Bool.false_eq_true, ite_false]; omega)
      obtain ⟨k, image, event⟩ := projection.cover atR
      have after : i < k := projection.mono.lt_iff_lt.mp (image.symm ▸ afterI)
      have before : k < j := projection.mono.lt_iff_lt.mp (image.symm ▸ beforeJ)
      exact ⟨k, after, before, event ▸ keyEq, event ▸ responded⟩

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
    simp [Protocol.cursor, Protocol.pending, idle p]
  obtain ⟨r, _, _, e, atR, k, replied⟩ := trace.cross_at_key p owner after (Nat.le_refl _) false
    (by simp only [Bool.false_eq_true, ite_false]; rw [next,count])
    (by simp only [Bool.false_eq_true, ite_false]; omega)
  obtain ⟨j, _, event⟩ := projection.cover atR
  exact ⟨j, event ▸ k, event ▸ replied⟩

/-- An actual internal action of a drained run is surrounded by the
invocation and response of that same call, with no synthetic events. -/
theorem surround_internal (i : Fin word.length) (internal : (word.get i).2.event = none)
    (starts : ∀ p, (trace.state 0).cursor p = 0) (idle : ∀ p, t.instructions p = 0) :
    let p := (word.get i).1
    let call := key (trace.state i.val) p
    ∃ issued answered : Fin word.length, issued < i ∧ i < answered ∧
      ∃ input out, (word.get issued).1 = p ∧ (word.get answered).1 = p ∧
        (word.get issued).2 = .external (.invoke call input) ∧
        (word.get answered).2 = .external (.respond call out) := by
  dsimp only
  let p := (word.get i).1
  let call := key (trace.state i.val) p
  have step := trace.step i.val i.isLt
  change Step rules Val readers p (trace.state i.val) (word.get i).2 (trace.state (i.val + 1)) at step
  obtain ⟨still, serial, spends⟩ := step.internal_local (by
    intro e same
    rw [same] at internal
    cases internal)
  have pending : (trace.state i.val).pending p := by
    change 0 < (trace.state i.val).instructions p
    omega
  have count : (trace.state i.val).cursor p = 2 * call.id + 1 := by
    simp [Protocol.cursor, pending, call, key]
  have next : (trace.state (i.val + 1)).cursor p = 2 * call.id + 1 := by
    simp [Protocol.cursor, still, call, key, serial]
  have lower : (trace.state 0).cursor p ≤ 2 * call.id := by rw [starts]; omega
  obtain ⟨before, _, prior, inputEvent, invocation, sameInput, isInvoke⟩ :=
    trace.cross_at_key p (k := call) rfl (Nat.zero_le _) i.isLt.le true lower (by rw [count]; exact Nat.lt_succ_self _)
  have even : (trace.state word.length).cursor p = 2 * t.serial p := by
    rw [trace.last]
    simp [Protocol.cursor, Protocol.pending, idle p]
  have mono := trace.cursor_monotone p i.isLt (Nat.le_refl _)
  change (trace.state (i.val + 1)).cursor p ≤ (trace.state word.length).cursor p at mono
  rw [next, even] at mono
  obtain ⟨after, later, _, replyEvent, response, sameReply, isReply⟩ :=
    trace.cross_at_key p (k := call) rfl i.isLt (Nat.le_refl _) false
      (by rw [next]; exact Nat.le_refl _) (by simp only [Bool.false_eq_true, ite_false, even]; omega)
  have beforeActor : (word.get before).1 = p :=
    portNumber_injective ((trace.event_at before invocation).1.symm.trans
      (congrArg Key.process sameInput))
  have afterActor : (word.get after).1 = p :=
    portNumber_injective ((trace.event_at after response).1.symm.trans
      (congrArg Key.process sameReply))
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
      exact ⟨before, after, prior, later, input, out, beforeActor, afterActor, invocation, response⟩

end Positions

theorem Run.wellFormed {rules : Rules Tag} {initial : Val} {t : Protocol Tag Val readers}
    {word} (run : Run rules (Protocol.initial rules initial) word t) :
    WellFormed (observe word) := by
  obtain ⟨trace⟩ := run.positions
  obtain ⟨projection⟩ := VitanyiAwerbuch.projection_exists (fun label : Label readers Val => label.2.event) word
  apply trace.visible_wellFormed projection
  intro p
  rw [trace.first]
  cases p <;> rfl

end

section

structure CallSpan {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (trace : Positions rules (s := s) (t := t) word) (p : Port readers)
    (call : Key) (input : Input Val) (out : Output Val) where
  issued : Fin word.length
  answered : Fin word.length
  before : issued < answered
  invokeOwner : (word.get issued).1 = p
  replyOwner : (word.get answered).1 = p
  invokeAction : (word.get issued).2 = .external (.invoke call input)
  replyAction : (word.get answered).2 = .external (.respond call out)

namespace CallSpan

variable {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
variable {trace : Positions rules (s := s) (t := t) word} {p call input out}
variable (span : CallSpan trace p call input out)

theorem reply_step :
    Step rules Val readers p (trace.state span.answered.val) (.external (.respond call out))
      (trace.state (span.answered.val + 1)) := by
  have step := trace.step span.answered.val span.answered.isLt
  change Step rules Val readers (word.get span.answered).1 _ (word.get span.answered).2 _ at step
  rw [span.replyOwner, span.replyAction] at step
  exact step

theorem invoke_step :
    Step rules Val readers p (trace.state span.issued.val) (.external (.invoke call input))
      (trace.state (span.issued.val + 1)) := by
  have step := trace.step span.issued.val span.issued.isLt
  change Step rules Val readers (word.get span.issued).1 _ (word.get span.issued).2 _ at step
  rw [span.invokeOwner, span.invokeAction] at step
  exact step

theorem cursor_in_window (i : Nat) (later : span.issued.val + 1 ≤ i) (earlier : i ≤ span.answered.val) :
    (trace.state i).cursor p = 2 * call.id + 1 := by
  have left := trace.event_at span.issued span.invokeAction
  have right := trace.event_at span.answered span.replyAction
  simp only [span.invokeOwner, span.replyOwner, Event.key, Event.isInvocation,
    Bool.false_eq_true, ite_true, ite_false, Nat.add_zero] at left right
  have low := trace.cursor_monotone p later (earlier.trans span.answered.isLt.le)
  have high := trace.cursor_monotone p earlier span.answered.isLt.le
  omega

theorem isInternal (i : Fin word.length) (later : span.issued.val + 1 ≤ i.val)
    (earlier : i < span.answered) (own : (word.get i).1 = p) : (word.get i).2.event = none := by
  cases h : (word.get i).2 with
  | external e =>
    have realStep := trace.event_at i h
    rw [own] at realStep
    have curr := span.cursor_in_window i.val later earlier.le
    have next := span.cursor_in_window (i.val + 1) (by omega) (Nat.succ_le_of_lt earlier)
    omega
  | readTag | readValue | writeCell => rfl

theorem credit_step (i : Fin word.length) (later : span.issued.val + 1 ≤ i.val)
    (earlier : i < span.answered) :
    (trace.state (i.val + 1)).instructions p +
      (if (word.get i).1 = p then 1 else 0) = (trace.state i.val).instructions p := by
  have step := trace.step i.val i.isLt
  change Step rules Val readers (word.get i).1 _ (word.get i).2 _ at step
  by_cases own : (word.get i).1 = p
  · have silent := span.isInternal i later earlier own
    rw [own] at step
    have blocked : ∀ e, (word.get i).2 ≠ .external e := by
      intro e equal
      rw [equal] at silent
      cases silent
    simpa only [ite_eq_left own] using (step.internal_local blocked).2.2
  · rw [ite_eq_right own, Nat.add_zero]
    exact (step.other_local (Ne.symm own)).1

def invocationInstructions : Input Val → Nat
  | .write _ => 3
  | .read => 4

private theorem Step.invoke_instructions {s t : Protocol Tag Val readers} {p k input}
    (step : Step rules Val readers p s (.external (.invoke k input)) t) :
    t.instructions p = invocationInstructions input := by
  cases step <;> simp [Protocol.instructions, WriterPhase.instructions, ReaderPhase.instructions, invocationInstructions]

theorem input_credit :
    (trace.state (span.issued.val + 1)).instructions p = invocationInstructions input :=
  Step.invoke_instructions span.invoke_step

theorem reply_credit : (trace.state span.answered.val).instructions p = 1 := by
  have step := span.reply_step
  obtain ⟨active, idle, _, _⟩ := step.reply_local
  simpa [idle] using (step.pending_step active).1.symm

/-- Every internal instruction of a completed call can be retrieved at
its own physical position. Other ports are allowed to interleave. -/
theorem find_instruction (remaining : Nat)
    (lower : (trace.state (span.issued.val + 1)).instructions p ≥ remaining)
    (upper : 1 < remaining) :
    ∃ i : Fin word.length, span.issued.val + 1 ≤ i.val ∧ i < span.answered ∧
      (word.get i).1 = p ∧ (trace.state i.val).instructions p = remaining := by
  let after := span.issued.val + 1
  have upperEnd : (trace.state span.answered.val).instructions p < remaining := by rw [span.reply_credit]; exact upper
  have crossing {j : Nat} (later : after ≤ j) (bounded : j ≤ span.answered.val)
      (below : (trace.state j).instructions p < remaining) :
      ∃ i : Fin word.length, after ≤ i.val ∧ i.val < j ∧
        (word.get i).1 = p ∧ (trace.state i.val).instructions p = remaining := by
    induction j with
    | zero => omega
    | succ j ih =>
      have prior : after ≤ j := by
        by_contra! not
        have equal : after = j + 1 := by omega
        change remaining ≤ (trace.state after).instructions p at lower
        rw [equal] at lower
        omega
      by_cases already : (trace.state j).instructions p < remaining
      · obtain ⟨i, afterI, beforeI, own, atI⟩ := ih prior (by omega) already
        exact ⟨i, afterI, by omega, own, atI⟩
      · let i : Fin word.length := ⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le bounded) span.answered.isLt.le⟩
        have before : i < span.answered := Nat.lt_of_succ_le bounded
        have step := span.credit_step i prior before
        change (trace.state (j + 1)).instructions p + _ = (trace.state j).instructions p at step
        by_cases own : (word.get i).1 = p
        · rw [ite_eq_left own] at step
          exact ⟨i, prior, Nat.lt_succ_self _, own, by change (trace.state j).instructions p = remaining; omega⟩
        · rw [ite_eq_right own] at step
          omega
  exact crossing (Nat.succ_le_of_lt span.before) (Nat.le_refl _) upperEnd

end CallSpan

end

end DistributedAlgorithms.SharedMemory.Bloom
