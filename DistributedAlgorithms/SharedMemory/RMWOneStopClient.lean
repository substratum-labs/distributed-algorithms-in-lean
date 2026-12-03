import DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure
import DistributedAlgorithms.SharedMemory.AtomicHistory

/-! The read/write client of a one-shot offer operation. The raw object uses
an initially empty cell. The client proposes a bit, and decides either the
old value returned by the offer or its own bit if the cell was empty. -/
namespace DistributedAlgorithms.SharedMemory.RMWOneStopClient

open ReadWriteWaitFree

variable {n : Nat} {Addr Val Local : Type}

/-- Wrap each primitive in the object implementation with its client's
original proposal. A reply becomes a decision in the same step. -/
def resume (proposal : Bool) :
    Op Addr Val Local (Option Bool) → Op Addr Val (Bool × Local)
  | .read addr next => .read addr (fun value => (proposal, next value))
  | .write addr value next => .write addr value (proposal, next)
  | .noop next => .noop (proposal, next)
  | .decide old next => .decide (old.getD proposal) (proposal, next)

/-- The wrapper remains in the deterministic total-step read/write model. -/
def program (impl : Program n Addr Val Local (Option Bool)) :
    Program n Addr Val (Bool × Local) where
  initState i bit := (bit, impl.initState i (some bit))
  initHeap := impl.initHeap
  stepOp i client := resume client.1 (impl.stepOp i client.2)

/-- Remove the original proposal cached by each wrapper. -/
def erase (cfg : Config n Addr Val (Bool × Local)) : Config n Addr Val Local :=
  ⟨fun i => (cfg.locals i).2, cfg.heap⟩

@[simp] theorem erase_init (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) :
    erase ((program impl).initConfig inputs) = impl.initConfig (some ∘ inputs) := rfl

@[simp] theorem erase_step [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool)) (cfg : Config n Addr Val (Bool × Local))
    (i : Fin n) :
    erase ((program impl).stepConfig cfg i) = impl.stepConfig (erase cfg) i := by
  simp only [Program.stepConfig, program, erase]
  cases impl.stepOp i (cfg.locals i).2 <;> apply Config.ext
  all_goals first | rfl | funext j; by_cases same : j = i <;> simp [resume, same]

theorem proposal_step [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool)) (cfg : Config n Addr Val (Bool × Local))
    (i j : Fin n) :
    (((program impl).stepConfig cfg i).locals j).1 = (cfg.locals j).1 := by
  unfold Program.stepConfig program
  cases step : impl.stepOp i (cfg.locals i).2 <;>
    by_cases same : j = i <;> simp [resume, step, same]

theorem decision_step (impl : Program n Addr Val Local (Option Bool))
    (cfg : Config n Addr Val (Bool × Local)) (i : Fin n) :
    (program impl).stepDecision cfg i =
      (impl.stepDecision (erase cfg) i).map (fun old => old.getD (cfg.locals i).1) := by
  unfold Program.stepDecision Program.stepEvent program erase
  cases step : impl.stepOp i (cfg.locals i).2 <;> simp [resume, step, Event.decisionVal?]

theorem execConfig_correspondence [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) (schedule : Schedule n) (t : Nat) :
    let wrapped := (program impl).execConfig inputs schedule t
    erase wrapped = impl.execConfig (some ∘ inputs) schedule t ∧
      ∀ j, (wrapped.locals j).1 = inputs j := by
  induction t with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ t ih =>
    simp only at ih ⊢
    rw [Program.execConfig_succ, Program.execConfig_succ, erase_step, ih.1]
    exact ⟨rfl, fun j => (proposal_step impl _ _ j).trans (ih.2 j)⟩

theorem execDecision_correspondence [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) (schedule : Schedule n) (t : Nat) :
    (program impl).execDecision inputs schedule t =
      (impl.execDecision (some ∘ inputs) schedule t).map
        (fun old => old.getD (inputs (schedule t))) := by
  change (program impl).stepDecision _ _ = (impl.stepDecision _ _).map _
  rw [decision_step]
  have h := execConfig_correspondence impl inputs schedule t
  rw [h.1, h.2]

open AtomicHistory

/-- Specialization of general RMW to the offer operation from Chapter 12.
The old cell value is the response, and the first proposal fills the cell. -/
def offerStep (old : Option Bool) (proposal : Bool) (reply next : Option Bool) : Prop :=
  reply = old ∧ next = ReadModifyWriteAgreement.offer (some proposal) old

private theorem replay_filled {h : History Bool (Option Bool)} (winner : Bool)
    {ops : List (Chosen h)} (replay : Replay offerStep (some winner) ops) :
    ∀ op ∈ ops, op.output = some winner := by
  induction ops with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨next, ⟨ret, rfl⟩, tail⟩ := replay
    intro op mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ret
    · exact ih tail op mem

/-- Pending operations may choose the winner if their effects appear first.
Every selected call's local response handler computes that one proposal. -/
theorem replay_offer_winner {h : History Bool (Option Bool)}
    {ops : List (Chosen h)} (replay : Replay offerStep none ops) (nonempty : ops ≠ []) :
    ∃ first ∈ ops, ∀ op ∈ ops, op.output.getD op.input = first.input := by
  cases ops with
  | nil => exact False.elim (nonempty rfl)
  | cons head rest =>
    obtain ⟨next, ⟨ret, rfl⟩, tail⟩ := replay
    refine ⟨head, List.mem_cons_self, ?_⟩
    intro op mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [ret]
    · rw [replay_filled head.input tail op mem]
      rfl

private def offerKey (i : Fin n) : Key := ⟨i, 0⟩

/-- A one-shot context invokes every process's offer at the start, then
collects the actual replies emitted in a prefix of the register schedule. -/
def offerHistory [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) (schedule : Schedule n) (t : Nat) :
    History Bool (Option Bool) :=
  List.ofFn (fun i => .invoke (offerKey i) (inputs i)) ++
    (List.range t).filterMap (fun k =>
      (impl.execDecision (some ∘ inputs) schedule k).map (.respond (offerKey (schedule k))))

private theorem observed_reply [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool)) (inputs : Fin n → Bool)
    (schedule : Schedule n) {k t : Nat} (before : k < t) {old : Option Bool}
    (reply : impl.execDecision (some ∘ inputs) schedule k = some old) :
    ∃ r : Fin (offerHistory impl inputs schedule t).length,
      (offerHistory impl inputs schedule t).get r = .respond (offerKey (schedule k)) old := by
  have mem : Event.respond (offerKey (schedule k)) old ∈ offerHistory impl inputs schedule t :=
    List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨k, List.mem_range.mpr before, by simp [reply]⟩)
  obtain ⟨r, valid, hit⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨r, valid⟩, hit⟩

private theorem attributed_input [DecidableEq Addr]
    {impl : Program n Addr Val Local (Option Bool)} {inputs : Fin n → Bool}
    {schedule : Schedule n} {t : Nat} {op : Chosen (offerHistory impl inputs schedule t)}
    (valid : op.Valid) : ∃ i, op.key = offerKey i ∧ op.input = inputs i := by
  have mem : Event.invoke op.key op.input ∈ offerHistory impl inputs schedule t :=
    valid.1 ▸ List.get_mem _ _
  rcases List.mem_append.mp mem with invocation | response
  · obtain ⟨i, hit⟩ := List.mem_ofFn.mp invocation
    injection hit with key input
    exact ⟨i, key.symm, input.symm⟩
  · obtain ⟨k, _, hit⟩ := List.mem_filterMap.mp response
    cases reply : impl.execDecision (some ∘ inputs) schedule k <;> simp [reply] at hit

/-- All replies observed through the given prefix resolve to a single
proposed input. No agreement property is imposed on the implementation. -/
theorem prefix_replies_agree [DecidableEq Addr]
    {impl : Program n Addr Val Local (Option Bool)} {inputs : Fin n → Bool}
    {schedule : Schedule n} {t : Nat} {ops : List (Chosen (offerHistory impl inputs schedule t))}
    (linear : Linearization offerStep none (offerHistory impl inputs schedule t) ops)
    (nonempty : ops ≠ []) :
    ∃ winner : Fin n, ∀ k < t, ∀ old : Option Bool,
      impl.execDecision (some ∘ inputs) schedule k = some old →
      old.getD (inputs (schedule k)) = inputs winner := by
  obtain ⟨first, firstMem, agrees⟩ := replay_offer_winner linear.2.1 nonempty
  obtain ⟨winner, _, chosenInput⟩ := attributed_input (linear.1.2.1 first firstMem)
  refine ⟨winner, ?_⟩
  intro k before old reply
  obtain ⟨r, seen⟩ := observed_reply impl inputs schedule before reply
  have covered := linear.1.2.2.2 r (by rw [seen]; rfl)
  obtain ⟨op, opMem, opReply⟩ := List.mem_map.mp covered
  have valid := linear.1.2.1 op opMem
  have returned := valid.2
  rw [opReply] at returned
  have responseEq := returned.2
  rw [seen] at responseEq
  injection responseEq with key output
  obtain ⟨port, portKey, portInput⟩ := attributed_input valid
  have isPort : schedule k = port :=
    Fin.ext (congrArg Key.process (key.trans portKey))
  have selected := agrees op opMem
  rwa [← output, portInput, ← isPort, chosenInput] at selected

private theorem raw_reply_of_execDecision [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) (schedule : Schedule n) (k : Nat) {decision : Bool}
    (hit : (program impl).execDecision inputs schedule k = some decision) :
    ∃ old : Option Bool, impl.execDecision (some ∘ inputs) schedule k = some old ∧
      old.getD (inputs (schedule k)) = decision := by
  rw [execDecision_correspondence] at hit
  cases reply : impl.execDecision (some ∘ inputs) schedule k with
  | none => simp [reply] at hit
  | some old => exact ⟨old, rfl, by simpa [reply] using hit⟩

private theorem wrapped_prefix_decision [DecidableEq Addr]
    (impl : Program n Addr Val Local (Option Bool))
    (inputs : Fin n → Bool) (schedule : Schedule n) (t : Nat) {decision : Bool}
    (decided : (program impl).PrefixDecided inputs (Schedule.take schedule t) decision) :
    ∃ k < t, ∃ old : Option Bool, impl.execDecision (some ∘ inputs) schedule k = some old ∧
      old.getD (inputs (schedule k)) = decision := by
  obtain ⟨event, mem, hit⟩ := decided
  obtain ⟨k, before, rfl⟩ :=
    ((program impl).mem_runEvents_take_iff inputs schedule event t).mp mem
  exact ⟨k, before, raw_reply_of_execDecision impl inputs schedule k hit⟩

private theorem selected_nonempty_of_reply [DecidableEq Addr]
    {impl : Program n Addr Val Local (Option Bool)} {inputs : Fin n → Bool}
    {schedule : Schedule n} {t : Nat} {ops : List (Chosen (offerHistory impl inputs schedule t))}
    (linear : Linearization offerStep none (offerHistory impl inputs schedule t) ops)
    {k : Nat} (before : k < t) {old : Option Bool}
    (reply : impl.execDecision (some ∘ inputs) schedule k = some old) : ops ≠ [] := by
  obtain ⟨r, seen⟩ := observed_reply impl inputs schedule before reply
  have covered := linear.1.2.2.2 r (by rw [seen]; rfl)
  rintro rfl
  cases covered

/-- At least two processes cannot implement the one-shot offer instance of
general RMW in the Chapter 12 deterministic total-step read/write model with
one-stop termination. The termination premise describes schedules with at
most one noncofinal process. The safety premise refers to actual reply events
in finite schedule prefixes. The wrapped client computes agreement from
the returned old values and so contradicts the read/write lower bound. -/
theorem no_one_stop_read_write_offer [DecidableEq Addr] (population : 2 ≤ n)
    (impl : Program n Addr Val Local (Option Bool))
    (atomic : ∀ inputs schedule t, ∃ ops,
      Linearization offerStep none (offerHistory impl inputs schedule t) ops)
    (terminates : ∀ (stopped : Option (Fin n)) (inputs : Fin n → Bool) (schedule : Schedule n),
      (∀ j, some j ≠ stopped → Cofinal schedule j) →
      ∀ i, Cofinal schedule i →
        ∃ k, schedule k = i ∧ ∃ old : Option Bool,
          impl.execDecision (some ∘ inputs) schedule k = some old) : False := by
  apply ReadWriteSingleFailure.core_theorem_12_8 population (program impl)
  constructor
  · intro inputs schedulePrefix a b seenA seenB
    obtain ⟨port, _⟩ := (program impl).prefixDecided_iff_exists_decide .. |>.mp seenA
    let schedule := Schedule.prepend schedulePrefix (Schedule.const port)
    have prefixEq : Schedule.take schedule schedulePrefix.length = schedulePrefix :=
      Schedule.take_prepend_length _ _
    rw [← prefixEq] at seenA seenB
    obtain ⟨k, beforeK, oldK, replyK, valueK⟩ :=
      wrapped_prefix_decision impl inputs schedule schedulePrefix.length seenA
    obtain ⟨l, beforeL, oldL, replyL, valueL⟩ :=
      wrapped_prefix_decision impl inputs schedule schedulePrefix.length seenB
    obtain ⟨ops, linear⟩ := atomic inputs schedule schedulePrefix.length
    obtain ⟨_, same⟩ :=
      prefix_replies_agree linear (selected_nonempty_of_reply linear beforeK replyK)
    exact valueK.symm.trans ((same k beforeK oldK replyK).trans
      ((same l beforeL oldL replyL).symm.trans valueL))
  · intro inputs value schedulePrefix decision all decided
    obtain ⟨port, _⟩ := (program impl).prefixDecided_iff_exists_decide .. |>.mp decided
    let schedule := Schedule.prepend schedulePrefix (Schedule.const port)
    have prefixEq : Schedule.take schedule schedulePrefix.length = schedulePrefix :=
      Schedule.take_prepend_length _ _
    rw [← prefixEq] at decided
    obtain ⟨k, before, old, reply, valueEq⟩ :=
      wrapped_prefix_decision impl inputs schedule schedulePrefix.length decided
    obtain ⟨ops, linear⟩ := atomic inputs schedule schedulePrefix.length
    obtain ⟨winner, same⟩ :=
      prefix_replies_agree linear (selected_nonempty_of_reply linear before reply)
    exact valueEq.symm.trans ((same k before old reply).trans (all winner))
  · intro stopped inputs schedule cofinal i live
    obtain ⟨k, actor, old, returned⟩ := terminates stopped inputs schedule cofinal i live
    refine ⟨k, old.getD (inputs (schedule k)), ?_⟩
    have decision : (program impl).execDecision inputs schedule k =
        some (old.getD (inputs (schedule k))) := by
      rw [execDecision_correspondence, returned]
      rfl
    have event := (ReadWriteWaitFree.Event.decisionVal?_eq_some_iff _ _).mp decision
    obtain ⟨j, hit⟩ := event
    have who : j = i := by
      have owner := (program impl).execEvent_actor inputs schedule k
      rw [hit] at owner
      exact owner.trans actor
    subst j
    exact (ReadWriteWaitFree.Event.decisionOf?_eq_some_iff ..).mpr hit

/-- Realize the raw register schedules as fair executions with explicit stops.
An implementation that ensures each surviving caller gets a reply under
one stopping failure therefore meets the scheduler premise of the lower bound. -/
theorem no_one_stop_read_write_offer_of_fair_traces [DecidableEq Addr] (population : 2 ≤ n)
    (impl : Program n Addr Val Local (Option Bool))
    (atomic : ∀ inputs schedule t, ∃ ops,
      Linearization offerStep none (offerHistory impl inputs schedule t) ops)
    (terminates : ∀ trace, IOA.IsFairTrace impl.stoppingMachine.tasks trace →
      StoppingRMWAgreement.UserWellFormed trace →
      StoppingRMWAgreement.FFailureTermination 1 trace) : False := by
  apply no_one_stop_read_write_offer population impl atomic
  intro stopped inputs schedule cofinal i live
  let m := impl.stoppingMachine
  let args := some ∘ inputs
  let cuts := StoppingSchedule.Machine.finiteCuts schedule
  let trace := m.trace args cuts
  have allInvoked : StoppingRMWAgreement.AllInit trace := by
    intro j
    obtain ⟨k, hk⟩ := m.trace_has_input args cuts j
    exact ⟨k, args j, hk⟩
  obtain ⟨k, old, reply⟩ :=
    terminates trace (m.trace_isFairTrace args cuts) (m.trace_wellFormed args cuts)
      allInvoked (m.trace_stoppedCount_le_one args cuts stopped cofinal) i
      (m.cofinal_survives args cuts live)
  obtain ⟨t, actor, returned⟩ :=
    (m.trace_decision_iff args cuts).mp ⟨k, reply⟩
  rw [impl.stoppingMachine_config] at returned
  refine ⟨t, actor, old, ?_⟩
  change impl.stepDecision (impl.execConfig args schedule t) (schedule t) = some old
  rwa [actor]

end DistributedAlgorithms.SharedMemory.RMWOneStopClient
