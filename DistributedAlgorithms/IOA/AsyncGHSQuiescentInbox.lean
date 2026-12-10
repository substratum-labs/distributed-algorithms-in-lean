import DistributedAlgorithms.IOA.AsyncGHSChangeRootFinite
import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport
import DistributedAlgorithms.IOA.AsyncGHSBranchParentCompletion

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in

private theorem local_inbox_length_le_without_receive {i s t a}
    (move : localStep G i s a t)
    (none : ∀ p m, a ≠ .receive p m) : t.inbox.length ≤ s.inbox.length := by
  cases a with
  | respond _ x => exact x.elim
  | receive p m => exact (none p m rfl).elim
  | stop => obtain ⟨_,rfl⟩ := move; exact le_rfl
  | send => obtain ⟨_,_,_,_,rfl⟩ := move; exact le_rfl
  | invoke i x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact le_rfl
    · rw [wake_inbox]
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    cases front : s.inbox with
    | nil => simp [handle,front]
    | cons packet tail =>
      obtain ⟨p,m⟩ := packet
      have shape := dispatch_inbox_shape (G.incident i) G.weight {s with inbox := tail} p m
      simp only [handle,front,List.length_cons]
      rcases shape with popped | rotated
      · simp [popped]
      · simp [rotated]

/-- With no subsequent physical receives, inbox lengths eventually
stabilize, even if deferred packets are still serviced repeatedly. -/
theorem quiescent_inbox_length_stabilizes (run : r.IsExecution (network G)) {b : Nat}
    (quiet : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.receive p m,t)) (i : Node) :
    ∃ h ≥ b, ∀ n ≥ h, (r.stateAt n (.inl i)).inbox.length = (r.stateAt h (.inl i)).inbox.length := by
  classical
  let length (n : Nat) := (r.stateAt n (.inl i)).inbox.length
  have mono {h n} (start : b ≤ h) (before : h ≤ n) : length n ≤ length h := by
    induction before with
    | refl => exact le_rfl
    | @step n previous ih =>
      apply le_trans _ ih
      cases event : r.events.get? n with
      | none => simp [length,Path.stateAt,event]
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
          (run.2 n a t event).2 (.inl i)
        have state : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
        change (r.stateAt (n+1) (.inl i)).inbox.length ≤ (r.stateAt n (.inl i)).inbox.length
        rw [state]
        unfold Participates at part
        split at part
        · rw [part]
        · exact local_inbox_length_le_without_receive part (fun p m same =>
            quiet n (start.trans previous) p m t (same ▸ event))
  let attained (v : Nat) := ∃ h ≥ b, length h = v
  have hasLength : ∃ v, attained v := ⟨length b,b,le_rfl,rfl⟩
  obtain ⟨h,after,best⟩ := Nat.find_spec hasLength
  refine ⟨h,after,fun n later => le_antisymm (mono after later) ?_⟩
  change length h ≤ length n

  rw [best]
  exact Nat.find_min' hasLength ⟨n,after.trans later,rfl⟩

/-- The conditions under which service re-enqueues its head instead
of consuming it. For Connect and Test the guards use the awake state. -/
def DeferredAt (ports : List Port) (w : Port → Nat) (s : State Port) (p : Port) : Packet → Prop
  | .connect l => ¬ CompletedConnect ports w s p l
  | .test l _ => (wake ports w s).level < l
  | .report _ => s.parent = some p ∧ s.phase = .searching
  | _ => False

private theorem dispatch_length_increases_only_on_deferral
    (ports : List Port) (w : Port → Nat) (s : State Port) (p : Port) (m : Packet)
    (same : (dispatch ports w s p m).inbox.length = s.inbox.length + 1) :
    DeferredAt ports w s p m := by
  cases m with
  | connect l =>
    change (receiveConnect ports w s p l).inbox.length = s.inbox.length + 1 at same
    unfold DeferredAt CompletedConnect receiveConnect at *
    dsimp only at same ⊢
    split at same
    · split at same
      · simp [select] at same
      · split at same <;> simp [emit,select] at same
    · split at same
      · tauto
      · simp [emit] at same
  | initiate l f mode =>
    change (receiveInitiate ports w s p l f mode).inbox.length = s.inbox.length + 1 at same
    unfold receiveInitiate at same
    dsimp only at same
    split at same <;> simp at same
  | test l f =>
    change (receiveTest ports w s p l f).inbox.length = s.inbox.length + 1 at same
    unfold receiveTest at same
    dsimp only at same
    split at same
    · assumption
    · split at same
      · simp [emit] at same
      · split at same <;> simp [emit] at same
  | accept => simp [dispatch] at same
  | reject => simp [dispatch] at same
  | report v =>
    change (receiveReport s p v).inbox.length = s.inbox.length + 1 at same
    unfold receiveReport at same
    split at same
    · simp at same
    · split at same
      · simp_all [DeferredAt]
      · split at same
        · simp at same
        · split at same <;> simp at same
  | changeRoot => simp [dispatch] at same

variable [Countable Node] [Countable Port]

/-- Once receives cease, a live awake nonhalted process eventually
only retains packets that reach an actual deferred handler. -/
theorem fair_quiescent_inbox_contains_only_eventual_deferrals
    (fair : r.IsFairExecution (tasks G)) {b : Nat} {i : Node}
    (quiet : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.receive p m,t))
    (live : ∀ n, b ≤ n → (r.stateAt n (.inl i)).stopped = false)
    (awake : ∀ n, b ≤ n → (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : ∀ n, b ≤ n → (r.stateAt n (.inl i)).phase ≠ .halted) :
    ∃ h ≥ b, ∀ n ≥ h, ∀ p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
      ∃ j ≥ n, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
        (r.stateAt j (.inl i)).inbox = (p,m) :: tail ∧
        DeferredAt (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} p m := by
  obtain ⟨h,after,constant⟩ := quiescent_inbox_length_stabilizes fair.1 quiet i
  refine ⟨h,after,?_⟩
  intro n later p m pending
  obtain ⟨off,position⟩ := List.mem_iff_getElem?.mp pending
  obtain ⟨j,served,t,tail,event,head,_⟩ := fair_buffered_occurrence_eventually_serviced fair position
    (fun q next => live q (after.trans (later.trans next)))
    (fun q next => awake q (after.trans (later.trans next)))
    (fun q next => active q (after.trans (later.trans next)))
  have effect := service_head_effect fair.1.2 event head
  have phase := (constant _ ((later.trans served).trans (Nat.le_succ j))).trans
    (constant _ (later.trans served)).symm
  have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  rw [next,effect,head,List.length_cons] at phase
  exact ⟨j,served,t,tail,event,head,dispatch_length_increases_only_on_deferral _ _ _ _ _ phase⟩

omit [Countable Port] in
private theorem dispatch_awake_deferral_is_rotation
    (ports : List Port) (w : Port → Nat) {s : State Port} {p m}
    (awake : s.phase ≠ .asleep) (deferred : DeferredAt ports w s p m) :
    dispatch ports w s p m = {s with inbox := s.inbox ++ [(p,m)]} := by
  cases m with
  | connect l =>
    change ¬ CompletedConnect ports w s p l at deferred
    unfold CompletedConnect at deferred
    have lower : ¬ l < (wake ports w s).level := fun h => deferred (Or.inl h)
    have basic : (wake ports w s).status p = .basic := by
      by_contra other
      exact deferred (Or.inr other)
    change receiveConnect ports w s p l = _
    unfold receiveConnect
    rw [ite_eq_right lower,ite_eq_left basic]
    simp [wake,awake,defer]
  | test l f =>
    change (wake ports w s).level < l at deferred
    change receiveTest ports w s p l f = _
    unfold receiveTest
    rw [ite_eq_left deferred]
    simp [wake,awake,defer]
  | report v =>
    obtain ⟨parent,searching⟩ : s.parent = some p ∧ s.phase = .searching := deferred
    simp [dispatch,receiveReport,parent,searching,defer]
  | initiate | accept | reject | changeRoot => exact False.elim deferred

/-- On a physically quiet suffix a continuously live, awake
process eventually either has no queued requests or only rotates queued
requests. All parts of its state other than the inbox then stay fixed. -/
theorem fair_quiescent_active_state_frozen_except_inbox
    (fair : r.IsFairExecution (tasks G)) {b : Nat} {i : Node}
    (noReceive : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.receive p m,t))
    (noSend : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.send p m,t))
    (live : ∀ n, b ≤ n → (r.stateAt n (.inl i)).stopped = false)
    (awake : ∀ n, b ≤ n → (r.stateAt n (.inl i)).phase ≠ .asleep) :
    ∃ h ≥ b, ∀ n ≥ h,
      {r.stateAt n (.inl i) with inbox := []} = {r.stateAt h (.inl i) with inbox := []} := by
  obtain ⟨h,after,constant⟩ := quiescent_inbox_length_stabilizes fair.1 noReceive i
  refine ⟨h,after,fun n later => ?_⟩
  induction later with
  | refl => rfl
  | @step n previous ih =>
    apply Eq.trans _ ih
    cases event : r.events.get? n with
    | none => simp [Path.stateAt,event]
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [next]
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (fair.1.2 n _ t event).2 (.inl i)
      unfold Participates at part
      split at part
      · rw [part]
      · have part : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
        cases a with
        | respond _ x => exact x.elim
        | receive p m => exact (noReceive n (after.trans previous) p m t event).elim
        | send p m => exact (noSend n (after.trans previous) p m t event).elim
        | stop q =>
          obtain ⟨_,effect⟩ := part
          have liveAfter := live (n+1) (after.trans (Nat.le_trans previous (Nat.le_succ n)))
          rw [next,effect] at liveAfter
          cases liveAfter
        | invoke q x =>
          cases x
          obtain ⟨_,effect⟩ := part
          rw [effect]
          simp [wakeInput,wake,live n (after.trans previous),awake n (after.trans previous)]
        | internal q x =>
          cases x
          obtain ⟨_,_,_,nonempty,_,effect⟩ := part
          obtain ⟨⟨p,m⟩,tail,front⟩ := List.exists_cons_of_ne_nil nonempty
          have same := (constant (n+1) (Nat.le_trans previous (Nat.le_succ n))).trans (constant n previous).symm
          simp only [next,effect,handle,front,List.length_cons] at same
          have deferred := dispatch_length_increases_only_on_deferral _ _ _ _ _ same
          have rotation := dispatch_awake_deferral_is_rotation (G.incident i) G.weight
            (s := {r.stateAt n (.inl i) with inbox := tail}) (awake n (after.trans previous)) deferred
          rw [effect]
          simp only [handle,front,rotation]

/-- Every message remaining at an eventually quiescent active
process is deferred in the observed state. This classifies the
residual inbox, not just the packets eventually received. -/
theorem fair_quiescent_active_inbox_only_deferred
    (fair : r.IsFairExecution (tasks G)) {b : Nat} {i : Node}
    (noReceive : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.receive p m,t))
    (noSend : ∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.send p m,t))
    (live : ∀ n, b ≤ n → (r.stateAt n (.inl i)).stopped = false)
    (awake : ∀ n, b ≤ n → (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : ∀ n, b ≤ n → (r.stateAt n (.inl i)).phase ≠ .halted) :
    ∃ h ≥ b, ∀ n ≥ h, ∀ p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) p m := by
  obtain ⟨a,aAfter,services⟩ := fair_quiescent_inbox_contains_only_eventual_deferrals
    fair noReceive live awake active
  obtain ⟨s,sAfter,frozen⟩ := fair_quiescent_active_state_frozen_except_inbox
    fair noReceive noSend live awake
  refine ⟨max a s,aAfter.trans (le_max_left ..),?_⟩
  intro n after p m pending
  obtain ⟨j,served,u,tail,event,head,deferred⟩ :=
    services n ((le_max_left ..).trans after) p m pending
  have nFrozen := (le_max_right a s).trans after
  have same := (frozen j (nFrozen.trans served)).trans (frozen n nFrozen).symm
  have frame : {r.stateAt j (.inl i) with inbox := tail} = {r.stateAt n (.inl i) with inbox := tail} :=
    congrArg (fun s : State Port => {s with inbox := tail}) same
  rw [frame] at deferred
  have awakeNow := awake n (sAfter.trans nFrozen)
  cases m <;> simp [DeferredAt,CompletedConnect,wake,awakeNow] at deferred ⊢ <;> assumption

/-- With a Branch forest, either physical traffic becomes quiet and
each continuously awake active process retains only deferred inputs,
or both directions of an actual selected edge carry unbounded routing. -/
theorem branch_forest_eventual_local_deferrals_or_reciprocal
    [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    (∃ b, (∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.send p m,t)) ∧
      (∀ n ≥ b, ∀ p m t, r.events.get? n ≠ some (.receive p m,t)) ∧
      ∀ i, (∀ n ≥ b, (r.stateAt n (.inl i)).phase ≠ .asleep) →
        (∀ n ≥ b, (r.stateAt n (.inl i)).phase ≠ .halted) →
        ∃ h ≥ b, ∀ n ≥ h, ∀ p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
          DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) p m) ∨
      ∃ b p, MutualBranchBest W.toLinks (r.stateAt b) p ∧
        UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (W.reverse p) := by
  rcases branch_forest_all_traffic_finite_or_reciprocal W fair live onePort forest with
    ⟨b,noSend,noReceive⟩ | loops
  · refine Or.inl ⟨b,noSend,noReceive,fun i awake active => ?_⟩
    exact fair_quiescent_active_inbox_only_deferred fair noReceive noSend
      (fun n _ => live n i) awake active
  · exact Or.inr loops

/-- A strict level decrease anywhere between two state boundaries. -/
def LevelDropsBetween (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (a b : Nat) : Prop :=
  ∃ j, a ≤ j ∧ j < b ∧ (r.stateAt (j+1) (.inl i)).level < (r.stateAt j (.inl i)).level

omit [Countable Node] [Countable Port] [DecidableEq Node] [DecidableEq Port] in
private theorem level_le_of_no_drop {i a b} (ordered : a ≤ b)
    (noDrop : ¬ LevelDropsBetween r i a b) :
    (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
  induction ordered with
  | refl => exact le_rfl
  | @step n earlier ih =>
    have previous := ih (fun ⟨j,start,finish,drop⟩ => noDrop ⟨j,start,finish.trans (Nat.lt_succ_self n),drop⟩)
    have next : (r.stateAt n (.inl i)).level ≤ (r.stateAt (n+1) (.inl i)).level := by
      exact Nat.le_of_not_gt (fun drop => noDrop ⟨n,earlier,Nat.lt_succ_self n,drop⟩)
    exact previous.trans next

omit [Countable Node] [Countable Port] in
/-- A real deferred Test has an earlier physical send above the
receiver's current level. If the current sender does not still
stand above the receiver, it underwent an actual level decrease. -/
theorem deferred_test_has_higher_sender_or_level_drop
    (run : r.IsExecution (network G)) {n i p l f}
    (queued : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox)
    (deferred : DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) p (.test l f)) :
    ∃ a < n, ∃ t, r.events.get? a = some (.send (G.reverse p) (.test l f),t) ∧
      (r.stateAt n (.inl i)).level < l ∧
      ((r.stateAt n (.inl i)).level < (r.stateAt n (.inl (G.target p))).level ∨
        LevelDropsBetween r (G.target p) a n) := by
  obtain ⟨_,d,dEarlier,u,received⟩ := inbox_packet_has_receive run n queued
  obtain ⟨a,earlier,t,sent,rank⟩ := receive_has_wire_occurrence run received
  have current := (sent_test_has_current_metadata run sent).1
  rw [G.source_reverse] at current
  have wakeLevel := wake_keeps_level_of_sleep_zero (ports := G.incident i) (w := G.weight)
    (s := r.stateAt n (.inl i)) (fun sleeping => coreless_level_invariant.stateAt run n i
      (sleeping_core_invariant.stateAt run n i sleeping))
  have receiver : (r.stateAt n (.inl i)).level < l := wakeLevel ▸ deferred
  refine ⟨a,earlier.trans dEarlier,t,sent,receiver,?_⟩
  by_cases drop : LevelDropsBetween r (G.target p) a n
  · exact Or.inr drop
  · exact Or.inl (receiver.trans_le (current.symm.trans_le
      (level_le_of_no_drop (earlier.trans dEarlier).le drop)))

omit [Countable Node] [Countable Port] in
/-- A real deferred Connect has an earlier physical send at or above
its receiver's current level. Its sender remains at or above that
level unless it had an actual level decrease. -/
theorem deferred_connect_has_at_least_sender_or_level_drop
    (run : r.IsExecution (network G)) {n i p l}
    (queued : (p,Packet.connect l) ∈ (r.stateAt n (.inl i)).inbox)
    (deferred : DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) p (.connect l)) :
    ∃ a < n, ∃ t, r.events.get? a = some (.send (G.reverse p) (.connect l),t) ∧
      (r.stateAt n (.inl i)).level ≤ l ∧
      ((r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl (G.target p))).level ∨
        LevelDropsBetween r (G.target p) a n) := by
  obtain ⟨_,d,dEarlier,u,received⟩ := inbox_packet_has_receive run n queued
  obtain ⟨a,earlier,t,sent,rank⟩ := receive_has_wire_occurrence run received
  have current := sent_connect_advertises_level run sent
  rw [G.source_reverse] at current
  have wakeLevel := wake_keeps_level_of_sleep_zero (ports := G.incident i) (w := G.weight)
    (s := r.stateAt n (.inl i)) (fun sleeping => coreless_level_invariant.stateAt run n i
      (sleeping_core_invariant.stateAt run n i sleeping))
  have pending : ¬ CompletedConnect (G.incident i) G.weight (r.stateAt n (.inl i)) p l := deferred
  have receiver : (r.stateAt n (.inl i)).level ≤ l := by
    by_contra! smaller
    exact pending (Or.inl (smaller.trans_eq wakeLevel.symm))
  refine ⟨a,earlier.trans dEarlier,t,sent,receiver,?_⟩
  by_cases drop : LevelDropsBetween r (G.target p) a n
  · exact Or.inr drop
  · exact Or.inl (receiver.trans (current.trans_le
      (level_le_of_no_drop (earlier.trans dEarlier).le drop)))

/-- Physical silence under fairness empties every wire, and every
outbox of a continuously live endpoint. Inboxes may still hold a
deferred input. -/
theorem fair_physically_quiet_wire_and_outbox_empty
    (fair : r.IsFairExecution (tasks G)) {n : Nat}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false) :
    (∀ p, wirePackets (r.stateAt n) p = []) ∧
      (∀ i, (r.stateAt n (.inl i)).outbox = []) := by
  constructor
  · intro p
    by_contra! nonempty
    obtain ⟨m,rest,shape⟩ := List.exists_cons_of_ne_nil nonempty
    have pending : m ∈ wirePackets (r.stateAt n) p := shape.symm ▸ List.mem_cons_self ..
    obtain ⟨j,after,t,received⟩ := fair_wire_packet_eventually_received fair pending
    exact noReceive j after p m t received
  · intro i
    by_contra! nonempty
    obtain ⟨⟨p,m⟩,rest,shape⟩ := List.exists_cons_of_ne_nil nonempty
    have pending : (p,m) ∈ (r.stateAt n (.inl i)).outbox := shape.symm ▸ List.mem_cons_self ..
    exact fair_no_staged_packet_after_send_cutoff fair (fun j later => live j later i)
      (fun j later t => noSend j later p m t) pending

/-- In a quiet state with only deferred inbox entries at both endpoints,
an outstanding probe must still have a forward Test or a crossed Test
on the reverse direction. Both alternatives identify an actual packet;
there are no pending physical queues or explicit replies. -/
theorem outstanding_probe_has_quiet_inbox_test
    (fair : r.IsFairExecution (tasks G)) {n p}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (testing : (r.stateAt n (.inl (G.source p))).testing = some p)
    (sourceDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
      DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m)
    (targetDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.target p))).inbox →
      DeferredAt (G.incident (G.target p)) G.weight (r.stateAt n (.inl (G.target p))) q m) :
    (∃ l f, (G.reverse p,Packet.test l f) ∈ (r.stateAt n (.inl (G.target p))).inbox ∧
      DeferredAt (G.incident (G.target p)) G.weight (r.stateAt n (.inl (G.target p)))
        (G.reverse p) (.test l f)) ∨
    ((r.stateAt n (.inl (G.target p))).status (G.reverse p) = .rejected ∧
      ∃ l f, (p,Packet.test l f) ∈ (r.stateAt n (.inl (G.source p))).inbox ∧
        DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) p (.test l f)) := by
  obtain ⟨emptyWire,emptyOutbox⟩ := fair_physically_quiet_wire_and_outbox_empty fair noReceive noSend live
  let s := r.stateAt n
  have buffer (e : Port) : pendingOn G s e = portPayloads (G.reverse e) (s (.inl (G.target e))).inbox := by
    unfold pendingOn s
    simp [emptyWire,emptyOutbox,portPayloads]
  have noReply : countOn G s (G.reverse p) testReply = 0 := by
    rw [countOn,buffer,G.reverse_reverse,G.target_reverse]
    apply List.countP_eq_zero.mpr
    intro m present
    have allowed := sourceDeferred p m (mem_portPayloads.mp present)
    cases m <;> simp_all [DeferredAt,testReply]
  have credit := count p
  change probeMessages G s p = _ at credit
  rw [probeMessages,testing,ite_eq_left rfl,noReply] at credit
  have onDirection {e} (positive : 0 < countOn G s e testPacket) :
      ∃ l f, (G.reverse e,Packet.test l f) ∈ (s (.inl (G.target e))).inbox := by
    rw [countOn,buffer] at positive
    obtain ⟨m,queued,isTest⟩ := List.countP_pos_iff.mp positive
    cases m <;> simp [testPacket] at isTest
    exact ⟨_,_,mem_portPayloads.mp queued⟩
  by_cases forward : 0 < countOn G s p testPacket
  · left
    obtain ⟨l,f,queued⟩ := onDirection forward
    exact ⟨l,f,queued,targetDeferred _ _ queued⟩
  · right
    have zero : countOn G s p testPacket = 0 := Nat.eq_zero_of_not_pos forward
    have rejected : (s (.inl (G.target p))).status (G.reverse p) = .rejected := by
      by_contra! notRejected
      simp [zero,notRejected] at credit
    have positive : 0 < countOn G s (G.reverse p) testPacket := by
      simp [zero,rejected] at credit
      omega
    obtain ⟨l,f,queued⟩ := onDirection positive
    rw [G.reverse_reverse,G.target_reverse] at queued
    exact ⟨rejected,l,f,queued,sourceDeferred _ _ queued⟩

/-- An outstanding probe between equal-level nodes in a quiet state
requires an earlier level decrease at one of its endpoints. The
result uses the actual outstanding Test in the corresponding inbox. -/
theorem equal_level_quiet_probe_requires_level_drop
    (fair : r.IsFairExecution (tasks G)) {n p}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (testing : (r.stateAt n (.inl (G.source p))).testing = some p)
    (sameLevel : (r.stateAt n (.inl (G.source p))).level = (r.stateAt n (.inl (G.target p))).level)
    (sourceDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
      DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m)
    (targetDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.target p))).inbox →
      DeferredAt (G.incident (G.target p)) G.weight (r.stateAt n (.inl (G.target p))) q m) :
    LevelDropsBetween r (G.source p) 0 n ∨ LevelDropsBetween r (G.target p) 0 n := by
  rcases outstanding_probe_has_quiet_inbox_test fair noReceive noSend live count testing
    sourceDeferred targetDeferred with ⟨l,f,queued,deferred⟩ | ⟨_,l,f,queued,deferred⟩
  · obtain ⟨a,_,_,_,_,higher | drop⟩ := deferred_test_has_higher_sender_or_level_drop fair.1 queued deferred
    · rw [G.target_reverse,sameLevel] at higher
      exact (Nat.lt_irrefl _ higher).elim
    · rw [G.target_reverse] at drop
      obtain ⟨j,_,prior,lower⟩ := drop
      exact Or.inl ⟨j,Nat.zero_le j,prior,lower⟩
  · obtain ⟨a,_,_,_,_,higher | drop⟩ := deferred_test_has_higher_sender_or_level_drop fair.1 queued deferred
    · rw [sameLevel] at higher
      exact (Nat.lt_irrefl _ higher).elim
    · obtain ⟨j,_,prior,lower⟩ := drop
      exact Or.inr ⟨j,Nat.zero_le j,prior,lower⟩

omit [Countable Node] [Countable Port] in
/-- At an awake process a deferred Connect is an actual one-sided
attachment. Its source is Branch while this receiver is still Basic. -/
theorem deferred_connect_exposes_unilateral_branch
    (run : r.IsExecution (network G)) {n i p l}
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (queued : (p,Packet.connect l) ∈ (r.stateAt n (.inl i)).inbox)
    (deferred : DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) p (.connect l)) :
    G.source p = i ∧ (r.stateAt n (.inl i)).status p = .basic ∧
      HasBranch (r.stateAt n) (G.target p) (G.reverse p) := by
  obtain ⟨owner,remote⟩ := inbox_connect_has_remote_branch run n queued
  have pending : ¬ CompletedConnect (G.incident i) G.weight (r.stateAt n (.inl i)) p l := deferred
  have basis : (r.stateAt n (.inl i)).status p = .basic := by
    by_contra different
    apply pending
    exact Or.inr (by simpa [wake,awake] using different)
  exact ⟨owner,basis,remote⟩

omit [Countable Node] [Countable Port] in
/-- In a quiet equal-level component with no earlier level decrease
and bilateral Branch marks, the only residual inputs at an awake
process are parent Reports deferred while it is searching. -/
theorem quiet_equal_level_bilateral_inbox_only_parent_reports
    (run : r.IsExecution (network G)) {n i}
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (defers : ∀ p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) p m)
    (peerLevel : ∀ p, G.source p = i →
      (r.stateAt n (.inl (G.target p))).level = (r.stateAt n (.inl i)).level)
    (hasNoDrop : ∀ p, G.source p = i → ¬ LevelDropsBetween r (G.target p) 0 n)
    (bilateral : ∀ p, G.source p = i → HasBranch (r.stateAt n) (G.target p) (G.reverse p) →
      HasBranch (r.stateAt n) i p) :
    ∀ p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox → ∃ v,
      m = .report v ∧ (r.stateAt n (.inl i)).parent = some p ∧
        (r.stateAt n (.inl i)).phase = .searching := by
  intro p m queued
  have deferred := defers p m queued
  cases m with
  | connect l =>
    obtain ⟨owner,basic,remote⟩ := deferred_connect_exposes_unilateral_branch run awake queued deferred
    exact Status.noConfusion (basic.symm.trans (bilateral p owner remote))
  | test l f =>
    have owner := (inbox_packet_has_receive run n queued).1
    obtain ⟨a,_,_,_,_,higher | drop⟩ := deferred_test_has_higher_sender_or_level_drop run queued deferred
    · rw [peerLevel p owner] at higher
      exact (Nat.lt_irrefl _ higher).elim
    · obtain ⟨j,_,prior,lower⟩ := drop
      exact (hasNoDrop p owner ⟨j,Nat.zero_le j,prior,lower⟩).elim
  | report v => exact ⟨v,rfl,deferred⟩
  | initiate | accept | reject | changeRoot => exact False.elim deferred

section SearchingWork

omit [Countable Node] [Countable Port] in
/-- A searching state has a parent and an outstanding local probe or
at least one report credit. -/
def SearchingWork (s : State Port) : Prop :=
  s.phase = .searching → ∃ p, s.parent = some p ∧ (0 < s.reportsDue ∨ s.testing ≠ none)

private def ParentIfSearching (s : State Port) : Prop :=
  s.phase = .searching → ∃ p, s.parent = some p

omit [DecidableEq Port] [Countable Port] in
private theorem SearchingWork.parent {s : State Port} (work : SearchingWork s) : ParentIfSearching s :=
  fun searching => (work searching).imp fun _ result => result.1

omit [DecidableEq Port] [Countable Port] in
private theorem relayReport_searching_work {s : State Port} (parent : ParentIfSearching s) :
    SearchingWork (relayReport s) := by
  unfold relayReport
  split
  · rename_i resolved
    split
    · rename_i notParent
      intro searching
      obtain ⟨p,equal⟩ := parent searching
      rw [equal] at notParent
      cases notParent
    · simp [SearchingWork,emit]
  · rename_i unresolved
    intro searching
    obtain ⟨p,equal⟩ := parent searching
    refine ⟨p,equal,?_⟩
    by_cases positive : 0 < s.reportsDue
    · exact Or.inl positive
    · exact Or.inr fun noProbe => unresolved ⟨by omega,noProbe⟩

omit [DecidableEq Port] [Countable Port] in
private theorem probe_searching_work (ports : List Port) (w : Port → Nat) {s : State Port}
    (parent : ParentIfSearching s) : SearchingWork (probe ports w s) := by
  unfold probe
  split
  · exact relayReport_searching_work parent
  · intro searching
    obtain ⟨p,equal⟩ := parent searching
    exact ⟨p,equal,Or.inr (by simp [emit])⟩

omit [Countable Port] in
private theorem wake_searching_work (ports : List Port) (w : Port → Nat) {s : State Port}
    (work : SearchingWork s) : SearchingWork (wake ports w s) := by
  unfold wake
  split
  · split <;> simp [SearchingWork,emit,select]
  · exact work

omit [Countable Port] in
private theorem reject_searching_work {s : State Port} {p : Port} (work : SearchingWork s) :
    SearchingWork (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact work

omit [DecidableEq Port] [Countable Port] in
private theorem best_parent_if_searching {s : State Port} {p : Port} {v : Option Nat}
    (parent : ParentIfSearching s) : ParentIfSearching (updateBest s p v) := by
  unfold updateBest
  split <;> exact parent

omit [Countable Port] in
private theorem follow_searching_work {s : State Port} (work : SearchingWork s) :
    SearchingWork (followBest s) := by
  unfold followBest
  split
  · exact work
  · split <;> exact work

omit [Countable Port] in
private theorem dispatch_searching_work (ports : List Port) (w : Port → Nat)
    {s : State Port} (p : Port) (m : Packet) (work : SearchingWork s) :
    SearchingWork (dispatch ports w s p m) := by
  have woken := wake_searching_work ports w work
  cases m with
  | connect l =>
    change SearchingWork (receiveConnect ports w s p l)
    unfold receiveConnect
    dsimp only
    split
    · split
      · exact woken
      · split
        · intro searching
          obtain ⟨q,parent,_⟩ := woken searching
          exact ⟨q,parent,Or.inl (Nat.zero_lt_succ _)⟩
        · exact woken
    · split <;> exact woken
  | initiate l f mode =>
    cases mode with
    | settled => simp [SearchingWork,dispatch,receiveInitiate]
    | searching =>
      simp only [dispatch,receiveInitiate,ite_true]
      apply probe_searching_work
      intro _
      exact ⟨p,rfl⟩
  | test l f =>
    change SearchingWork (receiveTest ports w s p l f)
    unfold receiveTest
    dsimp only
    split
    · exact woken
    · split
      · exact woken
      · split
        · exact probe_searching_work ports w (reject_searching_work woken).parent
        · exact reject_searching_work woken
  | accept =>
    exact relayReport_searching_work (best_parent_if_searching work.parent)
  | reject =>
    exact probe_searching_work ports w (reject_searching_work work).parent
  | report v =>
    change SearchingWork (receiveReport s p v)
    unfold receiveReport
    split
    · exact relayReport_searching_work (best_parent_if_searching work.parent)
    · split
      · exact work
      · split
        · exact follow_searching_work work
        · split
          · simp [SearchingWork]
          · exact work
  | changeRoot => exact follow_searching_work work

omit [Countable Node] [Countable Port] in
theorem searching_work_invariant :
    (network G).IsInvariant (fun s => ∀ i, SearchingWork (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s initialState i
    rw [initialState (.inl i)]
    simp [SearchingWork,initial]
  · intro s a t _ old step i
    have move := step.2 (.inl i)
    unfold Participates at move
    split at move
    · rw [move]
      exact old i
    · have actual : localStep G i (s (.inl i)) a (t (.inl i)) := move
      cases a with
      | respond _ x => exact x.elim
      | invoke q x =>
        cases x
        obtain ⟨_,effect⟩ := actual
        rw [effect]
        by_cases stopped : (s (.inl i)).stopped = true
        · simpa [wakeInput,stopped] using old i
        · simpa [wakeInput,stopped] using wake_searching_work (G.incident i) G.weight (old i)
      | stop | receive =>
        obtain ⟨_,effect⟩ := actual
        rw [effect]
        exact old i
      | send =>
        obtain ⟨_,_,_,_,effect⟩ := actual
        rw [effect]
        exact old i
      | internal q x =>
        cases x
        obtain ⟨_,_,_,nonempty,_,effect⟩ := actual
        obtain ⟨⟨p,m⟩,tail,front⟩ := List.exists_cons_of_ne_nil nonempty
        rw [effect]
        simp only [handle,front]
        exact dispatch_searching_work _ _ p m (old i)

end SearchingWork

/-- A searching node in the equal-level quiet case has an actual
undebited searching request, assuming exact probe accounting and
no earlier zero debit at that node. This isolates the subsequent
report-matching progress obligation. -/
theorem quiet_equal_level_searching_has_undebited_request
    (fair : r.IsFairExecution (tasks G)) {n i}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (searching : (r.stateAt n (.inl i)).phase = .searching)
    (ownerDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (G.incident i) G.weight (r.stateAt n (.inl i)) q m)
    (peerDeferred : ∀ p, G.source p = i → ∀ q m,
      (q,m) ∈ (r.stateAt n (.inl (G.target p))).inbox →
      DeferredAt (G.incident (G.target p)) G.weight (r.stateAt n (.inl (G.target p))) q m)
    (peerLevel : ∀ p, G.source p = i →
      (r.stateAt n (.inl i)).level = (r.stateAt n (.inl (G.target p))).level)
    (noOwnerDrop : ¬ LevelDropsBetween r i 0 n)
    (noPeerDrop : ∀ p, G.source p = i → ¬ LevelDropsBetween r (G.target p) 0 n)
    (positive : ∀ j < n, ChildReportDebit r i j → 0 < (r.stateAt j (.inl i)).reportsDue) :
    ∃ a < n, CountedSearchSend (G := G) r i a ∧
      ∀ j < n, ∀ (debit : ReportDebitOccurrence G r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  have noProbe : (r.stateAt n (.inl i)).testing = none := by
    cases slot : (r.stateAt n (.inl i)).testing with
    | none => rfl
    | some p =>
      have owner := test_slot_owner_invariant.stateAt fair.1 n i p slot
      have ownSlot : (r.stateAt n (.inl (G.source p))).testing = some p := by rwa [owner]
      have sourceDeferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
          DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m := by
        rwa [owner]
      have equal : (r.stateAt n (.inl (G.source p))).level = (r.stateAt n (.inl (G.target p))).level := by
        rw [owner]
        exact peerLevel p owner
      rcases equal_level_quiet_probe_requires_level_drop fair noReceive noSend live count ownSlot equal
        sourceDeferred (peerDeferred p owner) with ours | other
      · exact (noOwnerDrop (by simpa only [owner] using ours)).elim
      · exact (noPeerDrop p owner other).elim
  obtain ⟨p,parent,credit | test⟩ := searching_work_invariant.stateAt fair.1 n i searching
  · obtain ⟨_,outbox⟩ := fair_physically_quiet_wire_and_outbox_empty fair noReceive noSend live
    exact positive_drained_report_counter_has_unanswered_request fair.1 positive (outbox i) credit
  · exact (test noProbe).elim

omit [Countable Node] [Countable Port] in
/-- An exact physical receipt before observation either still labels
an inbox entry or has reached an actual earlier service head. -/
private theorem quiet_receive_has_exact_head_or_buffered
    (run : r.IsExecution (network G)) {d n p m t}
    (received : r.events.get? d = some (.receive p m,t)) (before : d < n) :
    (G.reverse p,m) ∈ (r.stateAt n (.inl (G.target p))).inbox ∨
      ∃ j, d < j ∧ j < n ∧ ∃ v labels,
        r.events.get? j = some (.internal (G.target p) (),v) ∧
        inboxOccurrences G r (G.target p) j = (d,G.reverse p,m) :: labels := by
  have after : d ∈ inboxDeliveryLabels G r (G.target p) (d+1) := by
    simp [inboxDeliveryLabels,inboxOccurrences,received]
  rcases label_waits_or_serviced G before after with queued | ⟨j,jAfter,jBefore,v,ls,event,labeled⟩
  · obtain ⟨⟨k,q,packet⟩,member,equal⟩ := List.mem_map.mp queued
    change k = d at equal
    subst k
    obtain ⟨_,v,delivery,_⟩ := inbox_occurrence_label_is_delivery G member
    have identity := congrArg Prod.fst (Option.some.inj (delivery.symm.trans received))
    obtain ⟨port,payload⟩ := PointToPoint.Action.receive.inj identity
    have physical := congrArg G.reverse port
    rw [G.reverse_reverse] at physical
    subst q
    subst packet
    have inInbox : (G.reverse p,m) ∈
        (r.stateAt n (.inl (G.target p))).inbox := by
      rw [← inbox_occurrences_erase G run (G.target p) n]
      exact List.mem_map_of_mem member
    exact Or.inl inInbox
  · rcases shape : inboxOccurrences G r (G.target p) j with _ | ⟨entry,rest⟩
    · simp [inboxDeliveryLabels,shape] at labeled
    · obtain ⟨k,q,packet⟩ := entry
      have equal : k = d := by simpa [inboxDeliveryLabels,shape] using congrArg List.head? labeled
      subst k
      obtain ⟨_,w,arrival,_⟩ := inbox_occurrence_label_is_delivery G (shape ▸ List.mem_cons_self ..)
      have identity := congrArg Prod.fst (Option.some.inj (arrival.symm.trans received))
      obtain ⟨port,payload⟩ := PointToPoint.Action.receive.inj identity
      have physical := congrArg G.reverse port
      rw [G.reverse_reverse] at physical
      subst q
      subst packet
      exact Or.inr ⟨j,jAfter,jBefore,v,rest,event,shape⟩


/-- Every actual counted request to a deferred-only quiet inbox has
already been installed before observation, with its exact receipt
label and FIFO send ordinal. -/
theorem quiet_counted_search_has_exact_installation
    (fair : r.IsFairExecution (tasks G)) {a n i}
    (request : CountedSearchSend (G := G) r i a)
    (quiet : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (peerDeferred : ∀ p, G.source p = i → ∀ q m,
      (q,m) ∈ (r.stateAt n (.inl (G.target p))).inbox →
      DeferredAt (G.incident (G.target p)) G.weight (r.stateAt n (.inl (G.target p))) q m) :
    ∃ p l f t, r.events.get? a = some (.send p (.initiate l f .searching),t) ∧
      G.source p = i ∧ ∃ d > a, ∃ u, r.events.get? d = some (.receive p (.initiate l f .searching),u) ∧
        WireOccurrenceMatch r p a d ∧ ∃ j, d < j ∧ j < n ∧ ∃ v labels,
          r.events.get? j = some (.internal (G.target p) (),v) ∧
          inboxOccurrences G r (G.target p) j = (d,G.reverse p,.initiate l f .searching) :: labels := by
  obtain ⟨p,l,f,t,sent,owner,advertised⟩ := request
  obtain ⟨d,earlier,u,received,rank⟩ :=
    PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r p fair sent
  have before : d < n := Nat.lt_of_not_ge (fun later => quiet d later p _ u received)
  refine ⟨p,l,f,t,sent,owner,d,earlier,u,received,wire_match_of_link_ordinals fair.1 rank,?_⟩
  rcases quiet_receive_has_exact_head_or_buffered fair.1 received before with pending | installed
  · exact (peerDeferred p owner _ _ pending).elim
  · exact installed

/-- A Report sent in the exact epoch of a counted searching request
cannot disappear from a quiet deferred inbox without a debit, unless
it entered as a parent Report at observation or at its service. -/
theorem undebited_quiet_search_reply_must_be_parent_report
    (fair : r.IsFairExecution (tasks G)) {a d j n p l f t v labels}
    (requestSent : r.events.get? a = some (.send p (.initiate l f .searching),t))
    (requestOrdinal : WireOccurrenceMatch r p a d)
    (installed : r.events.get? j = some (.internal (G.target p) (),v))
    (requestHead : inboxOccurrences G r (G.target p) j =
      (d,G.reverse p,.initiate l f .searching) :: labels)
    (unanswered : ∀ h < n, ∀ (debit : ReportDebitOccurrence G r (G.source p) h)
      (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a)
    {s w z} (reply : r.events.get? s = some (.send (G.reverse p) (.report w),z))
    (afterInstall : j < s)
    (epochAtSend : NoInstallation r (G.target p) (j+1) s)
    (quiet : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t))
    (deferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
      DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m) :
    ((p,Packet.report w) ∈ (r.stateAt n (.inl (G.source p))).inbox ∧
      (r.stateAt n (.inl (G.source p))).parent = some p ∧
        (r.stateAt n (.inl (G.source p))).phase = .searching) ∨
    ∃ b < n, ∃ h > b, h < n ∧ ∃ rb t labels,
      r.events.get? b = some (.receive (G.reverse p) (.report w),rb) ∧
      WireOccurrenceMatch r (G.reverse p) s b ∧
      r.events.get? h = some (.internal (G.source p) (),t) ∧
      inboxOccurrences G r (G.source p) h = (b,p,.report w) :: labels ∧
      (r.stateAt h (.inl (G.source p))).parent = some p := by
  obtain ⟨b,bLater,rb,received,bRank⟩ :=
    PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r (G.reverse p) fair reply
  have bBefore : b < n := Nat.lt_of_not_ge (fun later => quiet b later _ _ rb received)
  have ordinal := wire_match_of_link_ordinals fair.1 bRank
  have outcomes := quiet_receive_has_exact_head_or_buffered fair.1 received bBefore
  rw [G.target_reverse,G.reverse_reverse] at outcomes
  rcases outcomes with queued | ⟨h,after,before,t,labels,served,label⟩
  · exact Or.inl ⟨queued,deferred p _ queued⟩
  · right
    refine ⟨b,bBefore,h,after,before,rb,t,labels,received,ordinal,served,label,?_⟩
    by_contra notParent
    have erase := inbox_occurrences_erase G fair.1 (G.source p) h
    rw [label,List.map_cons] at erase
    obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence fair.1 served erase.symm notParent
    have sameLabel := (List.cons.inj (label.symm.trans debit.head)).1
    have port : p = debit.port := (Prod.mk.inj (Prod.mk.inj sameLabel).2).1
    have arrival : b = debit.deliveredAt := congrArg Prod.fst sameLabel
    have debitSent := debit.sendEvent
    have rank := debit.matchOrdinal
    rw [←port] at debitSent rank
    rw [←arrival] at rank
    have physical := wire_occurrence_send_unique reply debitSent ordinal rank
    obtain ⟨epoch⟩ := debit.has_request_epoch fair.1
    have installedEvent := epoch.installationEvent
    have priorHead := epoch.installationHead
    rw [←port] at installedEvent priorHead
    have epochHead := inbox_occurrences_erase G fair.1 (G.target p) epoch.installation
    rw [priorHead,List.map_cons] at epochHead
    have requestRaw := inbox_occurrences_erase G fair.1 (G.target p) j
    rw [requestHead,List.map_cons] at requestRaw
    have sameTime : epoch.installation = j := by
      rcases lt_trichotomy epoch.installation j with earlier | equal | later
      · have steady := epoch.stable
        rw [←port,←physical] at steady
        exact (steady j earlier afterInstall _ _ _ _ _ _ installed requestRaw.symm).elim
      · exact equal
      · have epochBefore := epoch.beforeReport
        rw [←physical] at epochBefore
        exact (epochAtSend epoch.installation later epochBefore _ _ _ _ _ _
          installedEvent epochHead.symm).elim
    rw [sameTime] at priorHead
    have sameReceipt : d = epoch.requestDelivery :=
      congrArg Prod.fst (List.cons.inj (requestHead.symm.trans priorHead)).1
    have earlierSend := epoch.sendEvent
    have earlierMatch := epoch.matchOrdinal
    rw [←port] at earlierSend earlierMatch
    rw [←sameReceipt] at earlierMatch
    exact unanswered h before debit epoch
      (wire_occurrence_send_unique earlierSend requestSent earlierMatch requestOrdinal)

section SearchEpochExit

omit [DecidableEq Port] [Countable Port] in
private theorem settled_relayReport_stages_report {s : State Port}
    (searching : s.phase = .searching) (settled : (relayReport s).phase = .settled) :
    ∃ p w, (p,Packet.report w) ∈ (relayReport s).outbox := by
  by_cases ready : s.reportsDue = 0 ∧ s.testing = none
  · cases parent : s.parent with
    | none => simp [relayReport,ready,parent,searching] at settled
    | some p =>
      exact ⟨p,s.bestWeight,by simp [relayReport,ready,parent,emit]⟩
  · simp [relayReport,ready,searching] at settled

omit [Countable Port] [DecidableEq Port] in
private theorem settled_probe_stages_report (ports : List Port) (w : Port → Nat) {s : State Port}
    (searching : s.phase = .searching) (settled : (probe ports w s).phase = .settled) :
    ∃ p v, (p,Packet.report v) ∈ (probe ports w s).outbox := by
  cases selected : least w (ports.filter fun e => s.status e == .basic) with
  | none =>
    simp only [probe,selected] at settled ⊢
    exact settled_relayReport_stages_report searching settled
  | some port => simp [probe,selected,emit,searching] at settled

omit [Countable Port] in
private theorem settled_noninstall_dispatch_stages_report
    (ports : List Port) (w : Port → Nat) {s : State Port} {p m}
    (searching : s.phase = .searching)
    (settled : (dispatch ports w s p m).phase = .settled)
    (noninstall : ∀ l f mode, m ≠ .initiate l f mode) :
    ∃ q v, (q,Packet.report v) ∈ (dispatch ports w s p m).outbox := by
  have awake : s.phase ≠ .asleep := by simp [searching]
  have rejected : (rejectBasic s p).phase = .searching := by
    unfold rejectBasic
    split <;> exact searching
  have best {x : State Port} {w : Option Nat} : (updateBest x p w).phase = x.phase := by
    unfold updateBest
    split <;> rfl
  have follow {x : State Port} : (followBest x).phase = x.phase := by
    unfold followBest
    split
    · rfl
    · split <;> rfl
  cases m with
  | initiate l f mode => exact (noninstall l f mode rfl).elim
  | connect l =>
    simp only [dispatch,receiveConnect,wake,ite_eq_right awake] at settled
    split at settled
    · split at settled
      · simp [select,searching] at settled
      · simp [searching,emit,select] at settled
    · split at settled <;> simp [defer,emit,searching] at settled
  | test l f =>
    simp only [dispatch,receiveTest,wake,ite_eq_right awake] at settled ⊢
    by_cases above : s.level < l
    · simp [above,defer,searching] at settled
    · rw [ite_eq_right above] at settled ⊢
      by_cases foreign : f ≠ s.core
      · simp [foreign,emit,searching] at settled
      · rw [ite_eq_right foreign] at settled ⊢
        by_cases crossed : s.testing = some p
        · rw [ite_eq_left crossed] at settled ⊢
          exact settled_probe_stages_report ports w rejected settled
        · simp [crossed,emit,rejected] at settled
  | accept =>
    exact settled_relayReport_stages_report (best.trans searching) settled
  | reject => exact settled_probe_stages_report ports w rejected settled
  | report w =>
    change (receiveReport s p w).phase = .settled at settled
    change ∃ q v, (q,Packet.report v) ∈ (receiveReport s p w).outbox
    unfold receiveReport at settled ⊢
    by_cases different : s.parent ≠ some p
    · rw [ite_eq_left different] at settled ⊢
      exact settled_relayReport_stages_report (best.trans searching) settled
    · simp [different,searching,defer] at settled
  | changeRoot =>
    change (followBest s).phase = .settled at settled
    rw [follow,searching] at settled
    cases settled

omit [Countable Node] [Countable Port] in
/-- The first settled state after a searching installation has a
queued Report in the same epoch. This is a finite-trace fact. -/
theorem settled_search_epoch_stages_report
    (run : r.IsExecution (network G)) {j n i p l f t tail}
    (installed : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (steady : NoInstallation r i (j+1) n)
    (settled : ∃ k, j < k ∧ k ≤ n ∧ (r.stateAt k (.inl i)).phase = .settled) :
    ∃ b, j < b ∧ b ≤ n ∧ ∃ q w, (q,Packet.report w) ∈ (r.stateAt b (.inl i)).outbox := by
  classical
  obtain ⟨observedSettled,openEpoch,within,settled⟩ := settled
  let firstSettled (k : Nat) := j < k ∧ (r.stateAt k (.inl i)).phase = .settled
  have existsSettled : ∃ k, firstSettled k := ⟨observedSettled,openEpoch,settled⟩
  have observed := Nat.find_spec existsSettled
  have before := Nat.find_min' existsSettled (show firstSettled observedSettled from ⟨openEpoch,settled⟩)
  obtain ⟨k,step⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt observed.1))
  change Nat.find existsSettled = k+1 at step
  have stageAt : j ≤ k := by omega
  have staged : ∃ q w, (q,Packet.report w) ∈ (r.stateAt (k+1) (.inl i)).outbox := by
    have afterSettled : (r.stateAt (k+1) (.inl i)).phase = .settled := by rw [← step]; exact observed.2
    rcases eq_or_lt_of_le stageAt with same | later
    · subst k
      have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,installed]
      rw [next,service_head_effect run.2 installed head] at afterSettled ⊢
      simp only [dispatch,receiveInitiate,ite_true] at afterSettled ⊢
      exact settled_probe_stages_report _ _ rfl afterSettled
    · have notSettled : (r.stateAt k (.inl i)).phase ≠ .settled := fun equal =>
        Nat.find_min existsSettled (by omega) ⟨later,equal⟩
      have notHalted : (r.stateAt k (.inl i)).phase ≠ .halted := by
        intro halted
        have same := halted_phase_persists run (show k ≤ observedSettled by omega) halted
        rw [settled] at same
        cases same
      have notAsleep : (r.stateAt k (.inl i)).phase ≠ .asleep := by
        have post : (r.stateAt (j+1) (.inl i)).core = some f := by
          have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,installed]
          rw [next,service_head_effect run.2 installed head,dispatch_initiate_stores_core]
        intro asleep
        exact core_present_persists run later (by rw [post]; simp)
          (sleeping_core_invariant.stateAt run k i asleep)
      have seeking : (r.stateAt k (.inl i)).phase = .searching := by
        cases mode : (r.stateAt k (.inl i)).phase
        · exact (notAsleep mode).elim
        · rfl
        · exact (notSettled mode).elim
        · exact (notHalted mode).elim
      cases event : r.events.get? k with
      | none => exact (notSettled (by simpa only [Path.stateAt,event] using afterSettled)).elim
      | some hit =>
        obtain ⟨a,z⟩ := hit
        have next : r.stateAt (k+1) = z := by simp only [Path.stateAt,event]
        rw [next] at afterSettled ⊢
        have part := (run.2 k a z event).2 (.inl i)
        unfold Participates at part
        split at part
        · exact (notSettled (part ▸ afterSettled)).elim
        · have actual : localStep G i (r.stateAt k (.inl i)) a (z (.inl i)) := part
          cases a with
          | respond _ x => exact x.elim
          | stop | receive =>
            obtain ⟨_,effect⟩ := actual
            exact (notSettled (by rw [effect] at afterSettled; exact afterSettled)).elim
          | send =>
            obtain ⟨_,_,_,_,effect⟩ := actual
            exact (notSettled (by rw [effect] at afterSettled; exact afterSettled)).elim
          | invoke q x =>
            cases x
            obtain ⟨_,effect⟩ := actual
            rw [effect] at afterSettled
            exact (notSettled (by
              by_cases stopped : (r.stateAt k (.inl i)).stopped = true <;>
                simpa [wakeInput,wake,notAsleep,stopped] using afterSettled)).elim
          | internal q x =>
            cases x
            obtain ⟨who,_,_,nonempty,_,_⟩ := actual
            subst q
            obtain ⟨⟨port,msg⟩,rest,front⟩ := List.exists_cons_of_ne_nil nonempty
            rw [service_head_effect run.2 event front] at afterSettled ⊢
            refine settled_noninstall_dispatch_stages_report _ _ seeking afterSettled ?_
            intro level core mode equal
            exact steady k later (by omega) z port level core mode rest event (equal ▸ front)
  exact ⟨k+1, by omega, by omega, staged⟩

/-- If an actual searching installation's recipient settles before
reinstalling, it has a real outgoing Report before a send-free cutoff.
The immediate-settlement case is included. -/
theorem settled_search_epoch_has_report_before_quiet
    (fair : r.IsFairExecution (tasks G)) {j n i p l f t tail}
    (installed : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (steady : NoInstallation r i (j+1) n)
    (settled : ∃ k, j < k ∧ k ≤ n ∧ (r.stateAt k (.inl i)).phase = .settled)
    (quiet : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t))
    (live : ∀ k, j ≤ k → (r.stateAt k (.inl i)).stopped = false) :
    ∃ s < n, j < s ∧ ∃ w z, G.source p = i ∧ r.events.get? s = some (.send p (.report w),z) := by
  obtain ⟨b,jb,_,q,w,queued⟩ := settled_search_epoch_stages_report fair.1 installed head steady settled
  obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := i) (first := b)
    (fun h after => live h (jb.le.trans after))
  obtain ⟨s,sAfter,z,sent,_⟩ := drains.member_sent_and_received queued
  have beforeQuiet : s < n := Nat.lt_of_not_ge (fun after => quiet s after q _ z sent)
  have fromInstall : j < s := jb.trans_le sAfter
  have currentParent := sent_report_uses_parent fair.1 sent
  have source := outbox_packet_at_source fair.1 queued
  rw [source] at currentParent
  have parent := (metadata_preserved_without_installation fair.1 fromInstall
    (i := i) (fun a start finish => steady a start (finish.trans beforeQuiet))).2.2
  have atStart : (r.stateAt (j+1) (.inl i)).parent = some p :=
    InstallsOn.parent_at_next fair.1 ⟨t,l,f,.searching,tail,installed,head⟩
  have same : q = p := Option.some.inj (currentParent.symm.trans (parent.trans atStart))
  subst q
  exact ⟨s,beforeQuiet,fromInstall,w,z,source,sent⟩

/-- A quiet undebited searching request with a settled responder in
its original epoch forces an actual parent relation at the requester.
If no such relation was possible, the responder must still be active
in that epoch or have reinstalled. -/
theorem undebited_quiet_settled_search_requires_parent_relation
    (fair : r.IsFairExecution (tasks G)) {a d j n p l f t v labels}
    (requestSent : r.events.get? a = some (.send p (.initiate l f .searching),t))
    (requestOrdinal : WireOccurrenceMatch r p a d)
    (installed : r.events.get? j = some (.internal (G.target p) (),v))
    (requestHead : inboxOccurrences G r (G.target p) j =
      (d,G.reverse p,.initiate l f .searching) :: labels)
    (earlier : j < n)
    (steady : NoInstallation r (G.target p) (j+1) n)
    (settled : ∃ k, j < k ∧ k ≤ n ∧ (r.stateAt k (.inl (G.target p))).phase = .settled)
    (unanswered : ∀ h < n, ∀ (debit : ReportDebitOccurrence G r (G.source p) h)
      (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a)
    (noReceive : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t))
    (noSend : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t))
    (live : ∀ k ≥ j, (r.stateAt k (.inl (G.target p))).stopped = false)
    (deferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
      DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m) :
    ∃ h, j < h ∧ h ≤ n ∧ (r.stateAt h (.inl (G.source p))).parent = some p := by
  have raw := inbox_occurrences_erase G fair.1 (G.target p) j
  rw [requestHead,List.map_cons] at raw
  obtain ⟨s,sBefore,sAfter,w,z,owner,sent⟩ :=
    settled_search_epoch_has_report_before_quiet fair installed raw.symm steady settled noSend live
  have stable : NoInstallation r (G.target p) (j+1) s := fun h after before =>
    steady h after (before.trans sBefore)
  rcases undebited_quiet_search_reply_must_be_parent_report fair requestSent requestOrdinal
      installed requestHead unanswered sent sAfter stable noReceive deferred with
    ⟨queued,parent,searching⟩ | ⟨b,bBefore,h,after,bound,u,t,ls,received,rank,event,head,parent⟩
  · exact ⟨n,earlier,le_rfl,parent⟩
  · obtain ⟨s',sendBefore,t',physical,ordinal⟩ := receive_has_wire_occurrence fair.1 received
    have sameSend := wire_occurrence_send_unique sent physical rank ordinal
    exact ⟨h,sAfter.trans ((sameSend ▸ sendBefore).trans after),bound.le,parent⟩

def SearchingOrSettled (s : State Port) : Prop :=
  s.phase = .searching ∨ s.phase = .settled

omit [Countable Port] [DecidableEq Port] in
private theorem relayReport_preserves_searching_or_settled {s : State Port}
    (running : SearchingOrSettled s) : SearchingOrSettled (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact running
    · exact Or.inr rfl
  · exact running

omit [Countable Port] [DecidableEq Port] in
private theorem probe_preserves_searching_or_settled (ports : List Port) (w : Port → Nat)
    {s : State Port} (running : SearchingOrSettled s) : SearchingOrSettled (probe ports w s) := by
  unfold probe
  split
  · exact relayReport_preserves_searching_or_settled running
  · exact running

omit [Countable Port] in
private theorem dispatch_searching_phase (ports : List Port) (w : Port → Nat)
    {s : State Port} (p : Port) (m : Packet) (searching : s.phase = .searching) :
    SearchingOrSettled (dispatch ports w s p m) := by
  have awake : s.phase ≠ .asleep := by simp [searching]
  have rejected : SearchingOrSettled (rejectBasic s p) := by
    unfold rejectBasic
    split <;> exact Or.inl searching
  have incoming {x : State Port} {w : Option Nat} (good : SearchingOrSettled x) :
      SearchingOrSettled (updateBest x p w) := by
    unfold updateBest
    split <;> exact good
  have follows : SearchingOrSettled (followBest s) := by
    unfold followBest
    split
    · exact Or.inl searching
    · split <;> exact Or.inl searching
  cases m with
  | connect l =>
    simp only [dispatch,receiveConnect,wake,ite_eq_right awake]
    split
    · split
      · exact Or.inl searching
      · exact Or.inl searching
    · split <;> exact Or.inl searching
  | initiate l f mode =>
    cases mode with
    | settled => exact Or.inr rfl
    | searching =>
      simp only [dispatch,receiveInitiate,ite_true]
      exact probe_preserves_searching_or_settled _ _ (Or.inl rfl)
  | test l f =>
    simp only [dispatch,receiveTest,wake,ite_eq_right awake]
    split
    · exact Or.inl searching
    · split
      · exact Or.inl searching
      · split
        · exact probe_preserves_searching_or_settled _ _ rejected
        · exact rejected
  | accept => exact relayReport_preserves_searching_or_settled (incoming (Or.inl searching))
  | reject => exact probe_preserves_searching_or_settled _ _ rejected
  | report v =>
    change SearchingOrSettled (receiveReport s p v)
    unfold receiveReport
    split
    · exact relayReport_preserves_searching_or_settled (incoming (Or.inl searching))
    · exact Or.inl searching
  | changeRoot => exact follows

omit [Countable Node] [Countable Port] in
/-- A searching installation either remains searching or has reached
an actual settled state before the observation. This holds even if
the process subsequently halts. -/
theorem searching_installation_still_searches_or_has_settled
    (run : r.IsExecution (network G)) {i p j n l f t tail}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (before : j < n) :
    (r.stateAt n (.inl i)).phase = .searching ∨
      ∃ k, j < k ∧ k ≤ n ∧ (r.stateAt k (.inl i)).phase = .settled := by
  change j+1 ≤ n at before
  induction before with
  | refl =>
    have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    have initial : SearchingOrSettled (r.stateAt (j+1) (.inl i)) := by
      rw [post,service_head_effect run.2 event head]
      simp only [dispatch,receiveInitiate,ite_true]
      exact probe_preserves_searching_or_settled _ _ (Or.inl rfl)
    exact initial.elim Or.inl (fun settled => Or.inr ⟨j+1,Nat.lt_succ_self j,le_rfl,settled⟩)
  | @step k earlier ih =>
    rcases ih with searching | ⟨b,after,prior,settled⟩
    · have stays : SearchingOrSettled (r.stateAt (k+1) (.inl i)) := by
        cases observed : r.events.get? k with
        | none => exact Or.inl (by simpa only [Path.stateAt,observed] using searching)
        | some hit =>
          obtain ⟨a,u⟩ := hit
          have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,observed]
          rw [post]
          have part := (run.2 k a u observed).2 (.inl i)
          unfold Participates at part
          split at part
          · rw [part]
            exact Or.inl searching
          · have actual : localStep G i (r.stateAt k (.inl i)) a (u (.inl i)) := part
            cases a with
            | respond _ x => exact x.elim
            | stop | receive => obtain ⟨_,effect⟩ := actual; rw [effect]; exact Or.inl searching
            | send => obtain ⟨_,_,_,_,effect⟩ := actual; rw [effect]; exact Or.inl searching
            | invoke x z =>
              cases z
              obtain ⟨_,effect⟩ := actual
              rw [effect]
              by_cases stopped : (r.stateAt k (.inl i)).stopped = true <;>
                simp [wakeInput,stopped,wake,searching,SearchingOrSettled]
            | internal x z =>
              cases z
              obtain ⟨_,_,_,nonempty,_,effect⟩ := actual
              obtain ⟨⟨port,msg⟩,rest,front⟩ := List.exists_cons_of_ne_nil nonempty
              rw [effect]
              simp only [handle,front]
              exact dispatch_searching_phase _ _ port msg searching
      exact stays.elim Or.inl (fun settled => Or.inr ⟨k+1,
        (Nat.lt_of_succ_le earlier).trans (Nat.lt_succ_self k),le_rfl,settled⟩)
    · exact Or.inr ⟨b,after,prior.trans (Nat.le_succ k),settled⟩

/-- If both installed parent epochs are unchanged, an undebited quiet
request on a nonparent port of the requester has a still-searching
recipient. A settled observation even before a later halt would have
produced the actual same-epoch Report. -/
theorem undebited_quiet_stable_search_has_searching_peer
    (fair : r.IsFairExecution (tasks G)) {a d j n p l f t v labels}
    (requestSent : r.events.get? a = some (.send p (.initiate l f .searching),t))
    (requestOrdinal : WireOccurrenceMatch r p a d)
    (installed : r.events.get? j = some (.internal (G.target p) (),v))
    (requestHead : inboxOccurrences G r (G.target p) j =
      (d,G.reverse p,.initiate l f .searching) :: labels)
    (ordered : a < j) (earlier : j < n)
    (receiverSteady : NoInstallation r (G.target p) (j+1) n)
    (senderSteady : NoInstallation r (G.source p) a n)
    (nonparent : (r.stateAt a (.inl (G.source p))).parent ≠ some p)
    (unanswered : ∀ h < n, ∀ (debit : ReportDebitOccurrence G r (G.source p) h)
      (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a)
    (noReceive : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t))
    (noSend : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t))
    (live : ∀ k ≥ j, (r.stateAt k (.inl (G.target p))).stopped = false)
    (deferred : ∀ q m, (q,m) ∈ (r.stateAt n (.inl (G.source p))).inbox →
      DeferredAt (G.incident (G.source p)) G.weight (r.stateAt n (.inl (G.source p))) q m) :
    (r.stateAt n (.inl (G.target p))).phase = .searching := by
  have raw := inbox_occurrences_erase G fair.1 (G.target p) j
  rw [requestHead,List.map_cons] at raw
  rcases searching_installation_still_searches_or_has_settled fair.1 installed raw.symm earlier with
    searching | settled
  · exact searching
  · obtain ⟨h,after,prior,parent⟩ := undebited_quiet_settled_search_requires_parent_relation
      fair requestSent requestOrdinal installed requestHead earlier receiverSteady settled unanswered
      noReceive noSend live deferred
    have kept := (metadata_preserved_without_installation fair.1 (ordered.trans after).le
      (i := G.source p) (fun k start finish => senderSteady k start (finish.trans_le prior))).2.2
    exact (nonparent (kept.symm.trans parent)).elim

omit [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port] in
/-- A finite Branch forest cannot have a nonempty set of searching
nodes in which each waits for a searching child that points back
as parent, while each waiting port differs from the sender's parent. -/
theorem branch_forest_has_searching_node_without_searching_child
    [Finite Node] [Finite Port] (W : WeightedLinks Node Port) (s : Config Node Port)
    (forest : (BranchGraph W s).IsAcyclic)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (existsSearching : ∃ i, (s (.inl i)).phase = .searching) :
    ∃ i, (s (.inl i)).phase = .searching ∧
      ¬ ∃ p, W.source p = i ∧ (BranchGraph W s).Adj i (W.target p) ∧
        (s (.inl (W.target p))).phase = .searching ∧
        (s (.inl (W.target p))).parent = some (W.reverse p) ∧ (s (.inl i)).parent ≠ some p := by
  classical
  by_contra! every
  let follows (p : Port) := (s (.inl (W.source p))).phase = .searching ∧
    (BranchGraph W s).Adj (W.source p) (W.target p) ∧
    (s (.inl (W.target p))).phase = .searching ∧
    (s (.inl (W.target p))).parent = some (W.reverse p) ∧
    (s (.inl (W.source p))).parent ≠ some p
  let rank (p : Port) := (relaySourceSide (BranchGraph W s) (W.source p) (W.target p)).ncard
  let ranks : Set Nat := rank '' {p | follows p}
  have nonempty : ranks.Nonempty := by
    obtain ⟨i,searching⟩ := existsSearching
    obtain ⟨p,source,edge,target,parent,nonparent⟩ := every i searching
    refine ⟨rank p,p,?_ ,rfl⟩
    change follows p
    unfold follows
    rw [source]
    exact ⟨searching,edge,target,parent,nonparent⟩
  have finite : ranks.Finite := (Set.toFinite {p | follows p}).image rank
  obtain ⟨cap,upper⟩ := finite.bddAbove
  let m := Nat.findGreatest (· ∈ ranks) cap
  have membership : m ∈ ranks := by
    obtain ⟨w,member⟩ := nonempty
    exact Nat.findGreatest_spec (upper member) member
  have maximal {q : Nat} (member : q ∈ ranks) : q ≤ m :=
    Nat.le_findGreatest (upper member) member
  obtain ⟨p,qualifies,rankAt⟩ := membership
  change follows p at qualifies
  obtain ⟨q,source,edge,target,parent,nonparent⟩ := every (W.target p) qualifies.2.2.1
  have differs : W.source p ≠ W.target q := by
    intro same
    have back : q = W.reverse p := onePort (source.trans (W.source_reverse p).symm)
      (same.symm.trans (W.target_reverse p).symm)
    exact nonparent (back.symm ▸ qualifies.2.2.2.1)
  have grows := relaySourceSide_card_lt (BranchGraph W s) forest qualifies.2.1 edge differs
  have qualifiesNext : follows q := by
    unfold follows
    rw [source]
    exact ⟨qualifies.2.2.1,edge,target,parent,nonparent⟩
  have memberNext : rank q ∈ ranks := ⟨q,qualifiesNext,rfl⟩
  have bigger : rank p < rank q := by
    change (relaySourceSide (BranchGraph W s) (W.source p) (W.target p)).ncard <
      (relaySourceSide (BranchGraph W s) (W.source q) (W.target q)).ncard
    rw [source]
    exact grows
  exact (not_lt_of_ge (maximal memberNext)).elim (rankAt ▸ bigger)

omit [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port] in
private theorem actual_installation_of_not_steady {i a n} (bad : ¬ NoInstallation r i a n) :
    ∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r i h q := by
  by_contra! absent
  exact bad (fun h after before t q l f mode tail event head =>
    absent h after before q ⟨t,l,f,mode,tail,event,head⟩)

/-- In a quiet equal-level Branch forest with searching nodes,
some physically installed undebited request was sent toward a parent
or belongs to an epoch superseded at one of its endpoints. -/
theorem quiet_search_forest_requires_epoch_obstruction
    [Finite Node] [Finite Port] (W : WeightedLinks Node Port)
    (fair : r.IsFairExecution (tasks W.toLinks)) {n}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (count : ProbeMessageInvariant W.toLinks (r.stateAt n))
    (deferred : ∀ i q m, (q,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) q m)
    (equalLevel : ∀ p, (r.stateAt n (.inl (W.source p))).level =
      (r.stateAt n (.inl (W.target p))).level)
    (noDrop : ∀ i, ¬ LevelDropsBetween r i 0 n)
    (positive : ∀ i j, j < n → ChildReportDebit r i j →
      0 < (r.stateAt j (.inl i)).reportsDue)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (existsSearching : ∃ i, (r.stateAt n (.inl i)).phase = .searching) :
    ∃ p a d j l f t v labels,
      (r.stateAt n (.inl (W.source p))).phase = .searching ∧ a < d ∧ d < j ∧ j < n ∧
      r.events.get? a = some (.send p (.initiate l f .searching),t) ∧
      WireOccurrenceMatch r p a d ∧
      r.events.get? j = some (.internal (W.target p) (),v) ∧
      inboxOccurrences W.toLinks r (W.target p) j =
        (d,W.reverse p,.initiate l f .searching) :: labels ∧
      (∀ h < n, ∀ (debit : ReportDebitOccurrence W.toLinks r (W.source p) h)
        (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a) ∧
      ((r.stateAt a (.inl (W.source p))).parent = some p ∨
        (∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r (W.source p) h q) ∨
        (∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.target p) h q)) := by
  obtain ⟨i,searching,noChild⟩ :=
    branch_forest_has_searching_node_without_searching_child W (r.stateAt n) forest onePort existsSearching
  obtain ⟨a,_,request,unanswered⟩ := quiet_equal_level_searching_has_undebited_request
    fair noReceive noSend (fun k _ => live k) count searching (deferred i)
    (fun p _ => deferred (W.target p)) (fun p owner => owner ▸ equalLevel p) (noDrop i)
    (fun p _ => noDrop (W.target p)) (positive i)
  obtain ⟨p,l,f,t,sent,owner,d,ad,u,received,ordinal,j,dj,jn,v,labels,installed,head⟩ :=
    quiet_counted_search_has_exact_installation fair request noReceive
      (fun p _ => deferred (W.target p))
  change W.source p = i at owner
  have searchingSender := owner.symm ▸ searching
  have uncharged : ∀ h < n, ∀ (debit : ReportDebitOccurrence W.toLinks r (W.source p) h)
      (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a := by
    rw [owner]
    exact unanswered
  refine ⟨p,a,d,j,l,f,t,v,labels,searchingSender,ad,dj,jn,sent,ordinal,installed,head,uncharged,?_⟩
  by_cases parent : (r.stateAt a (.inl (W.source p))).parent = some p
  · exact Or.inl parent
  by_cases sourceSteady : NoInstallation r (W.source p) a n
  swap
  · exact Or.inr (Or.inl (actual_installation_of_not_steady sourceSteady))
  by_cases targetSteady : NoInstallation r (W.target p) (j+1) n
  swap
  · exact Or.inr (Or.inr (actual_installation_of_not_steady targetSteady))
  have childSearching := undebited_quiet_stable_search_has_searching_peer fair sent ordinal
    installed head (ad.trans dj) jn targetSteady sourceSteady parent uncharged noReceive noSend
    (fun k _ => live k (W.target p)) (deferred (W.source p))
  have raw := inbox_occurrences_erase W.toLinks fair.1 (W.target p) j
  rw [head,List.map_cons] at raw
  have childInstalled : InstallsOn r (W.target p) j (W.reverse p) :=
    ⟨v,l,f,.searching,_,installed,raw.symm⟩
  have childParent := (metadata_preserved_without_installation fair.1 jn
    (i := W.target p) targetSteady).2.2.trans (childInstalled.parent_at_next fair.1)
  have sourceNonparent : (r.stateAt n (.inl (W.source p))).parent ≠ some p := by
    rw [(metadata_preserved_without_installation fair.1
      ((ad.trans dj).trans jn).le (i := W.source p) sourceSteady).2.2]
    exact parent
  have edge := initiated_edge_in_branch_graph W fair.1
    (show InitiatedEdge W.toLinks r n (W.source p) (W.target p) from
      ⟨p,rfl,rfl,a,(ad.trans dj).trans jn,l,f,.searching,t,sent⟩)
  exact (noChild ⟨p,owner,by simpa only [owner] using edge,
    childSearching,childParent,owner ▸ sourceNonparent⟩).elim


end SearchEpochExit


end DistributedAlgorithms.GHS.Protocol

