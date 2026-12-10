import DistributedAlgorithms.IOA.AsyncPetersonHistory

namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring
open scoped NNReal

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}
variable {r : Path (Config n) (Act n)}
variable {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}

/-- The first task service is timely when readiness survives every event
that is not part of that task. Readiness may refer to an actual queue. -/
private theorem deadline_of_persistent_ready (clock : r.Admissible (tasks uid) bound time)
    {task : (tasks uid).Task} {a : Nat} {d : Duration}
    (deadline : bound task = some d)
    (ready : Config n → Prop) (initial : ready (r.stateAt a))
    (on : ∀ k, ready (r.stateAt k) → (tasks uid).Enabled task (r.stateAt k))
    (preserved : ∀ k action state, r.events.get? k = some (action,state) →
      ¬ (tasks uid).member task action → ready (r.stateAt k) → ready state) :
    ∃ j ≥ a, r.TaskOccurs (tasks uid) task j ∧ time (j+1) ≤ time a+d.val ∧
      ∀ k, a ≤ k → k < j → ¬ r.TaskOccurs (tasks uid) task k := by
  classical
  obtain ⟨j,after,⟨action,state,hit,serves | off⟩,timely,first⟩ :=
    clock.firstClose deadline (on a initial)
  · refine ⟨j,after,⟨action,state,hit,serves⟩,timely,?_⟩
    rintro k before upper ⟨act,s,seen,member⟩
    exact first k before upper ⟨act,s,seen,Or.inl member⟩
  · have unchanged (k) (before : a ≤ k) (upper : k ≤ j) : ready (r.stateAt k) := by
      induction before with
      | refl => exact initial
      | @step m le ih =>
        have known := ih (Nat.le_of_succ_le upper)
        cases seen : r.events.get? m with
        | none => simpa [Path.stateAt,seen] using known
        | some e =>
          obtain ⟨label,s⟩ := e
          have quiet : ¬ (tasks uid).member task label :=
            fun mem => first m le (by omega) ⟨label,s,seen,Or.inl mem⟩
          rw [Path.poststate seen]
          exact preserved m label s seen quiet known
    by_cases member : (tasks uid).member task action
    · refine ⟨j,after,⟨action,state,hit,member⟩,timely,?_⟩
      rintro k before upper ⟨act,s,seen,inTask⟩
      exact first k before upper ⟨act,s,seen,Or.inl inTask⟩
    · have stable := preserved j action state hit member (unchanged j after le_rfl)
      have enabled := on (j+1) (Path.poststate hit ▸ stable)
      exact (off (Path.poststate hit ▸ enabled)).elim

def timedSendTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task := ⟨.inl i,(0 : Fin 3)⟩
def timedControlTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task := ⟨.inl i,(1 : Fin 3)⟩
def timedOutputTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task := ⟨.inl i,(2 : Fin 3)⟩
def timedDeliveryTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task := ⟨.inr i,()⟩

private theorem send_task_occurs (i : Fin n) (k : Nat) :
    r.TaskOccurs (tasks uid) (timedSendTask uid i) k ↔
      ∃ v t, r.events.get? k = some (.send i v,t) := by
  constructor
  · rintro ⟨a,t,hit,member⟩
    change (processTasks uid i).member (0 : Fin 3) a at member
    cases a <;> simp [processTasks] at member
    rename_i e v
    subst e
    exact ⟨v,t,hit⟩
  · rintro ⟨v,t,hit⟩
    exact ⟨.send i v,t,hit,⟨rfl,rfl⟩⟩

private theorem control_task_occurs (i : Fin n) (k : Nat) :
    r.TaskOccurs (tasks uid) (timedControlTask uid i) k ↔
      ∃ c t, r.events.get? k = some (.internal i c,t) := by
  constructor
  · rintro ⟨a,t,hit,member⟩
    change (processTasks uid i).member (1 : Fin 3) a at member
    cases a <;> simp [processTasks] at member
    rename_i e c
    subst e
    exact ⟨c,t,hit⟩
  · rintro ⟨c,t,hit⟩
    exact ⟨.internal i c,t,hit,⟨rfl,rfl⟩⟩

private theorem deliver_task_occurs (e : Fin n) (k : Nat) :
    r.TaskOccurs (tasks uid) (timedDeliveryTask uid e) k ↔
      ∃ v t, r.events.get? k = some (.receive e v,t) := by
  constructor
  · rintro ⟨a,t,hit,member⟩
    change (∃ v : Nat, PointToPoint.port e a = some (.receive,v)) at member
    obtain ⟨v,h⟩ := member
    have exactLabel : a = (.receive e v : Act n) := by cases a <;> simp_all [PointToPoint.port]
    exact ⟨v,t,exactLabel ▸ hit⟩
  · rintro ⟨v,t,hit⟩
    refine ⟨.receive e v,t,hit,?_⟩
    change ∃ w : Nat, PointToPoint.port e (.receive e v : Act n) = some (.receive,w)
    exact ⟨v,by simp [PointToPoint.port]⟩

private theorem output_task_occurs (i : Fin n) (k : Nat) :
    r.TaskOccurs (tasks uid) (timedOutputTask uid i) k ↔
      ∃ t, r.events.get? k = some (.respond i (),t) := by
  constructor
  · rintro ⟨a,t,hit,member⟩
    change (processTasks uid i).member (2 : Fin 3) a at member
    cases a <;> simp [processTasks] at member
    rename_i j status
    subst j
    cases status
    exact ⟨t,hit⟩
  · rintro ⟨t,hit⟩
    exact ⟨.respond i (),t,hit,⟨rfl,rfl⟩⟩

private theorem node_task_enabled (s : Config n) (i : Fin n) (task : Fin 3) :
    (tasks uid).Enabled ⟨.inl i,task⟩ s ↔ (processTasks uid i).Enabled task (node s i) :=
  family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) task

private theorem waiting_send_enabled (s : Config n) (i : Fin n)
    (running : (node s i).stopped = false) (queued : (node s i).outgoing ≠ []) :
    (tasks uid).Enabled (timedSendTask uid i) s := by
  apply (node_task_enabled s i 0).mpr
  cases entries : (node s i).outgoing with
  | nil => exact (queued entries).elim
  | cons head tail =>
    exact ⟨.send i head,{node s i with outgoing := tail},⟨rfl,rfl⟩,rfl,running,tail,entries,rfl⟩

private theorem waiting_delivery_enabled (s : Config n) (e : Fin n) (waiting : queue s e ≠ []) :
    (tasks uid).Enabled (timedDeliveryTask uid e) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inr e) ()).mpr
  cases packets : queue s e with
  | nil => exact (waiting packets).elim
  | cons head tail =>
    refine ⟨.receive e head,tail,?_,(.receive,head),?_,rfl,packets⟩
    · exact ⟨head,by simp [PointToPoint.port]⟩
    · simp [PointToPoint.port]

def ControlReady (s : Local) : Prop :=
  match s.stage with
  | .compare .. => True
  | _ => s.incoming ≠ []

private theorem nonempty_after_append (a b : List Nat) (first : a ≠ []) : a ++ b ≠ [] :=
  fun none => first (List.append_eq_nil_iff.mp none).1

private theorem control_can_execute {s : Local} (ready : ControlReady s) :
    ∃ t, perform s (nextControl s) = some t := by
  cases stage : s.stage with
  | compare own first second =>
    by_cases test : max own second < first
    · simp [perform,nextControl,stage,test]
    · simp [perform,nextControl,stage,test,Nat.le_of_not_gt test]
  | first own | second own first | relay =>
    have inbox : s.incoming ≠ [] := by simpa [ControlReady,stage] using ready
    cases messages : s.incoming with
    | nil => exact (inbox messages).elim
    | cons head tail => simp [perform,nextControl,stage,messages]

private theorem waiting_control_enabled (s : Config n) (i : Fin n)
    (running : (node s i).stopped = false) (ready : ControlReady (node s i)) :
    (tasks uid).Enabled (timedControlTask uid i) s := by
  obtain ⟨t,move⟩ := control_can_execute ready
  exact (node_task_enabled s i 1).mpr
    ⟨.internal i (nextControl (node s i)),t,⟨rfl,rfl⟩,rfl,running,move⟩

private theorem waiting_output_enabled (s : Config n) (i : Fin n)
    (running : (node s i).stopped = false) (pending : (node s i).status = .chosen) :
    (tasks uid).Enabled (timedOutputTask uid i) s :=
  (node_task_enabled s i 2).mpr
    ⟨.respond i (),{node s i with status := .reported},⟨rfl,rfl⟩,rfl,running,pending,rfl⟩

private theorem outgoing_extended {s t : Local} {c : Control} (move : perform s c = some t) :
    s.outgoing <+: t.outgoing := by
  cases c <;> cases mode : s.stage <;> cases input : s.incoming <;>
    simp [perform,mode,input] at move
  all_goals first | (subst t; exact ⟨_,rfl⟩) | (subst t; exact ⟨[],by simp⟩) |
    (obtain ⟨_,rfl⟩ := move; first | exact ⟨_,rfl⟩ | exact ⟨[],by simp⟩)

private theorem nonempty_from_prefix {a b : List Nat} (pref : a <+: b) (nonempty : a ≠ []) :
    b ≠ [] := by
  obtain ⟨ext,rfl⟩ := pref
  exact nonempty_after_append a ext nonempty

private theorem send_readiness_persists {s t : Config n} {a : Act n} {i : Fin n}
    (move : (network uid).step s a t) (quiet : ¬ (tasks uid).member (timedSendTask uid i) a)
    (ready : (node s i).outgoing ≠ []) : (node t i).outgoing ≠ [] := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node move other]
  · have same : i = affectedNode a := by simpa using other
    subst i
    cases a <;> simp only [affectedNode] at quiet ready ⊢
    case send j value => exact (quiet ⟨rfl,rfl⟩).elim
    case invoke j impossible => exact impossible.elim
    case receive e value =>
      rw [receive_node move]
      split <;> exact ready
    case respond j ack =>
      cases ack
      rwa [(respond_node move).2.2]
    case stop j => rwa [stop_node move]
    case internal j cmd => exact nonempty_from_prefix (outgoing_extended (internal_node move).2) ready

private theorem delivery_readiness_persists {s t : Config n} {a : Act n} {e : Fin n}
    (move : (network uid).step s a t) (quiet : ¬ (tasks uid).member (timedDeliveryTask uid e) a)
    (ready : queue s e ≠ []) : queue t e ≠ [] := by
  by_cases other : messagesOn e a = false
  · rwa [other_queue move other]
  · cases a with
    | send j v =>
      have same : j = e := by simpa [messagesOn] using other
      subst j
      rw [send_queue move]
      exact nonempty_after_append _ _ ready
    | receive j v =>
      have same : j = e := by simpa [messagesOn] using other
      subst j
      change ¬ ∃ m, PointToPoint.port e (.receive e v : Act n) = some (.receive,m) at quiet
      exact (quiet ⟨v,by simp [PointToPoint.port]⟩).elim
    | invoke | respond | stop | internal => exact (other rfl).elim

private theorem control_input_extended (s : Local) (extra : List Nat) (ready : ControlReady s) :
    ControlReady {s with incoming := s.incoming ++ extra} := by
  cases mode : s.stage
  case compare => simp [ControlReady]
  all_goals
    have old : s.incoming ≠ [] := by simpa [ControlReady,mode] using ready
    exact (by simpa [ControlReady,mode] using nonempty_after_append s.incoming extra old)

private theorem control_readiness_persists {s t : Config n} {a : Act n} {i : Fin n}
    (move : (network uid).step s a t) (quiet : ¬ (tasks uid).member (timedControlTask uid i) a)
    (ready : ControlReady (node s i)) : ControlReady (node t i) := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node move other]
  · have same : i = affectedNode a := by simpa using other
    subst i
    cases a <;> simp only [affectedNode] at quiet ready ⊢
    case internal j cmd => exact (quiet ⟨rfl,rfl⟩).elim
    case invoke j impossible => exact impossible.elim
    case receive e v =>
      rw [receive_node move]
      split
      · exact ready
      · exact control_input_extended _ [v] ready
    case send j value =>
      obtain ⟨_,_,_,next⟩ := send_node move
      rw [next]
      exact ready
    case respond j ack =>
      cases ack
      rw [(respond_node move).2.2]
      exact ready
    case stop j =>
      rw [stop_node move]
      exact ready

private theorem output_readiness_persists {s t : Config n} {a : Act n} {i : Fin n}
    (move : (network uid).step s a t) (quiet : ¬ (tasks uid).member (timedOutputTask uid i) a)
    (ready : (node s i).status = .chosen) : (node t i).status = .chosen := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node move other]
  · have same : i = affectedNode a := by simpa using other
    subst i
    cases a <;> simp only [affectedNode] at quiet ready ⊢
    case respond j ack => exact (quiet ⟨rfl,rfl⟩).elim
    case invoke j impossible => exact impossible.elim
    case receive e v =>
      rw [receive_node move]
      split <;> exact ready
    case send j value =>
      obtain ⟨_,_,_,next⟩ := send_node move
      rwa [next]
    case stop j => rwa [stop_node move]
    case internal j cmd =>
      rcases control_status (internal_node move).2 with same | elected
      · exact same.trans ready
      · obtain ⟨_,_,_,_,_,_,chosen⟩ := elected
        exact chosen

theorem timed_send_service (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (timedSendTask uid i) = some d)
    (ready : (node (r.stateAt a) i).outgoing ≠ []) :
    ∃ j ≥ a, (∃ v t, r.events.get? j = some (.send i v,t)) ∧ time (j+1) ≤ time a+d.val ∧
      ∀ k, a ≤ k → k < j → ¬ (∃ v t, r.events.get? k = some (.send i v,t)) := by
  obtain ⟨j,after,occurs,due,first⟩ := deadline_of_persistent_ready clock deadline
    (fun s => (node s i).outgoing ≠ []) ready
    (fun k => waiting_send_enabled _ _ (never_stopped run live i k))
    (fun k label t hit => send_readiness_persists (run.2 k label t hit))
  exact ⟨j,after,(send_task_occurs i j).mp occurs,due,fun k lo hi hit =>
    first k lo hi ((send_task_occurs i k).mpr hit)⟩

theorem timed_delivery_service (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time) {e : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (timedDeliveryTask uid e) = some d)
    (ready : queue (r.stateAt a) e ≠ []) :
    ∃ j ≥ a, (∃ v t, r.events.get? j = some (.receive e v,t)) ∧ time (j+1) ≤ time a+d.val ∧
      ∀ k, a ≤ k → k < j → ¬ (∃ v t, r.events.get? k = some (.receive e v,t)) := by
  obtain ⟨j,after,occurs,due,first⟩ := deadline_of_persistent_ready clock deadline
    (fun s => queue s e ≠ []) ready (fun k => waiting_delivery_enabled (r.stateAt k) e)
    (fun k label t hit => delivery_readiness_persists (run.2 k label t hit))
  exact ⟨j,after,(deliver_task_occurs e j).mp occurs,due,fun k lo hi hit =>
    first k lo hi ((deliver_task_occurs e k).mpr hit)⟩

theorem timed_control_service (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (timedControlTask uid i) = some d) (ready : ControlReady (node (r.stateAt a) i)) :
    ∃ j ≥ a, (∃ c t, r.events.get? j = some (.internal i c,t)) ∧ time (j+1) ≤ time a+d.val ∧
      ∀ k, a ≤ k → k < j → ¬ (∃ c t, r.events.get? k = some (.internal i c,t)) := by
  obtain ⟨j,after,occurs,due,first⟩ := deadline_of_persistent_ready clock deadline
    (fun s => ControlReady (node s i)) ready
    (fun k => waiting_control_enabled _ _ (never_stopped run live i k))
    (fun k label t hit => control_readiness_persists (run.2 k label t hit))
  exact ⟨j,after,(control_task_occurs i j).mp occurs,due,fun k lo hi hit =>
    first k lo hi ((control_task_occurs i k).mpr hit)⟩

theorem timed_announcement_service (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (timedOutputTask uid i) = some d)
    (pending : (node (r.stateAt a) i).status = .chosen) :
    ∃ j ≥ a, (∃ t, r.events.get? j = some (.respond i (),t)) ∧ time (j+1) ≤ time a+d.val := by
  obtain ⟨j,after,occurs,due,_⟩ := deadline_of_persistent_ready clock deadline
    (fun s => (node s i).status = .chosen) pending
    (fun k => waiting_output_enabled _ _ (never_stopped run live i k))
    (fun k label t hit => output_readiness_persists (run.2 k label t hit))
  exact ⟨j,after,(output_task_occurs i j).mp occurs,due⟩

/-- A history has reached the requested occurrence rank at some cutoff
whose timestamp is at most the specified deadline. -/
def CountBy {D : Type} (r : Path (Config n) (Act n)) (time : Nat → ℝ≥0)
    (select : Act n → Option D) (rank : Nat) (deadline : ℝ≥0) : Prop :=
  ∃ k, time k ≤ deadline ∧ rank ≤ (history r select k).length

omit [NeZero n] in
private theorem count_length_mono {D : Type} (select : Act n → Option D) :
    Monotone (fun k => (history r select k).length) := by
  intro a b same
  induction same with
  | refl => exact le_rfl
  | @step k _ earlier =>
    change (history r select a).length ≤ (history r select k).length at earlier
    change (history r select a).length ≤ (history r select (k+1)).length
    simp only [history,List.length_append]
    omega

omit [NeZero n] in
private theorem length_after_first_selection {D : Type} (select : Act n → Option D)
    {a j : Nat} (after : a ≤ j)
    (quiet : ∀ k, a ≤ k → k < j → ∀ label t p,
      r.events.get? k = some (label,t) → select label ≠ some p)
    {label : Act n} {t : Config n} {v : D}
    (hit : r.events.get? j = some (label,t)) (selects : select label = some v) :
    (history r select (j+1)).length = (history r select a).length+1 := by
  have unchanged (k) (lower : a ≤ k) (upper : k ≤ j) :
      (history r select k).length = (history r select a).length := by
    induction lower with
    | refl => rfl
    | @step m lo ih =>
      have earlier := ih (Nat.le_of_succ_le upper)
      cases seen : r.events.get? m with
      | none => simpa [history,seen] using earlier
      | some e =>
        obtain ⟨act,state⟩ := e
        have nothing : select act = none := by
          cases h : select act with
          | none => rfl
          | some p => exact ((quiet m lo (by omega) act state p seen) h).elim
        simpa [history,seen,nothing] using earlier
  simp [history,hit,selects,unchanged j after le_rfl]

omit [NeZero n] in
private theorem common_count_cut {D E : Type}
    {first : Act n → Option D} {second : Act n → Option E} {x y : Nat} {limit : ℝ≥0}
    (a : CountBy r time first x limit) (b : CountBy r time second y limit) :
    ∃ atCut, time atCut ≤ limit ∧ x ≤ (history r first atCut).length ∧
      y ≤ (history r second atCut).length := by
  obtain ⟨k,early,firstRank⟩ := a
  obtain ⟨l,later,secondRank⟩ := b
  refine ⟨max k l,?_,firstRank.trans (count_length_mono _ (le_max_left ..)),
    secondRank.trans (count_length_mono _ (le_max_right ..))⟩
  rcases Nat.le_total k l with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- A send occurrence is due once the previous sends are complete and
the next occurrence has been produced by the reference evaluator. -/
theorem timed_next_send_rank {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a rank : Nat} {d : Duration}
    (deadline : bound (timedSendTask uid i) = some d)
    (previous : rank ≤ (history r (sendOn i) a).length)
    (produced : rank+1 ≤ (actualFrame uid cert r i a).outgoing.length) :
    CountBy r time (sendOn i) (rank+1) (time a+d.val) := by
  by_cases already : rank+1 ≤ (history r (sendOn i) a).length
  · exact ⟨a,le_self_add,already⟩
  obtain ⟨_,_,agreement⟩ := stream_conformance (cert := cert) run live a i
  have ready : (node (r.stateAt a) i).outgoing ≠ [] := by
    intro empty
    have lengthEq := congrArg List.length agreement.outgoing
    simp only [empty,List.append_nil] at lengthEq
    omega
  obtain ⟨j,after,⟨v,t,sent⟩,due,first⟩ := timed_send_service run live clock deadline ready
  have exactCount := length_after_first_selection (sendOn i) (v := v) after (by
    intro k lo hi label state p hit selected
    cases label with
    | send e msg =>
      have same : e = i := by
        by_contra different
        simp [sendOn,different] at selected
      subst e
      exact first k lo hi ⟨msg,state,hit⟩
    | invoke | respond | stop | internal | receive => simp [sendOn] at selected) sent
    (by simp [sendOn])
  exact ⟨j+1,due,by rw [exactCount]; omega⟩

/-- The send deadline composes with both predecessor sends and the
local control rank that produces the desired outgoing occurrence. -/
theorem timed_send_from_control_rank {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {rank steps : Nat} {limit : ℝ≥0}
    {d : Duration} (deadline : bound (timedSendTask uid i) = some d)
    (previous : CountBy r time (sendOn i) rank limit)
    (control : CountBy r time (internalAt i) steps limit)
    (produces : rank+1 ≤ (referenceFrame (uid i) (cert.stream (prev i)) steps).outgoing.length) :
    CountBy r time (sendOn i) (rank+1) (limit+d.val) := by
  obtain ⟨a,onTime,sendRank,controlRank⟩ := common_count_cut previous control
  have outputPrefix := reference_output_mono (uid i) (cert.stream (prev i)) controlRank
  have outputRank : rank+1 ≤ (actualFrame uid cert r i a).outgoing.length :=
    produces.trans (List.IsPrefix.length_le outputPrefix)
  obtain ⟨j,byDeadline,reached⟩ := timed_next_send_rank run live clock deadline sendRank outputRank
  exact ⟨j,byDeadline.trans (add_le_add onTime le_rfl),reached⟩

/-- A delivery occurrence is due once its send and all previous
deliveries have happened. The balance equation supplies a queue head
without assuming any per-message scheduling rule. -/
theorem timed_next_delivery_rank (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time) {e : Fin n} {rank : Nat} {limit : ℝ≥0} {d : Duration}
    (deadline : bound (timedDeliveryTask uid e) = some d)
    (previous : CountBy r time (receiveOn e) rank limit)
    (sent : CountBy r time (sendOn e) (rank+1) limit) :
    CountBy r time (receiveOn e) (rank+1) (limit+d.val) := by
  obtain ⟨a,byLimit,receiveRank,sendRank⟩ := common_count_cut previous sent
  by_cases already : rank+1 ≤ (history r (receiveOn e) a).length
  · exact ⟨a,byLimit.trans le_self_add,already⟩
  have ready : queue (r.stateAt a) e ≠ [] := by
    intro empty
    have lengthEq := congrArg List.length (link_history_balance run e a)
    simp only [empty,List.append_nil] at lengthEq
    omega
  obtain ⟨j,after,⟨v,t,received⟩,due,first⟩ := timed_delivery_service run clock deadline ready
  have exactCount := length_after_first_selection (receiveOn e) (v := v) after (by
    intro k lo hi label state p hit selected
    cases label with
    | receive atEdge msg =>
      have same : atEdge = e := by
        by_contra different
        simp [receiveOn,different] at selected
      subst atEdge
      exact first k lo hi ⟨msg,state,hit⟩
    | invoke | respond | stop | internal | send => simp [receiveOn] at selected) received
    (by simp [receiveOn])
  exact ⟨j+1,due.trans (add_le_add byLimit le_rfl),by rw [exactCount]; omega⟩


private theorem control_inbox_nonincreasing {s t : Local} {c : Control}
    (move : perform s c = some t) : t.incoming.length ≤ s.incoming.length := by
  cases c <;> cases mode : s.stage <;> cases inbox : s.incoming <;>
    simp [perform,mode,inbox] at move
  all_goals first | (subst t; simp) | (obtain ⟨_,rfl⟩ := move; simp)

private theorem incoming_length_le_delivered (run : r.IsExecution (network uid))
    (i : Fin n) (k : Nat) :
    (node (r.stateAt k) i).incoming.length ≤ (history r (receiveOn (prev i)) k).length := by
  induction k with
  | zero =>
    simp [history,Path.stateAt,initial_node run.1,initial]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa [Path.stateAt,history,event] using ih
    | some pair =>
      obtain ⟨label,t⟩ := pair
      rw [Path.poststate event]
      have step := run.2 k label t event
      by_cases affected : i = affectedNode label
      · subst i
        cases label with
        | invoke _ impossible => exact impossible.elim
        | send i v =>
          obtain ⟨_,_,_,moved⟩ := send_node step
          simp only [affectedNode] at ih ⊢
          simpa [moved,history,receiveOn,event] using ih
        | respond i ok =>
          cases ok
          simp only [affectedNode] at ih ⊢
          simpa [(respond_node step).2.2,history,receiveOn,event] using ih
        | stop i =>
          simp only [affectedNode] at ih ⊢
          simpa [stop_node step,history,receiveOn,event] using ih
        | internal i c =>
          simp only [affectedNode] at ih ⊢
          have grows := (control_inbox_nonincreasing (internal_node step).2).trans ih
          simpa [history,receiveOn,event] using grows
        | receive e v =>
          simp only [affectedNode] at ih ⊢
          have back : prev (advance e 1) = e := by simp
          rw [back] at ih ⊢
          rw [receive_node step]
          split <;> simp [history,event,receiveOn] <;> omega
      · rw [other_node step affected]
        exact ih.trans (count_length_mono (receiveOn (prev i)) (Nat.le_succ k))

/-- The reference evaluator's consumed prefix consists exactly of the
delivered occurrences with the actual inbox removed. -/
theorem reference_inputs_accounted {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (k : Nat) :
    (cert.stream (prev i)).length - (actualFrame uid cert r i k).incoming.length +
      (node (r.stateAt k) i).incoming.length = (history r (receiveOn (prev i)) k).length := by
  obtain ⟨future,sequence,agreement⟩ := stream_conformance (cert := cert) run live k i
  have arrivals := congrArg List.length sequence
  have inbox := congrArg List.length agreement.incoming
  rw [List.length_append] at arrivals inbox
  change (history r (receiveOn (prev i)) k).length + future.length =
    (cert.stream (prev i)).length at arrivals
  change (node (r.stateAt k) i).incoming.length + future.length =
    (actualFrame uid cert r i k).incoming.length at inbox
  have bounded := incoming_length_le_delivered run i k
  omega

def referenceInputsNeeded (own : Nat) (input : List Nat) (rank : Nat) : Nat :=
  let frame := referenceFrame own input rank
  input.length - frame.incoming.length +
    match frame.stage with
    | .compare .. => 0
    | _ => 1

/-- A next local control occurrence is due when its predecessor
occurrences and its necessary input prefix have happened. A compare
does not wait for a new receive. -/
theorem timed_next_control_rank {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {rank : Nat} {limit : ℝ≥0} {d : Duration}
    (deadline : bound (timedControlTask uid i) = some d)
    (previous : CountBy r time (internalAt i) rank limit)
    (arrivals : CountBy r time (receiveOn (prev i))
      (referenceInputsNeeded (uid i) (cert.stream (prev i)) rank) limit) :
    CountBy r time (internalAt i) (rank+1) (limit+d.val) := by
  obtain ⟨a,byLimit,controlRank,inputRank⟩ := common_count_cut previous arrivals
  by_cases already : rank+1 ≤ (history r (internalAt i) a).length
  · exact ⟨a,byLimit.trans le_self_add,already⟩
  have exactRank : (history r (internalAt i) a).length = rank := by omega
  have exactFrame : actualFrame uid cert r i a =
      referenceFrame (uid i) (cert.stream (prev i)) rank := by simp [actualFrame,exactRank]
  have accounting := reference_inputs_accounted (cert := cert) run live i a
  obtain ⟨_,_,agreement⟩ := stream_conformance (cert := cert) run live a i
  have ready : ControlReady (node (r.stateAt a) i) := by
    unfold ControlReady
    rw [agreement.stage,exactFrame]
    rw [exactFrame] at accounting
    cases mode : (referenceFrame (uid i) (cert.stream (prev i)) rank).stage
    case compare => trivial
    all_goals
      have nextInput :
          (cert.stream (prev i)).length - (referenceFrame (uid i) (cert.stream (prev i)) rank).incoming.length + 1 ≤
            (history r (receiveOn (prev i)) a).length := by
        simpa [referenceInputsNeeded,mode] using inputRank
      intro empty
      simp only [empty,List.length_nil,Nat.add_zero] at accounting
      omega
  obtain ⟨j,after,⟨cmd,t,executed⟩,due,first⟩ := timed_control_service run live clock deadline ready
  have exactCount := length_after_first_selection (internalAt i) (v := cmd) after (by
    intro k lo hi label state p hit selected
    cases label with
    | internal atNode cmd =>
      have same : atNode = i := by
        by_contra different
        simp [internalAt,different] at selected
      subst atNode
      exact first k lo hi ⟨cmd,state,hit⟩
    | invoke | respond | stop | receive | send => simp [internalAt] at selected) executed
    (by simp [internalAt])
  exact ⟨j+1,due.trans (add_le_add byLimit le_rfl),by rw [exactCount]; omega⟩

private theorem reported_has_announcement (run : r.IsExecution (network uid)) (i : Fin n) (k : Nat)
    (reported : (node (r.stateAt k) i).status = .reported) :
    ∃ j < k, ∃ t, r.events.get? j = some (.respond i (),t) := by
  induction k with
  | zero => simp [Path.stateAt,initial_node run.1,initial] at reported
  | succ k ih =>
    cases seen : r.events.get? k with
    | none =>
      obtain ⟨j,early,t,hit⟩ := ih (by simpa [Path.stateAt,seen] using reported)
      exact ⟨j,by omega,t,hit⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate seen] at reported
      have step := run.2 k a t seen
      by_cases other : i ≠ affectedNode a
      · rw [other_node step other] at reported
        obtain ⟨j,early,u,hit⟩ := ih reported
        exact ⟨j,by omega,u,hit⟩
      · have same : i = affectedNode a := by simpa using other
        subst i
        have prior : (node (r.stateAt k) (affectedNode a)).status = .reported ∨
            a = .respond (affectedNode a) () := by
          cases a <;> simp only [affectedNode] at reported ⊢
          case invoke j impossible => exact impossible.elim
          case send j v =>
            obtain ⟨_,_,_,moved⟩ := send_node step
            rw [moved] at reported
            exact Or.inl reported
          case receive e v =>
            rw [receive_node step] at reported
            exact Or.inl (by split at reported <;> exact reported)
          case respond i result => cases result; exact Or.inr trivial
          case stop i =>
            rw [stop_node step] at reported
            exact Or.inl reported
          case internal i c =>
            rcases control_status (internal_node step).2 with stable | elected
            · exact Or.inl (stable ▸ reported)
            · obtain ⟨_,_,_,_,_,_,chosen⟩ := elected
              rw [chosen] at reported
              contradiction
        rcases prior with historical | here
        · obtain ⟨j,early,u,hit⟩ := ih historical
          exact ⟨j,by omega,u,hit⟩
        · exact ⟨k,Nat.lt_succ_self _,t,here ▸ seen⟩

/-- A timely reference selection yields a timely real announcement. If
the process already reported, use that earlier event; otherwise its
announcement task is enabled and retains the chosen status. -/
theorem timed_announcement_from_reference {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {rank : Nat} {limit : ℝ≥0}
    {d : Duration} (deadline : bound (timedOutputTask uid i) = some d)
    (localWork : CountBy r time (internalAt i) rank limit)
    (selected : (referenceFrame (uid i) (cert.stream (prev i)) rank).status ≠ .searching) :
    ∃ j t, r.events.get? j = some (.respond i (),t) ∧ time (j+1) ≤ limit+d.val := by
  obtain ⟨a,byLimit,rankReached⟩ := localWork
  obtain ⟨_,_,agrees⟩ := stream_conformance (cert := cert) run live a i
  have decided : (node (r.stateAt a) i).status ≠ .searching := by
    intro trying
    apply selected
    exact reference_unselected_before _ _ rankReached (agrees.unselected.mp trying)
  cases status : (node (r.stateAt a) i).status with
  | searching => exact (decided status).elim
  | chosen =>
    obtain ⟨j,_,⟨t,hit⟩,due⟩ := timed_announcement_service run live clock deadline status
    exact ⟨j,t,hit,due.trans (add_le_add byLimit le_rfl)⟩
  | reported =>
    obtain ⟨j,earlier,t,hit⟩ := reported_has_announcement run i a status
    exact ⟨j,t,hit,(clock.mono (Nat.succ_le_of_lt earlier)).trans (byLimit.trans le_self_add)⟩

omit [NeZero n] in
theorem CountBy.relax {D : Type} {select : Act n → Option D} {rank : Nat} {early later : ℝ≥0}
    (known : CountBy r time select rank early) (fits : early ≤ later) :
    CountBy r time select rank later := by
  obtain ⟨cut,onTime,reached⟩ := known
  exact ⟨cut,onTime.trans fits,reached⟩

end DistributedAlgorithms.AsyncPeterson
