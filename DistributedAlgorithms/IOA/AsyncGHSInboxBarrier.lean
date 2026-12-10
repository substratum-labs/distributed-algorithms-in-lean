import DistributedAlgorithms.IOA.AsyncGHSConnectDelivery
import DistributedAlgorithms.IOA.AsyncGHSConnectLevel
import DistributedAlgorithms.IOA.AsyncGHSInitiateMark

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Some earlier entry precedes every occurrence of the later payload. -/
private def InboxBarrier (earlier later : Port × Packet) (queue : List (Port × Packet)) : Prop :=
  ∃ pre post, queue = pre ++ earlier :: post ∧ later ∉ pre

omit [DecidableEq Port] in
private theorem InboxBarrier.extend {a b : Port × Packet} {queue extra : List (Port × Packet)}
    (barrier : InboxBarrier a b queue) : InboxBarrier a b (queue ++ extra) := by
  obtain ⟨pre,post,shape,absent⟩ := barrier
  exact ⟨pre,post ++ extra,by simp [shape,List.append_assoc],absent⟩

omit [DecidableEq Port] in
private theorem InboxBarrier.of_mem {a b : Port × Packet} {queue : List (Port × Packet)}
    (mem : a ∈ queue) (absent : b ∉ queue) : InboxBarrier a b queue := by
  obtain ⟨pre,post,shape⟩ := List.append_of_mem mem
  exact ⟨pre,post,shape,fun found => absent (shape ▸ List.mem_append_left _ found)⟩

omit [DecidableEq Port] in
private theorem InboxBarrier.pop {a b head : Port × Packet} {tail : List (Port × Packet)}
    (barrier : InboxBarrier a b (head :: tail)) (other : head ≠ a) :
    InboxBarrier a b tail := by
  obtain ⟨pre,post,shape,absent⟩ := barrier
  cases pre with
  | nil => exact (other (List.cons.inj shape).1).elim
  | cons entry rest =>
    exact ⟨rest,post,(List.cons.inj shape).2,
      fun found => absent (List.mem_cons_of_mem _ found)⟩

omit [DecidableEq Port] in
private theorem InboxBarrier.blocks_head {a b : Port × Packet} {tail : List (Port × Packet)}
    (barrier : InboxBarrier a b (b :: tail)) (distinct : b ≠ a) : False := by
  obtain ⟨pre,post,shape,absent⟩ := barrier
  cases pre with
  | nil => exact distinct (List.cons.inj shape).1
  | cons entry rest =>
    exact absent ((List.cons.inj shape).1.symm ▸ List.mem_cons_self ..)

private theorem local_barrier_or_service
    {i : Node} {s t : State Port} {a : Action Node Port} {earlier later : Port × Packet}
    (step : localStep G i s a t) (barrier : InboxBarrier earlier later s.inbox) :
    InboxBarrier earlier later t.inbox ∨
      ∃ tail, a = .internal i () ∧ s.inbox = earlier :: tail := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact Or.inl barrier
    · rw [wake_inbox]
      exact Or.inl barrier
  | stop =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl barrier
  | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl (barrier.extend)
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact Or.inl barrier
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    cases shape : s.inbox with
    | nil => exact (nonempty shape).elim
    | cons head tail =>
      by_cases same : head = earlier
      · exact Or.inr ⟨tail,rfl,congrArg (fun entry => entry :: tail) same⟩
      · obtain ⟨p,packet⟩ := head
        have still : InboxBarrier earlier later tail :=
          (shape ▸ barrier).pop same
        obtain ⟨extra,eq⟩ := dispatch_inbox_prefix (G.incident j) G.weight {s with inbox := tail} p packet
        simp only [handle,shape]
        rw [← eq]
        exact Or.inl still.extend

variable [DecidableEq Node]

private theorem inbox_barrier_until_service (run : r.IsExecution (network G)) {a b : Nat}
    {i : Node} {old new : Port × Packet} (before : a ≤ b)
    (barrier : InboxBarrier old new (r.stateAt a (.inl i)).inbox) :
    InboxBarrier old new (r.stateAt b (.inl i)).inbox ∨
      ∃ k, a ≤ k ∧ k < b ∧ ∃ t tail, r.events.get? k = some (.internal i (),t) ∧
        (r.stateAt k (.inl i)).inbox = old :: tail := by
  induction before with
  | refl => exact Or.inl barrier
  | @step k before ih =>
    rcases ih with still | ⟨j,early,prior,t,tail,hit,shape⟩
    · cases event : r.events.get? k with
      | none => exact Or.inl (by simpa only [Path.stateAt,event] using still)
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
          (run.2 k a t event).2 (.inl i)
        have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
        unfold Participates at part
        split at part
        · exact Or.inl (next.symm ▸ part.symm ▸ still)
        · rcases local_barrier_or_service part still with preserved | ⟨tail,rfl,head⟩
          · exact Or.inl (next.symm ▸ preserved)
          · exact Or.inr ⟨k,before,Nat.lt_succ_self k,t,tail,event,head⟩
    · exact Or.inr ⟨j,early,prior.trans (Nat.lt_succ_self k),t,tail,hit,shape⟩

/-- Exact inbox append for one physical delivery at its destination. -/
private theorem delivery_appends (run : r.IsExecution (network G))
    {k : Nat} {e : Port} {m : Packet} {t : Config Node Port}
    (received : r.events.get? k = some (.receive e m,t)) :
    (r.stateAt (k+1) (.inl (G.target e))).inbox =
      (r.stateAt k (.inl (G.target e))).inbox ++ [(G.reverse e,m)] := by
  have part : Participates (process G (G.target e)) (r.stateAt k (.inl (G.target e)))
      (.receive e m) (t (.inl (G.target e))) := (run.2 _ _ _ received).2 (.inl (G.target e))
  have step : localStep G (G.target e) (r.stateAt k (.inl (G.target e)))
      (.receive e m) (t (.inl (G.target e))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
  obtain ⟨_,effect⟩ := step
  simp only [Path.stateAt,received,effect]

/-- An entry buffered before a newly received distinct payload must
reach head service before the new payload can be serviced, provided the
new payload was absent at delivery. -/
theorem earlier_inbox_entry_serviced_before_new_delivery
    (run : r.IsExecution (network G))
    {d n e m t u old tail} (received : r.events.get? d = some (.receive e m,t))
    (observe : d < n)
    (present : old ∈ (r.stateAt d (.inl (G.target e))).inbox)
    (absent : (G.reverse e,m) ∉ (r.stateAt d (.inl (G.target e))).inbox)
    (different : (G.reverse e,m) ≠ old)
    (_service : r.events.get? n = some (.internal (G.target e) (),u))
    (head : (r.stateAt n (.inl (G.target e))).inbox = (G.reverse e,m) :: tail) :
    ∃ k, d < k ∧ k < n ∧ ∃ v rest, r.events.get? k = some (.internal (G.target e) (),v) ∧
      (r.stateAt k (.inl (G.target e))).inbox = old :: rest := by
  have barrier : InboxBarrier old (G.reverse e,m) (r.stateAt (d+1) (.inl (G.target e))).inbox := by
    rw [delivery_appends run received]
    exact (InboxBarrier.of_mem present absent).extend
  obtain still | ⟨k,earlier,later,witness⟩ := inbox_barrier_until_service run observe barrier
  · rw [head] at still
    exact (still.blocks_head different).elim
  · exact ⟨k,earlier,later,witness⟩


/-- If a Connect arrives before the first Initiate on a direction, the
receiver must handle a matching Connect before it can handle that Initiate.
The earlier handler may defer the Connect. -/
theorem preceding_connect_serviced_before_first_initiate (run : r.IsExecution (network G))
    {h d n : Nat} {e : Port} {k l f : Nat} {m : Mode} {u v : Config Node Port}
    (connectReceived : r.events.get? h = some (.receive e (.connect k),u))
    (initiateReceived : r.events.get? d = some (.receive e (.initiate l f m),v))
    (ordered : h < d) (observe : d < n)
    (first : ∀ j < d, ∀ l' f' m' t,
      r.events.get? j ≠ some (.receive e (.initiate l' f' m'),t))
    {tail : List (Port × Packet)}
    (head : (r.stateAt n (.inl (G.target e))).inbox = (G.reverse e,.initiate l f m) :: tail) :
    ∃ j, h < j ∧ j < n ∧ ∃ t rest, r.events.get? j = some (.internal (G.target e) (),t) ∧
      (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect k) :: rest := by
  rcases received_connect_pending_or_completed run connectReceived ordered with
    earlier | ⟨j,after,before,t,rest,service,connectHead,_⟩
  · have noInitiate : (G.reverse e,Packet.initiate l f m) ∉ (r.stateAt d (.inl (G.target e))).inbox := by
      intro mem
      obtain ⟨_,j,prior,t,received⟩ := inbox_packet_has_receive run d mem
      rw [G.reverse_reverse] at received
      exact first j prior l f m t received
    have acts : InboxBarrier (G.reverse e,Packet.connect k) (G.reverse e,Packet.initiate l f m)
        (r.stateAt (d+1) (.inl (G.target e))).inbox := by
      rw [delivery_appends run initiateReceived]
      exact (InboxBarrier.of_mem earlier noInitiate).extend
    rcases inbox_barrier_until_service run observe acts with still | ⟨j,after,before,witness⟩
    · rw [head] at still
      exact (still.blocks_head (by simp)).elim
    · exact ⟨j,ordered.trans (show d < j from after),before,witness⟩
  · exact ⟨j,after,before.trans observe,t,rest,service,connectHead⟩

/-- No Connect or Initiate has yet been sent by the source of this port. -/
def NoPriorControl (r : Path (Config Node Port) (Action Node Port)) (p : Port) (n : Nat) : Prop :=
  ∀ k < n, ∀ packet t, BranchControl packet → r.events.get? k ≠ some (.send p packet,t)

private theorem basic_port_has_no_prior_control (run : r.IsExecution (network G))
    {n : Nat} {p : Port} (basic : (r.stateAt n (.inl (G.source p))).status p = .basic) :
    NoPriorControl r p n := by
  intro k earlier packet t control sent
  have nonbasic : (r.stateAt k (.inl (G.source p))).status p ≠ .basic := by
    cases packet with
    | connect level =>
      rw [sent_connect_has_branch run sent]
      simp
    | initiate l f m => exact sent_initiate_uses_nonbasic_port run sent
    | test | accept | reject | report | changeRoot => exact control.elim
  exact nonbasic_persists run.2 earlier.le nonbasic basic

omit [DecidableEq Node] in
private theorem basic_before_wake {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} (basic : (wake ports w s).status p = .basic) :
    s.status p = .basic := by
  unfold wake at basic
  split at basic
  · split at basic
    · exact basic
    · rename_i e _
      by_cases same : p = e
      · simp [select,emit,same] at basic
      · simpa [select,emit,same] using basic
  · exact basic

/-- The earlier Connect handler's recorded result before a subsequent
service. Deferral preserves the directed payload with its actual gate.
Completion witnesses the physical reciprocal reply before the later handler. -/
def ConnectServiceBefore (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (p : Port) (level j n : Nat) (t : Config Node Port) (tail : List (Port × Packet)) : Prop :=
  let s := {r.stateAt j (.inl i) with inbox := tail}
  let awake := wake (G.incident i) G.weight s
  (awake.status p = .basic ∧ awake.level ≤ level ∧
    (t (.inl i)).inbox = tail ++ [(p,.connect level)] ∧ NoPriorControl r p j) ∨
  ∃ k, j < k ∧ k < n ∧ ∃ l f m u,
    r.events.get? k = some (.send p (.initiate l f m),u) ∧
    InitiateOrigin (G.incident i) G.weight s p (.connect level) p l f m

theorem connect_service_result_before_later (run : r.IsExecution (network G))
    {j n i p level t tail u} (earlier : j < n)
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect level) :: tail)
    (service : r.events.get? n = some (.internal i (),u)) :
    ConnectServiceBefore G r i p level j n t tail := by
  let rest := {r.stateAt j (.inl i) with inbox := tail}
  let awake := wake (G.incident i) G.weight rest
  by_cases done : CompletedConnect (G.incident i) G.weight rest p level
  · exact Or.inr (completed_connect_reply_sent_before_next_service run event head done earlier service)
  · have basic : awake.status p = .basic := by
      by_contra nonbasic
      exact done (Or.inr nonbasic)
    have notLower : ¬ level < awake.level := fun less => done (Or.inl less)
    have owned := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have prior : NoPriorControl r p j :=
      basic_port_has_no_prior_control run (by rw [owned]; exact basic_before_wake (s := rest) basic)
    refine Or.inl ⟨basic,Nat.le_of_not_gt notLower,?_,prior⟩
    rw [service_head_effect run.2 event head]
    change (receiveConnect (G.incident i) G.weight rest p level).inbox =
      tail ++ [(p,Packet.connect level)]
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right notLower, ite_eq_left basic]
    change awake.inbox ++ [(p,Packet.connect level)] = _
    rw [wake_inbox]

/-- A Connect serviced on a port that previously sent Connect or Initiate
cannot be deferred. Its reciprocal Initiate has already been physically sent
before any later inbox service. -/
theorem connect_service_after_prior_control_has_reply (run : r.IsExecution (network G))
    {j n i p level t tail u h packet v} (earlier : j < n)
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect level) :: tail)
    (controlBefore : h < j) (control : BranchControl packet)
    (priorSend : r.events.get? h = some (.send p packet,v))
    (service : r.events.get? n = some (.internal i (),u)) :
    ∃ k, j < k ∧ k < n ∧ ∃ l f m after,
      r.events.get? k = some (.send p (.initiate l f m),after) ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
        p (.connect level) p l f m := by
  rcases connect_service_result_before_later run earlier event head service with
      ⟨_,_,_,noEarlier⟩ | reply
  · exact (noEarlier h controlBefore packet v control priorSend).elim
  · exact reply

/-- For any same-payload service after a direction's first Initiate receipt,
a preceding Connect from the relay history has already had an actual head
service. That service either took the Basic-port deferral guard or generated
a reply already sent before this later handler. -/
theorem first_relay_preceding_connect_outcome (run : r.IsExecution (network G))
    {d n : Nat} {e : Port} {l f : Nat} {m : Mode} {t u : Config Node Port}
    (delivered : r.events.get? d = some (.receive e (.initiate l f m),t)) (observe : d < n)
    (first : ∀ h < d, ∀ l' f' m' v, r.events.get? h ≠ some (.receive e (.initiate l' f' m'),v))
    {tail : List (Port × Packet)}
    (head : (r.stateAt n (.inl (G.target e))).inbox = (G.reverse e,.initiate l f m) :: tail)
    (service : r.events.get? n = some (.internal (G.target e) (),u)) :
    ∃ j < d, ∃ packet p rest v, r.events.get? j = some (.internal (G.source e) (),v) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: rest ∧
      InitiateOrigin (G.incident (G.source e)) G.weight {r.stateAt j (.inl (G.source e)) with inbox := rest}
        p packet e l f m ∧
      (∀ l' f' m', packet = .initiate l' f' m' →
        ∃ h < d, ∃ level w, r.events.get? h = some (.receive e (.connect level),w) ∧
          ∃ k, h < k ∧ k < n ∧ ∃ q remaining, r.events.get? k = some (.internal (G.target e) (),q) ∧
            (r.stateAt k (.inl (G.target e))).inbox = (G.reverse e,.connect level) :: remaining ∧
            ConnectServiceBefore G r (G.target e) (G.reverse e) level k n q remaining) := by
  obtain ⟨sentAt,sentBefore,sendState,sent,j,generationBefore,v,p,packet,rest,generated,original,origin,relay⟩ :=
    first_received_initiate_has_relay_prefix run delivered first
  refine ⟨j,generationBefore.trans sentBefore,packet,p,rest,v,generated,original,origin,?_⟩
  intro l' f' m' isRelay
  obtain ⟨h,earlier,level,w,connect⟩ := relay l' f' m' isRelay
  obtain ⟨k,after,before,q,remaining,connectService,connectHead⟩ :=
    preceding_connect_serviced_before_first_initiate run connect delivered earlier observe first head
  exact ⟨h,earlier,level,w,connect,k,after,before,q,remaining,connectService,connectHead,
    connect_service_result_before_later run before connectService connectHead service⟩


end DistributedAlgorithms.GHS.Protocol

