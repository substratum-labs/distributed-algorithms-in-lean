import DistributedAlgorithms.IOA.AsyncGHSBranchTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

private def history (r : Path (Config Node Port) (Action Node Port))
    (project : Action Node Port → Option Packet) : Nat → List Packet
  | 0 => []
  | n+1 => history r project n ++ ((r.events.get? n).bind fun e => project e.1).toList

private theorem history_prefix {r : Path (Config Node Port) (Action Node Port)}
    (project : Action Node Port → Option Packet) {a b : Nat} (before : a ≤ b) :
    history r project a <+: history r project b := by
  induction before with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append ..)

private theorem history_occurrence {r : Path (Config Node Port) (Action Node Port)}
    (project : Action Node Port → Option Packet) (n : Nat) {k : Nat} {packet : Packet}
    (found : (history r project n)[k]? = some packet) :
    ∃ j < n, ∃ a t, r.events.get? j = some (a,t) ∧ project a = some packet ∧
      (history r project j).length = k := by
  induction n with
  | zero => simp [history] at found
  | succ n ih =>
    by_cases old : k < (history r project n).length
    · rw [history,List.getElem?_append_left old] at found
      obtain ⟨j,before,witness⟩ := ih found
      exact ⟨j,before.trans (Nat.lt_succ_self n),witness⟩
    · rw [history,List.getElem?_append_right (by omega)] at found
      cases event : r.events.get? n with
      | none => simp [event] at found
      | some hit =>
        obtain ⟨a,t⟩ := hit
        cases selection : project a with
        | none => simp [event,selection] at found
        | some value =>
          have bound := (List.getElem?_eq_some_iff.mp found).1
          simp [event,selection] at bound
          obtain rfl : k = (history r project n).length := by omega
          have same : value = packet := by simpa [event,selection] using found
          exact ⟨n,Nat.lt_succ_self n,a,t,event,same ▸ selection,rfl⟩

variable [DecidableEq Port]

private def outgoing (p : Port) : Action Node Port → Option Packet
  | .send e m => if e = p then some m else none
  | _ => none

private def incoming (p : Port) : Action Node Port → Option Packet
  | .receive e m => if e = p then some m else none
  | _ => none

variable [DecidableEq Node]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem channel_step {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) (p : Port) :
    wirePackets s p ++ (outgoing p a).toList = (incoming p a).toList ++ wirePackets t p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
    (s (.inr p)) a (t (.inr p)) := step.2 (.inr p)
  cases a with
  | send e m =>
    by_cases same : e = p
    · subst e
      symm
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
        SerialFIFO.channel,outgoing,incoming] using part
    · symm
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,outgoing,incoming,same] using part
  | receive e m =>
    by_cases same : e = p
    · subst e
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
        SerialFIFO.channel,outgoing,incoming] using part
    · symm
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,outgoing,incoming,same] using part
  | invoke | respond | stop | internal =>
    symm
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,outgoing,incoming] using part

private theorem histories_balance (run : r.IsExecution (network G)) (p : Port) (n : Nat) :
    history r (outgoing p) n = history r (incoming p) n ++ wirePackets (r.stateAt n) p := by
  induction n with
  | zero =>
    have init : wirePackets r.start p = [] := run.1 (.inr p)
    simp [history,Path.stateAt,init]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa [history,Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      simpa [history,Path.stateAt,event,ih,List.append_assoc] using
        congrArg (history r (incoming p) n ++ ·) (channel_step (run.2 n a t event) p)

omit [DecidableEq Node] in
private theorem earlier_send_has_ordinal
    {k n : Nat} {p : Port} {m : Packet} {t : Config Node Port}
    (event : r.events.get? k = some (.send p m,t)) (before : k < n) :
    (history r (outgoing p) n)[(history r (outgoing p) k).length]? = some m := by
  have added : (history r (outgoing p) (k+1))[(history r (outgoing p) k).length]? = some m := by
    simp [history,event,outgoing]
  obtain ⟨tail,eq⟩ := history_prefix (r := r) (outgoing p) (show k+1 ≤ n from before)
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp added).1]
  exact added

private theorem receive_matches_ordinal (run : r.IsExecution (network G))
    {d : Nat} {p : Port} {last : Packet} {t : Config Node Port}
    (delivered : r.events.get? d = some (.receive p last,t)) :
    ∃ k < d, ∃ u, r.events.get? k = some (.send p last,u) ∧
      (history r (outgoing p) k).length = (history r (incoming p) d).length := by
  let receiveCount := (history r (incoming p) d).length
  have queueHead : wirePackets (r.stateAt d) p = last :: wirePackets t p := by
    have step := channel_step (run.2 d _ _ delivered) p
    simpa [incoming,outgoing] using step
  have found : (history r (outgoing p) d)[receiveCount]? = some last := by
    rw [histories_balance run p d,queueHead]
    simp [receiveCount]
  obtain ⟨k,before,action,u,event,selected,rank⟩ := history_occurrence (outgoing p) d found
  have form (a : Action Node Port) (m : Packet) (selected : outgoing p a = some m) :
      a = .send p m := by
    cases a <;> simp_all [outgoing]
  obtain rfl := form action last selected
  exact ⟨k,before,u,event,rank⟩

private theorem ordinal_wire_residence (run : r.IsExecution (network G))
    {j d p m u} (sent : r.events.get? j = some (.send p m,u))
    (rank : (history r (outgoing p) j).length = (history r (incoming p) d).length) :
    ∀ k, j < k → k ≤ d → m ∈ wirePackets (r.stateAt k) p := by
  intro k start finish
  have found := earlier_send_has_ordinal sent start
  have receivedCount := (history_prefix (r := r) (incoming p) finish).length_le
  have afterPrefix : (history r (incoming p) k).length ≤ (history r (outgoing p) j).length :=
    receivedCount.trans (Nat.le_of_eq rank.symm)
  rw [histories_balance run p k,List.getElem?_append_right afterPrefix] at found
  exact List.mem_of_getElem? found

/-- At a physical receive, the ordinal-matched send's payload was in
the physical FIFO continuously from just after that send to the receive. -/
theorem receive_has_wire_residence (run : r.IsExecution (network G))
    {d p m t} (received : r.events.get? d = some (.receive p m,t)) :
    ∃ j < d, ∃ u, r.events.get? j = some (.send p m,u) ∧
      ∀ k, j < k → k ≤ d → m ∈ wirePackets (r.stateAt k) p := by
  obtain ⟨j,before,u,sent,rank⟩ := receive_matches_ordinal run received
  exact ⟨j,before,u,sent,ordinal_wire_residence run sent rank⟩


/-- Distinct deliveries on one FIFO trace to distinct physical sends. -/
theorem distinct_receives_have_distinct_sends (run : r.IsExecution (network G))
    {d d' : Nat} {p : Port} {m m' : Packet} {t t' : Config Node Port}
    (before : d < d') (earlier : r.events.get? d = some (.receive p m,t))
    (later : r.events.get? d' = some (.receive p m',t')) :
    ∃ k < d, ∃ k' < d', ∃ u u',
      r.events.get? k = some (.send p m,u) ∧ r.events.get? k' = some (.send p m',u') ∧ k ≠ k' := by
  obtain ⟨k,pre,u,sent,rank⟩ := receive_matches_ordinal run earlier
  obtain ⟨k',pre',u',sent',rank'⟩ := receive_matches_ordinal run later
  refine ⟨k,pre,k',pre',u,u',sent,sent',?_⟩
  have grown := (history_prefix (r := r) (incoming p) (show d+1 ≤ d' from before)).length_le
  have strict : (history r (incoming p) d).length < (history r (incoming p) d').length := by
    simp [history,earlier,incoming] at grown
    omega
  intro same
  subst k'
  exact (Nat.ne_of_lt strict) (rank.symm.trans rank')

private theorem ordinal_sent_prefix_exact (run : r.IsExecution (network G))
    {k d : Nat} {p : Port} (before : k < d)
    (rank : (history r (outgoing p) k).length = (history r (incoming p) d).length) :
    ∀ j < k, ∀ packet v, r.events.get? j = some (.send p packet,v) →
      ∃ h, j < h ∧ h < d ∧ ∃ w, r.events.get? h = some (.receive p packet,w) ∧
        (history r (outgoing p) j).length = (history r (incoming p) h).length := by
  intro j earlier packet v sent
  let receiveCount := (history r (incoming p) d).length
  have atSend := earlier_send_has_ordinal sent (earlier.trans before)
  have larger := earlier_send_has_ordinal sent earlier
  have lt : (history r (outgoing p) j).length < receiveCount :=
    (List.getElem?_eq_some_iff.mp larger).1.trans_le (Nat.le_of_eq rank)
  rw [histories_balance run p d, List.getElem?_append_left lt] at atSend
  obtain ⟨h,previous,receive,w,hit,kind,receiveRank⟩ := history_occurrence (incoming p) d atSend
  have label : receive = .receive p packet := by
    cases receive <;> simp_all [incoming]
  have delivered := label ▸ hit
  have afterSend : j < h := by
    by_contra! early
    obtain ⟨sendAt,prior,_,other,otherRank⟩ := receive_matches_ordinal run delivered
    have strict := (List.getElem?_eq_some_iff.mp
      (earlier_send_has_ordinal other (prior.trans_le early))).1
    rw [otherRank,receiveRank] at strict
    exact (Nat.lt_irrefl _) strict
  exact ⟨h,afterSend,previous,w,delivered,receiveRank.symm⟩

private theorem ordinal_sent_prefix (run : r.IsExecution (network G))
    {k d : Nat} {p : Port} (before : k < d)
    (rank : (history r (outgoing p) k).length = (history r (incoming p) d).length) :
    ∀ j < k, ∀ packet v, r.events.get? j = some (.send p packet,v) →
      ∃ h, j < h ∧ h < d ∧ ∃ w, r.events.get? h = some (.receive p packet,w) := by
  intro j earlier packet v sent
  obtain ⟨h,before,after,w,event,_⟩ := ordinal_sent_prefix_exact run before rank j earlier packet v sent
  exact ⟨h,before,after,w,event⟩

/-- One ordinal-matched witness gives both the continuous wire residence
and the earlier-send delivery prefix. -/
theorem receive_has_residence_and_ordered_prefix (run : r.IsExecution (network G))
    {d : Nat} {p : Port} {last : Packet} {t : Config Node Port}
    (delivered : r.events.get? d = some (.receive p last,t)) :
    ∃ k < d, ∃ u, r.events.get? k = some (.send p last,u) ∧
      (∀ h, k < h → h ≤ d → last ∈ wirePackets (r.stateAt h) p) ∧
      ∀ j < k, ∀ packet v, r.events.get? j = some (.send p packet,v) →
        ∃ h, j < h ∧ h < d ∧ ∃ w, r.events.get? h = some (.receive p packet,w) := by
  obtain ⟨k,before,u,event,rank⟩ := receive_matches_ordinal run delivered
  exact ⟨k,before,u,event,ordinal_wire_residence run event rank,ordinal_sent_prefix run before rank⟩

/-- Delivery of a payload witnesses the earlier send by its channel ordinal.
Every genuinely earlier send on that channel has already been delivered. -/
theorem receive_has_ordered_send_prefix (run : r.IsExecution (network G))
    {d : Nat} {p : Port} {last : Packet} {t : Config Node Port}
    (delivered : r.events.get? d = some (.receive p last,t)) :
    ∃ k < d, ∃ u, r.events.get? k = some (.send p last,u) ∧
      ∀ j < k, ∀ packet v, r.events.get? j = some (.send p packet,v) →
        ∃ h < d, ∃ w, r.events.get? h = some (.receive p packet,w) := by
  obtain ⟨k,before,u,event,_,earlierDeliveries⟩ := receive_has_residence_and_ordered_prefix run delivered
  refine ⟨k,before,u,event,?_⟩
  intro j prior packet v sent
  obtain ⟨h,_,earlier,w,hit⟩ := earlierDeliveries j prior packet v sent
  exact ⟨h,earlier,w,hit⟩


/-- If a direction's first delivered Initiate was relayed, its earlier
same-direction Connect has already been physically delivered. -/
theorem first_received_initiate_has_relay_prefix (run : r.IsExecution (network G))
    {d : Nat} {e : Port} {l f : Nat} {m : Mode} {t : Config Node Port}
    (delivered : r.events.get? d = some (.receive e (.initiate l f m),t))
    (first : ∀ h < d, ∀ l' f' m' u,
      r.events.get? h ≠ some (.receive e (.initiate l' f' m'),u)) :
    ∃ k < d, ∃ v, r.events.get? k = some (.send e (.initiate l f m),v) ∧
      ∃ j < k, ∃ u p packet tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
        (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: tail ∧
        InitiateOrigin (G.incident (G.source e)) G.weight
          {r.stateAt j (.inl (G.source e)) with inbox := tail} p packet e l f m ∧
        (∀ l' f' m', packet = .initiate l' f' m' →
          ∃ h < d, ∃ level w, r.events.get? h = some (.receive e (.connect level),w)) := by
  obtain ⟨k,sentBefore,v,sent,ordered⟩ := receive_has_ordered_send_prefix run delivered
  have firstSent (j : Nat) (earlier : j < k) (l' f' : Nat) (m' : Mode) (u : Config Node Port)
      (other : r.events.get? j = some (.send e (.initiate l' f' m'),u)) : False := by
    obtain ⟨h,earlierReceive,w,received⟩ := ordered j earlier _ _ other
    exact first h earlierReceive l' f' m' w received
  obtain ⟨j,generationBefore,u,p,packet,tail,generated,head,origin,relay⟩ :=
    first_initiate_relay_has_connect run sent firstSent
  refine ⟨k,sentBefore,v,sent,j,generationBefore,u,p,packet,tail,generated,head,origin,?_⟩
  intro l' f' m' actual
  obtain ⟨h,prior,level,w,connected⟩ := relay l' f' m' actual
  obtain ⟨a,earlierReceive,b,received⟩ :=
    ordered h (prior.trans generationBefore) (.connect level) w connected
  exact ⟨a,earlierReceive,level,b,received⟩


private def onlyInitiate : Packet → Option Packet
  | .initiate l f m => some (.initiate l f m)
  | _ => none

private def localInitiate (p : Port) (entry : Port × Packet) : Option Packet :=
  if entry.1 = p then onlyInitiate entry.2 else none

private def serviceInitiate (i : Node) (p : Port) (s : State Port) :
    Action Node Port → Option Packet
  | .internal j () => if j = i then s.inbox.head?.bind (localInitiate p) else none
  | _ => none

private def servicedInitiates (p : Port) : Nat → List Packet
  | 0 => []
  | n+1 =>
    servicedInitiates p n ++ ((r.events.get? n).bind fun event =>
      serviceInitiate (G.source p) p (r.stateAt n (.inl (G.source p))) event.1).toList

private theorem dispatch_initiate_inbox_exact (ports : List Port) (w : Port → Nat)
    (s : State Port) (q : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s q (.initiate l f m)).inbox = s.inbox := by
  change (receiveInitiate ports w s q l f m).inbox = s.inbox
  unfold receiveInitiate
  dsimp only
  split <;> simp

private theorem dispatch_projected_inbox (ports : List Port) (w : Port → Nat)
    (s : State Port) (p q : Port) (packet : Packet) :
    (dispatch ports w s q packet).inbox.filterMap (localInitiate p) =
      s.inbox.filterMap (localInitiate p) := by
  cases packet with
  | initiate l f m => rw [dispatch_initiate_inbox_exact]
  | connect | test | accept | reject | report | changeRoot =>
    rcases dispatch_inbox_shape ports w s q _ with same | rotated
    · rw [same]
    · simp [rotated,localInitiate,onlyInitiate]

private theorem local_initiate_queue_step {s t : State Port} {a : Action Node Port} {p : Port}
    (step : localStep G (G.source p) s a t) :
    s.inbox.filterMap (localInitiate p) ++ ((incoming (G.reverse p) a).bind onlyInitiate).toList =
      (serviceInitiate (G.source p) p s a).toList ++ t.inbox.filterMap (localInitiate p) := by
  cases a with
  | respond _ x => exact x.elim
  | stop => obtain ⟨_,rfl⟩ := step; simp [incoming,serviceInitiate]
  | send => obtain ⟨_,_,_,_,rfl⟩ := step; simp [incoming,serviceInitiate]
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    simp only [incoming,serviceInitiate,Option.bind_none,Option.toList_none,List.append_nil,List.nil_append]
    unfold wakeInput
    split
    · rfl
    · rw [wake_inbox]
  | receive e packet =>
    obtain ⟨_,rfl⟩ := step
    have reversed : G.reverse e = p ↔ e = G.reverse p := by
      constructor
      · intro h
        rw [← h,G.reverse_reverse]
      · intro h
        rw [h,G.reverse_reverse]
    by_cases equal : e = G.reverse p <;>
      cases h : onlyInitiate packet <;>
      simp [List.filterMap_append,incoming,serviceInitiate,localInitiate,reversed,equal,h,G.reverse_reverse]
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    cases shape : s.inbox with
    | nil => exact (nonempty shape).elim
    | cons item tail =>
      obtain ⟨q,packet⟩ := item
      simp only [incoming,Option.bind_none,Option.toList_none,List.append_nil,serviceInitiate,
        shape,List.head?_cons,Option.bind_some,handle]
      rw [dispatch_projected_inbox]
      cases selected : localInitiate p (q,packet) <;> simp [selected]

private theorem initiate_queue_step {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) (p : Port) :
    (s (.inl (G.source p))).inbox.filterMap (localInitiate p) ++
      ((incoming (G.reverse p) a).bind onlyInitiate).toList =
    (serviceInitiate (G.source p) p (s (.inl (G.source p))) a).toList ++
      (t (.inl (G.source p))).inbox.filterMap (localInitiate p) := by
  have part : Participates (process G (G.source p)) (s (.inl (G.source p))) a
      (t (.inl (G.source p))) := step.2 (.inl (G.source p))
  unfold Participates at part
  split at part
  · rename_i absent
    rw [part]
    change PointToPoint.role G.toTopology (.inl (G.source p)) a = .absent at absent
    cases a with
    | internal j x =>
      cases x
      by_cases same : j = G.source p
      · subst j
        simp [PointToPoint.role,PointToPoint.control] at absent
      · simp [incoming,serviceInitiate,same]
    | receive e packet =>
      by_cases same : e = G.reverse p
      · subst e
        simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,G.target_reverse] at absent
      · simp [incoming,serviceInitiate,same]
    | invoke | respond | stop | send => simp [incoming,serviceInitiate]
  · exact local_initiate_queue_step part

private theorem initiate_inbox_balance (run : r.IsExecution (network G)) (p : Port) (n : Nat) :
    history r (fun a => (incoming (G.reverse p) a).bind onlyInitiate) n =
      servicedInitiates (G := G) (r := r) p n ++
      (r.stateAt n (.inl (G.source p))).inbox.filterMap (localInitiate p) := by
  induction n with
  | zero =>
    have initialized : r.start (.inl (G.source p)) = initial := run.1 (.inl (G.source p))
    simp [history,servicedInitiates,Path.stateAt,initialized,initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa [history,servicedInitiates,Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      simp only [history,servicedInitiates,Path.stateAt,event,Option.bind_some,ih,List.append_assoc]
      exact congrArg (servicedInitiates (G := G) (r := r) p n ++ ·)
        (initiate_queue_step (run.2 n a t event) p)


private theorem serviced_initiates_prefix (p : Port) {a b : Nat} (before : a ≤ b) :
    servicedInitiates (G := G) (r := r) p a <+: servicedInitiates (G := G) (r := r) p b := by
  induction before with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append ..)

private theorem initiate_service_matches_delivery (run : r.IsExecution (network G))
    {j p l f m u tail} (_event : r.events.get? j = some (.internal (G.source p) (),u))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (p,.initiate l f m) :: tail) :
    ∃ d < j, ∃ t, r.events.get? d = some (.receive (G.reverse p) (.initiate l f m),t) ∧
      (history r (fun a => (incoming (G.reverse p) a).bind onlyInitiate) d).length =
        (servicedInitiates (G := G) (r := r) p j).length := by
  let arrive : Action Node Port → Option Packet :=
    fun a => (incoming (G.reverse p) a).bind onlyInitiate
  let rank := (servicedInitiates (G := G) (r := r) p j).length
  have found : (history r arrive j)[rank]? = some (.initiate l f m) := by
    rw [show history r arrive j = _ from initiate_inbox_balance run p j,head]
    simp [rank,localInitiate,onlyInitiate]
  obtain ⟨d,prior,a,t,delivered,selected,number⟩ := history_occurrence arrive j found
  have action : a = .receive (G.reverse p) (.initiate l f m) := by
    cases a with
    | receive e packet =>
      dsimp [arrive,incoming] at selected
      split at selected
      · rename_i same
        subst e
        cases packet <;> simp_all [onlyInitiate]
      · simp at selected
    | invoke | respond | stop | send | internal => simp [arrive,incoming] at selected
  exact ⟨d,prior,t,action ▸ delivered,number⟩

/-- Two services of Initiate on one local port match physically ordered
receives and sends. Ordinals distinguish occurrences with identical payloads. -/
theorem ordered_initiate_services_have_ordered_sends (run : r.IsExecution (network G))
    {j j' p l l' f f' m m' u u' tail tail'} (before : j < j')
    (event : r.events.get? j = some (.internal (G.source p) (),u))
    (event' : r.events.get? j' = some (.internal (G.source p) (),u'))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (p,.initiate l f m) :: tail)
    (head' : (r.stateAt j' (.inl (G.source p))).inbox = (p,.initiate l' f' m') :: tail') :
    ∃ d < j, ∃ d' < j', d < d' ∧ ∃ t t',
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f m),t) ∧
      r.events.get? d' = some (.receive (G.reverse p) (.initiate l' f' m'),t') ∧
      ∃ k < d, ∃ k' < d', k < k' ∧ ∃ v v',
        r.events.get? k = some (.send (G.reverse p) (.initiate l f m),v) ∧
        r.events.get? k' = some (.send (G.reverse p) (.initiate l' f' m'),v') := by
  obtain ⟨d,prior,t,delivered,rank⟩ := initiate_service_matches_delivery run event head
  obtain ⟨d',prior',t',delivered',rank'⟩ := initiate_service_matches_delivery run event' head'
  have grown := (serviced_initiates_prefix (G := G) (r := r) p (show j+1 ≤ j' from before)).length_le
  simp [servicedInitiates,event,serviceInitiate,head,localInitiate,onlyInitiate] at grown
  have deliverOrder : d < d' := by
    by_contra! reversed
    have conflict := (history_prefix (r := r)
      (fun a => (incoming (G.reverse p) a).bind onlyInitiate) reversed).length_le
    rw [rank',rank] at conflict
    omega
  obtain ⟨k,pre,v,sent,sendRank⟩ := receive_matches_ordinal run delivered
  obtain ⟨k',pre',v',sent',sendRank'⟩ := receive_matches_ordinal run delivered'
  have receiveGrowth := (history_prefix (r := r) (incoming (G.reverse p))
    (show d+1 ≤ d' from deliverOrder)).length_le
  simp [history,delivered,incoming] at receiveGrowth
  have sendOrder : k < k' := by
    by_contra! reversed
    have conflict := (history_prefix (r := r) (outgoing (G.reverse p)) reversed).length_le
    rw [sendRank',sendRank] at conflict
    omega
  exact ⟨d,prior,d',prior',deliverOrder,t,t',delivered,delivered',k,pre,k',pre',sendOrder,v,v',sent,sent'⟩



/-- A send and a receipt paired by their ordinal on the physical FIFO.
The index counts all transmissions on the port, independent of payload. -/
def WireOccurrenceMatch (r : Path (Config Node Port) (Action Node Port))
    (p : Port) (sentAt deliveredAt : Nat) : Prop :=
  (history r (outgoing p) sentAt).length = (history r (incoming p) deliveredAt).length

omit [DecidableEq Node] in

private theorem projected_sent_eq_global_history (p : Port) (n : Nat) :
    PointToPoint.linkSent r p n = history r (outgoing p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have count : r.localCount (PointToPoint.fifo p) (n+1) =
        r.localCount (PointToPoint.fifo p) n +
          if (r.events.get? n).any (fun e => (PointToPoint.port p e.1).isSome) then 1 else 0 := by
      have signatureDecode (a : Action Node Port) :
          signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) a =
            (PointToPoint.port p a).isSome := by
        cases a <;> simp [signature,PointToPoint.fifo,LabeledFIFO.channel,PointToPoint.port]
        all_goals split <;> simp_all
      simp [Path.localCount,Word.rank,signatureDecode]
    cases event : r.events.get? n with
    | none =>
      simp [event] at count
      simpa only [PointToPoint.linkSent,count,history,event,Option.bind_none,
        Option.toList_none,List.append_nil] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      cases decoded : PointToPoint.port p a with
      | none =>
        have noSend : outgoing p a = none := by
          cases a <;> simp_all [PointToPoint.port,outgoing]
        simp [event,decoded] at count
        simpa only [PointToPoint.linkSent,count,history,event,Option.bind_some,noSend,
          Option.toList_none,List.append_nil] using ih
      | some portPacket =>
        obtain ⟨port,m⟩ := portPacket
        simp [event,decoded] at count
        have present : signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) a = true := by
          cases a <;> simp_all [signature,PointToPoint.fifo,LabeledFIFO.channel,PointToPoint.port]
          all_goals split <;> simp_all
        have localEvent : (PointToPoint.linkPath r p).events.get?
            (r.localCount (PointToPoint.fifo p) n) = some (a,t (.inr p)) :=
          (r.project_event_iff (PointToPoint.fifo p) (fun s => s (.inr p)) ..).2
            ⟨n,t,event,present,rfl,rfl⟩
        have portEvent : (LabeledFIFO.portPath (PointToPoint.port p) (PointToPoint.linkPath r p)).events.get?
            (r.localCount (PointToPoint.fifo p) n) = some ((port,m),t (.inr p)) := by
          simp [LabeledFIFO.portPath,localEvent,Option.map,decoded]
          rfl
        have sendShape : outgoing p a = if port = .send then some m else none := by
          cases a <;> simp_all [PointToPoint.port,outgoing]
          aesop
        cases port <;> simp [PointToPoint.linkSent,count,ReliableFIFO.sent,portEvent,
          history,event,sendShape,← ih,PointToPoint.linkSent]

/-- The exact ordinal match retains its occurrence on the wire until
its physical receipt, starting immediately after transmission. -/
theorem wire_occurrence_residence (run : r.IsExecution (network G))
    {j d p m u} (sent : r.events.get? j = some (.send p m,u))
    (matched : WireOccurrenceMatch r p j d) :
    ∀ k, j < k → k ≤ d → m ∈ wirePackets (r.stateAt k) p :=
  ordinal_wire_residence run sent matched


/-- Global FIFO wire matching agrees with the projected link ordinals
produced by the physical delivery theorem. -/
theorem wire_match_of_link_ordinals (run : r.IsExecution (network G))
    {p a d} (ordinal : (PointToPoint.linkReceived r p d).length =
      (PointToPoint.linkSent r p a).length) : WireOccurrenceMatch r p a d := by
  have projected := congrArg List.length (PointToPoint.link_queue_balance (endpoints G) r p run d)
  have global := congrArg List.length (histories_balance run p d)
  rw [projected_sent_eq_global_history] at projected ordinal
  change (history r (outgoing p) a).length = (history r (incoming p) d).length
  change (PointToPoint.linkReceived r p d ++ (wirePackets (r.stateAt d) p)).length = _ at projected
  rw [List.length_append] at projected
  simp only [List.length_append] at global
  omega

/-- A real delivery identifies the physical send with the matching
FIFO ordinal, even when identical payloads are sent repeatedly. -/
theorem receive_has_wire_occurrence (run : r.IsExecution (network G))
    {d p m t} (received : r.events.get? d = some (.receive p m,t)) :
    ∃ a < d, ∃ u, r.events.get? a = some (.send p m,u) ∧ WireOccurrenceMatch r p a d :=
  receive_matches_ordinal run received

omit [DecidableEq Node] in
/-- Distinct deliveries on a wire cannot claim the same ordinal send. -/
theorem wire_occurrence_send_ne_of_receive_lt
    {r : Path (Config Node Port) (Action Node Port)}
    {p a a' d d' m t} (earlier : d < d')
    (received : r.events.get? d = some (.receive p m,t))
    (first : WireOccurrenceMatch r p a d) (second : WireOccurrenceMatch r p a' d') :
    a ≠ a' := by
  have grown := (history_prefix (r := r) (incoming p) (show d+1 ≤ d' from earlier)).length_le
  have strict : (history r (incoming p) d).length < (history r (incoming p) d').length := by
    simp [history,received,incoming] at grown
    omega
  intro same
  subst a'
  exact (Nat.ne_of_lt strict) (first.symm.trans second)


omit [DecidableEq Node] in
/-- Exact send witnesses for strictly ordered receipts are strictly ordered
on their common physical FIFO wire. -/
theorem wire_occurrence_send_lt_of_receive_lt
    {r : Path (Config Node Port) (Action Node Port)}
    {p a a' d d' m t} (earlier : d < d')
    (received : r.events.get? d = some (.receive p m,t))
    (first : WireOccurrenceMatch r p a d) (second : WireOccurrenceMatch r p a' d') :
    a < a' := by
  have grown := (history_prefix (r := r) (incoming p) (show d+1 ≤ d' from earlier)).length_le
  simp [history,received,incoming] at grown
  by_contra! reversed
  have conflict := (history_prefix (r := r) (outgoing p) reversed).length_le
  change (history r (outgoing p) a).length = _ at first
  change (history r (outgoing p) a').length = _ at second
  rw [second, first] at conflict
  omega


omit [DecidableEq Node] in
/-- For a fixed receipt ordinal, two actual sends matched to it have
the same physical event index. -/
theorem wire_occurrence_send_unique
    {r : Path (Config Node Port) (Action Node Port)}
    {p a a' d m m' t t'}
    (sent : r.events.get? a = some (.send p m,t))
    (sent' : r.events.get? a' = some (.send p m',t'))
    (first : WireOccurrenceMatch r p a d) (second : WireOccurrenceMatch r p a' d) :
    a = a' := by
  have ordered {j k} {q u} (older : j < k)
      (event : r.events.get? j = some (.send p q,u)) :
      (history r (outgoing p) j).length < (history r (outgoing p) k).length := by
    have grown := (history_prefix (r := r) (outgoing p) (show j+1 ≤ k from older)).length_le
    simp [history,event,outgoing] at grown
    omega
  have equal := first.trans second.symm
  rcases lt_trichotomy a a' with prior | same | later
  · exact ((ordered prior sent).ne equal).elim
  · exact same
  · exact ((ordered later sent').ne equal.symm).elim



/-- Before the receipt matched to a wire send, every strictly earlier
send on that wire has its own earlier receipt with the same ordinal. -/
theorem wire_occurrence_earlier_sends_matched (run : r.IsExecution (network G))
    {a d p} (before : a < d) (matched : WireOccurrenceMatch r p a d)
    {j packet t} (earlier : j < a) (sent : r.events.get? j = some (.send p packet,t)) :
    ∃ k, j < k ∧ k < d ∧ ∃ u, r.events.get? k = some (.receive p packet,u) ∧
      WireOccurrenceMatch r p j k :=
  ordinal_sent_prefix_exact run before matched j earlier packet t sent

/-- Before the receipt matched to a wire send, every strictly earlier
send on that wire has already been delivered. -/
theorem wire_occurrence_earlier_sends_delivered (run : r.IsExecution (network G))
    {a d p} (before : a < d) (matched : WireOccurrenceMatch r p a d)
    {j packet t} (earlier : j < a) (sent : r.events.get? j = some (.send p packet,t)) :
    ∃ k, j < k ∧ k < d ∧ ∃ u, r.events.get? k = some (.receive p packet,u) :=
  ordinal_sent_prefix run before matched j earlier packet t sent

omit [DecidableEq Node] in
/-- The FIFO ordinals also preserve strict order from sends to
their matched physical receives. -/
theorem wire_occurrence_receive_lt_of_send_lt
    {r : Path (Config Node Port) (Action Node Port)} {p a a' d d' m t}
    (earlier : a < a')
    (firstSend : r.events.get? a = some (.send p m,t))
    (first : WireOccurrenceMatch r p a d) (second : WireOccurrenceMatch r p a' d') :
    d < d' := by
  have grown := (history_prefix (r := r) (outgoing p) (show a+1 ≤ a' from earlier)).length_le
  simp [history,firstSend,outgoing] at grown
  by_contra! reversed
  have conflict := (history_prefix (r := r) (incoming p) reversed).length_le
  change (history r (outgoing p) a).length = _ at first
  change (history r (outgoing p) a').length = _ at second
  rw [← first, ← second] at conflict
  omega

/-- Arbitrarily late physical receipts on a wire guarantee an exact
ordinal-matched receipt for each earlier physical send on that wire. -/
theorem wire_occurrence_from_unbounded_receipts
    (run : r.IsExecution (network G)) {p a m t}
    (sent : r.events.get? a = some (.send p m,t))
    (ongoing : ∀ b, ∃ d ≥ b, ∃ m u, r.events.get? d = some (.receive p m,u)) :
    ∃ d > a, ∃ u, r.events.get? d = some (.receive p m,u) ∧ WireOccurrenceMatch r p a d := by
  have arbitrarilyMany (n : Nat) : ∃ d, n ≤ (history r (incoming p) d).length := by
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨j,bound⟩ := ih
      obtain ⟨d,later,v,u,event⟩ := ongoing j
      have grows := (history_prefix (r := r) (incoming p) later).length_le
      refine ⟨d+1,?_⟩
      simp [history,event,incoming]
      omega
  obtain ⟨j,rankBound⟩ := arbitrarilyMany ((history r (outgoing p) a).length+1)
  obtain ⟨d,after,m',u,received⟩ := ongoing j
  obtain ⟨b,before,v,matchSend,matchOrdinal⟩ := receive_has_wire_occurrence run received
  have grows := (history_prefix (r := r) (incoming p) after).length_le
  have earlier : a < b := by
    by_contra! rev
    have contrary := (history_prefix (r := r) (outgoing p) rev).length_le
    change (history r (outgoing p) b).length = _ at matchOrdinal
    omega
  obtain ⟨h,lower,upper,w,delivery,ordinal⟩ := ordinal_sent_prefix_exact run before matchOrdinal
    a earlier m t sent
  exact ⟨h,lower,w,delivery,ordinal⟩



/-- At a boundary after a send, the same FIFO ordinal is present on
the wire or has already been physically delivered. -/
theorem sent_wire_ordinal_pending_or_delivered (run : r.IsExecution (network G))
    {a n p m t} (sent : r.events.get? a = some (.send p m,t)) (before : a < n) :
    m ∈ wirePackets (r.stateAt n) p ∨
      ∃ d, a < d ∧ d < n ∧ ∃ u, r.events.get? d = some (.receive p m,u) ∧
        WireOccurrenceMatch r p a d := by
  let rank := (history r (outgoing p) a).length
  have found : (history r (outgoing p) n)[rank]? = some m := earlier_send_has_ordinal sent before
  rw [histories_balance run p n] at found
  by_cases delivered : rank < (history r (incoming p) n).length
  · rw [List.getElem?_append_left delivered] at found
    obtain ⟨d,dn,action,u,event,kind,ordinal⟩ := history_occurrence (incoming p) n found
    have shape : action = .receive p m := by
      cases action <;> simp_all [incoming]
    subst action
    have matched : WireOccurrenceMatch r p a d := ordinal.symm
    obtain ⟨a',earlier,t',send',matched'⟩ := receive_has_wire_occurrence run event
    have same := wire_occurrence_send_unique sent send' matched matched'
    exact Or.inr ⟨d,same ▸ earlier,dn,u,event,matched⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt delivered)] at found
    exact Or.inl (List.mem_of_getElem? found)

/-- Every packet currently on a wire has a physical send on that wire
strictly before the observed boundary. -/
theorem wire_packet_has_prior_send (run : r.IsExecution (network G))
    {n p m} (present : m ∈ wirePackets (r.stateAt n) p) :
    ∃ a < n, ∃ t, r.events.get? a = some (.send p m,t) := by
  obtain ⟨k,atIndex⟩ := List.mem_iff_getElem?.mp present
  let offset := (history r (incoming p) n).length
  have found : (history r (outgoing p) n)[offset + k]? = some m := by
    rw [histories_balance run p n,List.getElem?_append_right (Nat.le_add_right offset k)]
    simpa only [offset,Nat.add_sub_cancel_left] using atIndex
  obtain ⟨a,an,action,t,event,kind,_⟩ := history_occurrence (outgoing p) n found
  have shape : action = .send p m := by
    cases action <;> simp_all [outgoing]
  exact ⟨a,an,t,shape ▸ event⟩

/-- The send ordinal of a packet still in the FIFO is strictly after the
send ordinal of an occurrence already received on the same wire. -/
theorem pending_wire_packet_has_exact_residence_after_delivered
    (run : r.IsExecution (network G))
    {p a d n m t packet} (matched : WireOccurrenceMatch r p a d)
    (delivered : r.events.get? d = some (.receive p m, t)) (before : d < n)
    (pending : packet ∈ wirePackets (r.stateAt n) p) :
    ∃ b, a < b ∧ b < n ∧ ∃ u, r.events.get? b = some (.send p packet, u) ∧
      ∀ k, b < k → k ≤ n → packet ∈ wirePackets (r.stateAt k) p := by
  obtain ⟨k, atIndex⟩ := List.mem_iff_getElem?.mp pending
  let offset := (history r (incoming p) n).length
  have found : (history r (outgoing p) n)[offset + k]? = some packet := by
    rw [histories_balance run p n, List.getElem?_append_right (Nat.le_add_right offset k)]
    simpa only [offset, Nat.add_sub_cancel_left] using atIndex
  obtain ⟨b, bn, action, u, event, kind, index⟩ := history_occurrence (outgoing p) n found
  have shape : action = .send p packet := by
    cases action <;> simp_all [outgoing]
  have grew := (history_prefix (r := r) (incoming p) (show d+1 ≤ n from before)).length_le
  simp [history, delivered, incoming] at grew
  have afterOrdinal : (history r (outgoing p) a).length < offset + k := by
    change (history r (outgoing p) a).length = (history r (incoming p) d).length at matched
    dsimp only [offset]
    omega
  have earlier : a < b := by
    by_contra! reversed
    have monotone := (history_prefix (r := r) (outgoing p) reversed).length_le
    omega
  have sent : r.events.get? b = some (.send p packet, u) := shape ▸ event
  refine ⟨b, earlier, bn, u, sent, ?_⟩
  intro h bh hn
  have ordinal := earlier_send_has_ordinal sent bh
  have oldReceipts := (history_prefix (r := r) (incoming p) hn).length_le
  have onWire : (history r (incoming p) h).length ≤ (history r (outgoing p) b).length := by
    rw [index]
    exact oldReceipts.trans (Nat.le_add_right offset k)
  rw [histories_balance run p h, List.getElem?_append_right onWire] at ordinal
  exact List.mem_of_getElem? ordinal


/-- The send ordinal of a packet still in the FIFO is strictly after the
send ordinal of an occurrence already received on the same wire. -/
theorem pending_wire_packet_sent_after_delivered
    (run : r.IsExecution (network G))
    {p a d n m t packet} (matched : WireOccurrenceMatch r p a d)
    (delivered : r.events.get? d = some (.receive p m, t)) (before : d < n)
    (pending : packet ∈ wirePackets (r.stateAt n) p) :
    ∃ b, a < b ∧ b < n ∧ ∃ u, r.events.get? b = some (.send p packet, u) := by
  obtain ⟨b, ab, bn, u, sent, _⟩ :=
    pending_wire_packet_has_exact_residence_after_delivered run matched delivered before pending
  exact ⟨b, ab, bn, u, sent⟩


end DistributedAlgorithms.GHS.Protocol

