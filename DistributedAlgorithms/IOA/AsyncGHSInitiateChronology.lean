import DistributedAlgorithms.IOA.AsyncGHSConnectCompletion
import DistributedAlgorithms.IOA.AsyncGHSCoreOrigin
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem outbox_empty_at_service (run : r.IsExecution (network G)) {n i t}
    (event : r.events.get? n = some (.internal i (),t)) :
    (r.stateAt n (.inl i)).outbox = [] := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 n _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  exact move.2.2.2.2.1

/-- For two sends on one port with ordered sender levels and decreasing
payload levels, the first payload comes from a successor announcement and
the second from a relay staged after the first physical send. Both sends
occur at the same local level. -/
theorem decreasing_wire_initiate_comes_from_announcement_then_relay
    (run : r.IsExecution (network G)) {n n' e l l' f f' m m' t t'}
    (sent : r.events.get? n = some (.send e (.initiate l f m),t))
    (sent' : r.events.get? n' = some (.send e (.initiate l' f' m'),t'))
    (before : n < n')
    (levels : (r.stateAt n (.inl (G.source e))).level ≤
      (r.stateAt n' (.inl (G.source e))).level)
    (decreases : l' < l) :
    (r.stateAt n (.inl (G.source e))).level = (r.stateAt n' (.inl (G.source e))).level ∧
    (∃ j < n, ∃ u k tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e,.connect k) :: tail ∧
      let woken := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}
      woken.level ≤ k ∧ woken.status e ≠ .basic ∧ f = G.weight e ∧ m = .searching) ∧
    (∃ j, n < j ∧ j < n' ∧ ∃ u p tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      p ≠ e ∧ (r.stateAt j (.inl (G.source e))).inbox = (p,.initiate l' f' m') :: tail ∧
      ∃ k < j, ∃ v, r.events.get? k = some (.send (G.reverse p) (.initiate l' f' m'),v)) := by
  have firstLevel := sent_initiate_has_sender_level_or_successor run sent
  have secondLevel := sent_initiate_has_sender_level_or_successor run sent'
  dsimp only at firstLevel secondLevel
  have same : (r.stateAt n (.inl (G.source e))).level =
      (r.stateAt n' (.inl (G.source e))).level := by omega
  have firstSuccessor : l = (r.stateAt n (.inl (G.source e))).level + 1 := by omega
  have secondExact : l' = (r.stateAt n' (.inl (G.source e))).level := by omega
  have first := sent_initiate_handler_cases run sent
  have second := sent_initiate_handler_cases run sent'
  dsimp only at first second
  obtain ⟨j,hj,u,event,window,firstCause⟩ := first
  obtain ⟨j',hj',u',event',window',secondCause⟩ := second
  rcases firstCause with ⟨exactLevel,_⟩ | ⟨k,tail,inbox,completed,kind⟩
  · omega
  rcases kind with ⟨_,exactLevel⟩ | ⟨ready,_,core,mode⟩
  · omega
  have marked : (wake (G.incident (G.source e)) G.weight
      {r.stateAt j (.inl (G.source e)) with inbox := tail}).status e ≠ .basic :=
    completed.resolve_left (Nat.not_lt_of_ge ready)
  refine ⟨same,⟨j,hj,u,k,tail,event,inbox,ready,marked,core,mode⟩,?_⟩
  rcases secondCause with ⟨_,p,tail',different,inbox'⟩ | ⟨k',tail',inbox',completed',kind'⟩
  · obtain ⟨_,delivered,earlier,v,received⟩ := inbox_packet_has_receive run j'
      (inbox' ▸ List.mem_cons_self ..)
    obtain ⟨sentAt,prior,afterSend,inputSent,_⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
    refine ⟨j',?_,hj',u',p,tail',event',different,inbox',sentAt,prior.trans earlier,afterSend,inputSent⟩
    have distinct : j ≠ j' := by
      intro sameIndex
      subst j'
      have impossible := congrArg Prod.snd (List.cons.inj (inbox.symm.trans inbox')).1
      cases impossible
    have ordered : j < j' := by
      by_contra! reversed
      have queued := window' j (lt_of_le_of_ne reversed distinct.symm) (Nat.le_of_lt (hj.trans before))
      rw [outbox_empty_at_service run event] at queued
      exact List.not_mem_nil queued
    by_contra! early
    have queued := window j' ordered early
    rw [outbox_empty_at_service run event'] at queued
    exact List.not_mem_nil queued
  rcases kind' with ⟨lower,_⟩ | ⟨_,successor,_,_⟩
  · have sameHandler := completed_connect_index_unique run event inbox completed event' inbox' completed'
    subst j'
    obtain ⟨sameEntry,sameTail⟩ := List.cons.inj (inbox.symm.trans inbox')
    have samePacket := congrArg Prod.snd sameEntry
    have sameInput := Packet.connect.inj samePacket
    subst tail'
    subst k'
    exact (Nat.not_lt_of_ge ready lower).elim
  · omega


/-- Before the first local level drop, a pair of same-port Initiate services
with decreasing payloads require a searching announcement followed by a
relay that reinstalls its sender's current level. The previous installed
core and parent have an earlier actual Initiate witness. -/
theorem same_port_initiate_drop_has_prior_announcement (run : r.IsExecution (network G))
    {j j' p l l' f f' m m' u u' tail tail'} (before : j < j')
    (event : r.events.get? j = some (.internal (G.source p) (),u))
    (event' : r.events.get? j' = some (.internal (G.source p) (),u'))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (p,.initiate l f m) :: tail)
    (head' : (r.stateAt j' (.inl (G.source p))).inbox = (p,.initiate l' f' m') :: tail')
    (noPriorDrop : ∀ h < j', ∀ i : Node,
      (r.stateAt h (.inl i)).level ≤ (r.stateAt (h+1) (.inl i)).level)
    (lower : l' < l) :
    f = G.weight (G.reverse p) ∧ m = .searching ∧
    ∃ n n' stage, n < stage ∧ stage < n' ∧ n' < j' ∧
      ∃ v v' w q rest, q ≠ G.reverse p ∧
        r.events.get? n = some (.send (G.reverse p) (.initiate l f m),v) ∧
        r.events.get? n' = some (.send (G.reverse p) (.initiate l' f' m'),v') ∧
        r.events.get? stage = some (.internal (G.target p) (),w) ∧
        (r.stateAt stage (.inl (G.target p))).inbox = (q,.initiate l' f' m') :: rest ∧
        (r.stateAt stage (.inl (G.target p))).level = l' ∧
        (w (.inl (G.target p))).level = l' ∧
        (w (.inl (G.target p))).parent = some q ∧
        ∃ prev < stage, ∃ z oldPort oldCore oldMode oldTail,
          r.events.get? prev = some (.internal (G.target p) (),z) ∧
          (r.stateAt prev (.inl (G.target p))).inbox = (oldPort,.initiate l' oldCore oldMode) :: oldTail ∧
          (r.stateAt stage (.inl (G.target p))).core = some oldCore ∧
          (r.stateAt stage (.inl (G.target p))).parent = some oldPort := by
  obtain ⟨d,_,d',deliveredBefore,_,_,_,_,_,n,_,n',sendBefore,sendOrder,v,v',sent,sent'⟩ :=
    ordered_initiate_services_have_ordered_sends run before event event' head head'
  have n'Before := sendBefore.trans deliveredBefore
  have orderedLevels {a b : Nat} (ordered : a ≤ b) : b ≤ j' → ∀ i : Node,
      (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
    induction ordered with
    | refl => exact fun _ _ => le_rfl
    | @step h _ ih =>
      intro limit i
      exact (ih (Nat.le_of_succ_le limit) i).trans
        (noPriorDrop h (Nat.lt_of_succ_le limit) i)
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,core,mode⟩,
    stage,afterAnnouncement,beforeRelay,w,q,rest,handler,different,front,_⟩ :=
    decreasing_wire_initiate_comes_from_announcement_then_relay run sent sent' sendOrder
      (orderedLevels sendOrder.le n'Before.le _) lower
  have eventAtStage : r.events.get? stage = some (.internal (G.target p) (),w) := by
    simpa only [G.source_reverse] using handler
  have stageHead : (r.stateAt stage (.inl (G.target p))).inbox =
      (q,.initiate l' f' m') :: rest := by
    rw [← G.source_reverse p]
    exact front
  have result := service_head_effect run.2 eventAtStage stageHead
  have installed : (w (.inl (G.target p))).level = l' := (congrArg State.level result).trans
    (dispatch_initiate_sets_level _ _ _ _ _ _ _)
  have installedParent : (w (.inl (G.target p))).parent = some q :=
    (congrArg State.parent result).trans (dispatch_initiate_sets_parent _ _ _ _ _ _ _)
  have earlierLevel := sent_initiate_has_sender_level_or_successor run sent
  have laterLevel := sent_initiate_has_sender_level_or_successor run sent'
  dsimp only at earlierLevel laterLevel
  rw [G.source_reverse] at earlierLevel laterLevel
  have exactLevelBeforeSend : (r.stateAt n (.inl (G.target p))).level = l' := by
    have order := orderedLevels sendOrder.le n'Before.le (G.target p)
    omega
  have afterLower := orderedLevels afterAnnouncement.le (beforeRelay.trans n'Before).le (G.target p)
  have afterStage : r.stateAt (stage+1) = w := by simp only [Path.stateAt,eventAtStage]
  have afterUpper := noPriorDrop stage (beforeRelay.trans n'Before) (G.target p)
  rw [afterStage,installed] at afterUpper
  have unchanged : (r.stateAt stage (.inl (G.target p))).level = l' := by omega
  have positive := (sent_initiate_has_seed run sent').positive_level_and_edge.1
  have named : ∃ name, (r.stateAt stage (.inl (G.target p))).core = some name := by
    cases eq : (r.stateAt stage (.inl (G.target p))).core with
    | some name => exact ⟨name,rfl⟩
    | none =>
      have zero := coreless_level_invariant.stateAt run stage (G.target p) eq
      omega
  obtain ⟨oldCore,oldName⟩ := named
  obtain ⟨prev,earlier,z,oldPort,oldMode,oldTail,oldEvent,oldHead,oldParent⟩ :=
    stored_core_parent_has_initiate run stage oldName
  rw [unchanged] at oldHead
  exact ⟨core,mode,n,n',stage,afterAnnouncement,beforeRelay,n'Before,
    v,v',w,q,rest,different,sent,sent',eventAtStage,stageHead,unchanged,installed,installedParent,
    prev,earlier,z,oldPort,oldCore,oldMode,oldTail,oldEvent,oldHead,oldName,oldParent⟩


end DistributedAlgorithms.GHS.Protocol

