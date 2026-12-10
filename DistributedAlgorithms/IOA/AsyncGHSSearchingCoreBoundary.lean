import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder
import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchingBoundary

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- For a fixed tag, the core edge can support at most one below-level
sender of a completed hop. All other below-level vertices are isolated. -/
theorem completed_tag_has_at_most_one_nonisolated_lower_vertex
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k l f : Nat}
    (noDrop : ∀ a < k, ∀ v : Node,
      (r.stateAt a (.inl v)).level ≤ (r.stateAt (a+1) (.inl v)).level)
    {i j u v : Node} (iBelow : (r.stateAt k (.inl i)).level < l)
    (jBelow : (r.stateAt k (.inl j)).level < l)
    (first : CompletedInitiateHop W.toLinks r k l f i u)
    (second : CompletedInitiateHop W.toLinks r k l f j v) : i = j := by
  have core {x y : Node} (below : (r.stateAt k (.inl x)).level < l)
      (hop : CompletedInitiateHop W.toLinks r k l f x y) :
      s(x,y) ∈ W.graph.edgeSet ∧ W.edgeWeight s(x,y) = f := by
    obtain ⟨mode,p,owner,target,a,d,b,early,middle,late,t,_,_,_,sent,_,_,_⟩ := hop
    have same := sent_initiate_from_lower_prefix_is_core_announcement run
      (early.trans (middle.trans late)) sent (owner.symm ▸ below)
      (fun n before => owner.symm ▸ noDrop n before x)
    refine ⟨(W.adjacent_iff ..).mpr ⟨p,owner,target⟩,?_⟩
    rw [← owner,← target,← W.correct_weight,← same.2.1]
  obtain ⟨firstEdge,firstCore⟩ := core iBelow first
  obtain ⟨secondEdge,secondCore⟩ := core jBelow second
  have same := distinct firstEdge secondEdge (firstCore.trans secondCore.symm)
  rcases Sym2.eq_iff.mp same with ⟨direct,_⟩ | ⟨swap,_⟩
  · exact direct
  · have high := completed_initiate_target_reaches_level run second (fun a earlier => noDrop a earlier v)
    rw [← swap] at high
    exact (Nat.not_lt_of_ge high iBelow).elim

/-- The actual remote Connect and the later completion of the searching
announcement it triggered, including the remote level interval. -/
structure ReciprocalCoreCompletion (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (stage send observation level core remote : Nat) where
  connectSend : Nat
  connectBeforeStage : connectSend < stage
  stageBeforeSend : stage < send
  afterConnect : Config Node Port
  connectEvent : r.events.get? connectSend = some (.send (G.reverse e) (.connect remote),afterConnect)
  connectLevel : (r.stateAt connectSend (.inl (G.target e))).level = remote
  connectBranch : HasBranch (r.stateAt connectSend) (G.target e) (G.reverse e)
  delivery : Nat
  service : Nat
  sendBeforeDelivery : send < delivery
  deliveryBeforeService : delivery < service
  serviceBeforeObservation : service < observation
  afterDelivery : Config Node Port
  afterService : Config Node Port
  tail : List (Port × Packet)
  deliveryEvent : r.events.get? delivery = some (.receive e (.initiate level core .searching),afterDelivery)
  serviceEvent : r.events.get? service = some (.internal (G.target e) (),afterService)
  head : (r.stateAt service (.inl (G.target e))).inbox = (G.reverse e,.initiate level core .searching) :: tail
  levelWindow : ∀ n, connectSend ≤ n → n ≤ service+1 →
    remote ≤ (r.stateAt n (.inl (G.target e))).level ∧
      (r.stateAt n (.inl (G.target e))).level ≤ level
  remoteBound : level ≤ remote+1
  earlierInstallation : remote = level →
    ∃ n < connectSend, ∃ u p seed mode rest,
      r.events.get? n = some (.internal (G.target e) (),u) ∧
      (r.stateAt n (.inl (G.target e))).inbox = (p,.initiate level seed mode) :: rest

omit [DecidableEq Node] [DecidableEq Port] in
/-- In the higher reciprocal case there was an earlier installation,
and the remote level stays constant all the way to the completed reply. -/
theorem ReciprocalCoreCompletion.level_cases {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)} {e b a h l f remote}
    (reply : ReciprocalCoreCompletion G r e b a h l f remote) :
    remote+1 = l ∨
      (remote = l ∧
        (∀ n, reply.connectSend ≤ n → n ≤ reply.service+1 →
          (r.stateAt n (.inl (G.target e))).level = l) ∧
        ∃ n < reply.connectSend, ∃ t port seed mode rest,
          r.events.get? n = some (.internal (G.target e) (),t) ∧
          (r.stateAt n (.inl (G.target e))).inbox = (port,.initiate l seed mode) :: rest) := by
  have cBeforeReply : reply.connectSend ≤ reply.service+1 :=
    (reply.connectBeforeStage.trans (reply.stageBeforeSend.trans
      (reply.sendBeforeDelivery.trans reply.deliveryBeforeService))).le.trans (Nat.le_succ _)
  have upper := (reply.levelWindow reply.connectSend le_rfl cBeforeReply).2
  rw [reply.connectLevel] at upper
  by_cases same : remote = l
  · right
    refine ⟨same,?_,reply.earlierInstallation same⟩
    intro n start finish
    obtain ⟨lower,upper⟩ := reply.levelWindow n start finish
    rw [same] at lower
    exact Nat.le_antisymm upper lower
  · exact Or.inl (by have := reply.remoteBound; omega)

/-- If a still-lower node is already connected to a reached node in the
completed history of a tag, its attachment goes through an actual local
Connect service that staged a core announcement on the tag's named edge. -/
theorem connected_lower_vertex_has_earlier_core_service
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k l f : Nat}
    (noDrop : ∀ a < k, ∀ v : Node,
      (r.stateAt a (.inl v)).level ≤ (r.stateAt (a+1) (.inl v)).level)
    {i x : Node} (below : (r.stateAt k (.inl i)).level < l)
    (reached : l ≤ (r.stateAt k (.inl x)).level)
    (connected : Relation.EqvGen (CompletedInitiateHop W.toLinks r k l f) x i) :
    l = (r.stateAt k (.inl i)).level + 1 ∧
      ∃ e, W.source e = i ∧ W.weight e = f ∧
      ∃ j a, j < a ∧ a < k ∧ ∃ u t remote rest,
        r.events.get? j = some (.internal i (),u) ∧
        (r.stateAt j (.inl i)).inbox = (e,.connect remote) :: rest ∧
        r.events.get? a = some (.send e (.initiate l f .searching),t) ∧
        CoreAnnouncementAt W.toLinks r e j l ∧
        l = (r.stateAt a (.inl i)).level + 1 ∧
        (∀ z, j < z → z ≤ a →
          (e,Packet.initiate l f .searching) ∈ (r.stateAt z (.inl i)).outbox) ∧
        Nonempty (ReciprocalCoreCompletion W.toLinks r e j a k l f remote) := by
  obtain ⟨q,hop,_,_⟩ := connected_lower_vertex_attaches_to_reached_neighbor
    W run distinct noDrop below reached connected
  obtain ⟨mode,e,owner,target,a,d,b,early,middle,late,t,vEnd,uEnd,endTail,sent,receiveEnd,serviceEnd,headEnd⟩ := hop
  have before := early.trans (middle.trans late)
  obtain ⟨searching,edgeWeight,nextLevel⟩ := sent_initiate_from_lower_prefix_is_core_announcement
    run before sent (owner.symm ▸ below) (fun n earlier => owner.symm ▸ noDrop n earlier i)
  subst mode
  have sendBelow : (r.stateAt a (.inl (W.source e))).level < l := by
    have ordered : ∀ n, a ≤ n → n ≤ k →
        (r.stateAt a (.inl i)).level ≤ (r.stateAt n (.inl i)).level := by
      intro n forward
      induction forward with
      | refl => exact fun _ => le_rfl
      | @step n _ ih =>
        intro finish
        exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish) i)
    rw [owner]
    exact (ordered k before.le le_rfl).trans_lt below
  obtain ⟨j,stageBefore,u,event,window,kind⟩ := sent_initiate_handler_cases run sent
  rcases kind with ⟨level,_⟩ | ⟨remote,rest,head,complete,kind⟩
  · exact (Nat.ne_of_lt sendBelow level.symm).elim
  · rcases kind with ⟨_,level⟩ | ⟨ready,atSend,_,_⟩
    · exact (Nat.ne_of_lt sendBelow level.symm).elim
    · rw [owner] at event head window atSend
      obtain ⟨_,c,beforeConnect,z,connect,tag,branch⟩ := inbox_connect_has_level_witness run
        (head ▸ List.mem_cons_self ..)
      have cBeforeEnd : c < b+1 :=
        beforeConnect.trans (stageBefore.trans (early.trans (middle.trans (Nat.lt_succ_self b))))
      have finalLevel : (uEnd (.inl q)).level = l := by
        rw [service_head_effect run.2 serviceEnd headEnd]
        exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have endState : r.stateAt (b+1) = uEnd := by simp only [Path.stateAt,serviceEnd]
      have levels {first : Nat} : ∀ n, first ≤ n → n ≤ k →
          (r.stateAt first (.inl q)).level ≤ (r.stateAt n (.inl q)).level := by
        intro n forward
        induction forward with
        | refl => exact fun _ => le_rfl
        | @step n _ ih =>
          intro stop
          exact (ih (Nat.le_of_succ_le stop)).trans (noDrop n (Nat.lt_of_succ_le stop) q)
      have tag' := tag
      change (r.stateAt c (.inl (W.target e))).level = remote at tag'
      rw [target] at tag' branch
      have interval (n : Nat) (start : c ≤ n) (finish : n ≤ b+1) :
          remote ≤ (r.stateAt n (.inl q)).level ∧ (r.stateAt n (.inl q)).level ≤ l := by
        have right := levels (b+1) finish late
        rw [endState,finalLevel] at right
        exact ⟨tag'.symm.trans_le (levels n start (finish.trans late)),right⟩
      have wakeLevel : (wake (W.incident i) W.weight
          {r.stateAt j (.inl i) with inbox := rest}).level = (r.stateAt j (.inl i)).level :=
        wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run j i
          (sleeping_core_invariant.stateAt run j i asleep))
      change (wake (W.incident (W.source e)) W.weight
        {r.stateAt j (.inl (W.source e)) with inbox := rest}).level ≤ remote at ready
      change CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt j (.inl (W.source e)) with inbox := rest} e remote at complete
      rw [owner] at ready complete
      have marked := complete.resolve_left (Nat.not_lt_of_ge ready)
      rw [wakeLevel] at ready
      have levelEq := (metadata_preserved_without_installation run (i := i) stageBefore.le
        (by
          intro n start finish x p level core mode tail service nHead
          rcases start.eq_or_lt with same | later
          · subst n
            have clash := congrArg Prod.snd (List.cons.inj (head.symm.trans nHead)).1
            cases clash
          · have part : Participates (process W.toLinks i) (r.stateAt n (.inl i))
                (.internal i ()) (x (.inl i)) := (run.2 n _ x service).2 (.inl i)
            have move : localStep W.toLinks i (r.stateAt n (.inl i))
                (.internal i ()) (x (.inl i)) := by
              simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
            exact List.not_mem_nil (move.2.2.2.2.1 ▸ window n later finish.le))).2.1
      have lower : l ≤ remote+1 := by
        rw [atSend,levelEq]
        exact Nat.succ_le_succ ready
      have announcement : CoreAnnouncementAt W.toLinks r e j l := by
        unfold CoreAnnouncementAt
        rw [show W.toLinks.source e = i from owner]
        exact ⟨remote,rest,u,event,head,marked,wakeLevel.symm ▸ ready,
          atSend.trans (congrArg (· + 1) (levelEq.trans wakeLevel.symm))⟩
      have earlierInstall (same : remote = l) :
          ∃ n < c, ∃ u p seed mode rest,
            r.events.get? n = some (.internal q (),u) ∧
            (r.stateAt n (.inl q)).inbox = (p,.initiate l seed mode) :: rest := by
        have initialLevel : (r.stateAt 0 (.inl q)).level = 0 := by
          have init : r.start (.inl q) = initial := run.1 (.inl q)
          simp [Path.stateAt,init,initial]
        have zeroBelow : (r.stateAt 0 (.inl q)).level < l := by rw [initialLevel]; omega
        obtain ⟨n,_,prior,_,u,p,level,seed,mode,rest,event,head,sets,above⟩ :=
          level_threshold_crossing_has_initiate run (Nat.zero_le c) zeroBelow
            (same.symm.trans_le tag'.symm.le)
        have post : r.stateAt (n+1) = u := by simp only [Path.stateAt,event]
        have belowC := levels c (show n+1 ≤ c from prior) (cBeforeEnd.le.trans late)
        rw [post,sets,tag',same] at belowC
        have sameLevel := Nat.le_antisymm belowC above
        exact ⟨n,prior,u,p,seed,mode,rest,event,sameLevel ▸ head⟩
      have completion : ReciprocalCoreCompletion W.toLinks r e j a k l f remote := by
        rw [← target] at branch serviceEnd headEnd interval earlierInstall
        exact ⟨c,beforeConnect,stageBefore,z,connect,tag,branch,d,b,early,middle,late,vEnd,uEnd,endTail,
          receiveEnd,serviceEnd,headEnd,interval,lower,earlierInstall⟩
      exact ⟨owner ▸ nextLevel,e,owner,edgeWeight.symm,j,a,stageBefore,before,u,t,remote,rest,event,head,
        sent,announcement,atSend,window,⟨completion⟩⟩


end DistributedAlgorithms.GHS.Protocol

