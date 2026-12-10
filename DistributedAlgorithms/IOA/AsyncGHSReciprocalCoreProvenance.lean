import DistributedAlgorithms.IOA.AsyncGHSReciprocalEarlierInput

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A previously completed installation at the reciprocal Connect sender. -/
structure PriorReciprocalInstallation (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (connectSend level : Nat) where
  service : Nat
  serviceBeforeConnect : service < connectSend
  input : Port
  otherInput : input ≠ G.reverse e
  core : Nat
  mode : Mode
  tail : List (Port × Packet)
  afterService : Config Node Port
  serviceEvent : r.events.get? service = some (.internal (G.target e) (),afterService)
  head : (r.stateAt service (.inl (G.target e))).inbox = (input,.initiate level core mode) :: tail
  postCore : (afterService (.inl (G.target e))).core = some core
  postLevel : (afterService (.inl (G.target e))).level = level
  physicalSend : Nat
  delivery : Nat
  sendBeforeDelivery : physicalSend < delivery
  deliveryBeforeService : delivery < service
  afterSend : Config Node Port
  afterDelivery : Config Node Port
  sendEvent : r.events.get? physicalSend =
    some (.send (G.reverse input) (.initiate level core mode),afterSend)
  deliveryEvent : r.events.get? delivery =
    some (.receive (G.reverse input) (.initiate level core mode),afterDelivery)
  seed : CoreSeedBefore G r physicalSend level core

/-- The earlier level-L installation has a physical sender and a
core-announcement origin for its own tag. -/
theorem ReciprocalCoreCompletion.prior_installation_provenance
    (run : r.IsExecution (network G)) {e b a h l f remote}
    (reply : ReciprocalCoreCompletion G r e b a h l f remote)
    (announcement : CoreAnnouncementAt G r e b l) (same : remote = l)
    (below : (r.stateAt h (.inl (G.source e))).level < l)
    (noDrop : ∀ n < h, (r.stateAt n (.inl (G.source e))).level ≤
      (r.stateAt (n+1) (.inl (G.source e))).level) :
    Nonempty (PriorReciprocalInstallation G r e reply.connectSend l) := by
  obtain ⟨j,before,t,p,core,mode,tail,event,head,other⟩ :=
    reply.earlier_installation_on_other_port run announcement same below noDrop
  obtain ⟨_,d,deliveryBefore,v,received⟩ :=
    inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
  obtain ⟨s,sendBefore,u,sent,_⟩ := receive_has_wire_residence run received
  have effect := service_head_effect run.2 event head
  have coreEq : (t (.inl (G.target e))).core = some core := by
    rw [effect]
    exact dispatch_initiate_stores_core _ _ _ _ _ _ _
  have levelEq : (t (.inl (G.target e))).level = l := by
    rw [effect]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  exact ⟨⟨j,before,p,other,core,mode,tail,t,event,head,coreEq,levelEq,s,d,
    sendBefore,deliveryBefore,u,v,sent,received,sent_initiate_has_seed run sent⟩⟩

/-- If the remote node reaches the level with a different core but
already has the returned core at Connect send, it must change cores
again at that same level, through another input distinct from the return
port. The two installations may use the same alternate input. -/
theorem ReciprocalCoreCompletion.intervening_installation_for_changed_core
    (run : r.IsExecution (network G)) {e b a h l f remote}
    (reply : ReciprocalCoreCompletion G r e b a h l f remote)
    (announcement : CoreAnnouncementAt G r e b l) (same : remote = l)
    (below : (r.stateAt h (.inl (G.source e))).level < l)
    (noDrop : ∀ n < h, ∀ v : Node, (r.stateAt n (.inl v)).level ≤
      (r.stateAt (n+1) (.inl v)).level)
    (prior : PriorReciprocalInstallation G r e reply.connectSend l)
    (different : prior.core ≠ f)
    (named : (r.stateAt reply.connectSend (.inl (G.target e))).core = some f) :
    ∃ j, prior.service < j ∧ j < reply.connectSend ∧ ∃ u p mode tail,
      r.events.get? j = some (.internal (G.target e) (),u) ∧
      (r.stateAt j (.inl (G.target e))).inbox = (p,.initiate l f mode) :: tail ∧
      (r.stateAt j (.inl (G.target e))).level = l ∧ p ≠ G.reverse e := by
  have priorPost : r.stateAt (prior.service+1) = prior.afterService := by
    simp only [Path.stateAt,prior.serviceEvent]
  have notNamed : (r.stateAt (prior.service+1) (.inl (G.target e))).core ≠ some f := by
    rw [priorPost,prior.postCore]
    exact fun equal => different (Option.some.inj equal)
  obtain ⟨j,after,before,u,p,level,mode,tail,event,head,_,_,postLevel⟩ :=
    enter_core_has_initiate run prior.serviceBeforeConnect notNamed named
  have order {start : Nat} (n : Nat) (before : start ≤ n) (limit : n ≤ h) :
      (r.stateAt start (.inl (G.target e))).level ≤ (r.stateAt n (.inl (G.target e))).level := by
    induction before with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (ih (Nat.le_of_succ_le limit)).trans
        (noDrop k (Nat.lt_of_succ_le limit) (G.target e))
  have cBeforeH := reply.connectBeforeStage.trans (reply.stageBeforeSend.trans
    (reply.sendBeforeDelivery.trans (reply.deliveryBeforeService.trans reply.serviceBeforeObservation)))
  have lo := order j after (before.trans cBeforeH).le
  rw [priorPost,prior.postLevel] at lo
  have hi := order reply.connectSend before.le cBeforeH.le
  rw [reply.connectLevel,same] at hi
  have localLevel := Nat.le_antisymm hi lo
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have hiPost := order reply.connectSend (show j+1 ≤ reply.connectSend from before) cBeforeH.le
  rw [post,postLevel,reply.connectLevel,same] at hiPost
  have loPost := noDrop j (before.trans cBeforeH) (G.target e)
  rw [post,postLevel,localLevel] at loPost
  have exactHead := (Nat.le_antisymm hiPost loPost) ▸ head
  exact ⟨j,after,before,u,p,mode,tail,event,exactHead,localLevel,
    reply.prior_installation_port_ne run announcement below (fun n earlier => noDrop n earlier _)
      before exactHead⟩

/-- An earlier seed of the returned core names the same undirected
weighted edge as the later announcement, but uses a different oriented
port. This conclusion does not identify parallel physical ports. -/
theorem earlier_matching_core_seed_uses_other_port
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e b n l f} (early : n ≤ b) (weight : W.weight e = f)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (seed : CoreSeedBefore W.toLinks r n l f) :
    ∃ p j, j < n ∧ CoreAnnouncementAt W.toLinks r p j l ∧ p ≠ e ∧
      s(W.source p,W.target p) = s(W.source e,W.target e) := by
  obtain ⟨p,j,before,name,origin⟩ := seed.has_announcement
  have other : p ≠ e := by
    intro equal
    subst p
    have index := (origin.unique run announcement).1
    exact (Nat.ne_of_lt (before.trans_le early)) index
  have edge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  have same : s(W.source p,W.target p) = s(W.source e,W.target e) := by
    apply distinct (edge p) (edge e)
    rw [← W.correct_weight,← W.correct_weight,← name,weight]
  exact ⟨p,j,before,origin,other,same⟩


end DistributedAlgorithms.GHS.Protocol

