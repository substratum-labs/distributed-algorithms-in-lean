import DistributedAlgorithms.IOA.AsyncGHSRejectionTestTrace
import DistributedAlgorithms.IOA.AsyncGHSReciprocalRejectedStaging
import DistributedAlgorithms.IOA.AsyncGHSBranchTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A cut separating a rejected link's endpoints had already been
crossed by an actual earlier physical Initiate and Connect, on the
same crossing edge, when the rejection was serviced. -/
theorem rejection_separating_cut_has_earlier_initiate_and_connect
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p msg tail} (event : ∃ t, r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (W.incident i) W.weight {r.stateAt n (.inl i) with inbox := tail} msg)
    (cut : Set Node) (separated : ¬ (W.source p ∈ cut ↔ W.target p ∈ cut)) :
    ∃ e, ¬ (W.source e ∈ cut ↔ W.target e ∈ cut) ∧
      ∃ a < n, ∃ l f m t, r.events.get? a = some (.send e (.initiate l f m),t) ∧
        ∃ k < a, ∃ q level u, (q = e ∨ q = W.reverse e) ∧
          r.events.get? k = some (.send q (.connect level),u) := by
  classical
  have path := rejection_service_already_connects_endpoints W run distinct event head cause
  have crosses : ∃ x y, InitiatedEdge W.toLinks r n x y ∧ ¬ (x ∈ cut ↔ y ∈ cut) := by
    by_contra! never
    have aligned {x y : Node} (path : InitiatedConnected W.toLinks r n x y) : x ∈ cut ↔ y ∈ cut := by
      induction path with
      | rel x y step => exact never x y step
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ left right => exact left.trans right
    exact separated (aligned path)
  obtain ⟨x,y,edge,crossing⟩ := crosses
  obtain ⟨e,src,dst,a,prior,l,f,m,t,sent,old⟩ := initiated_edge_has_prior_connection run edge
  exact ⟨e,by rw [src,dst]; exact crossing,a,prior,l,f,m,t,sent,old⟩

/-- The undirected graph of links that physically sent a Connect
before a given state. This is a history graph, with no acyclicity claim. -/
def ConnectSentGraph (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) : SimpleGraph Node where
  Adj x y := ConnectSentEdge W.toLinks r n x y ∨ ConnectSentEdge W.toLinks r n y x
  symm := by
    constructor
    intro x y h
    exact h.symm
  loopless := by
    constructor
    intro x h
    rcases h with ⟨p,source,target,_,_,_,_⟩ | ⟨p,source,target,_,_,_,_⟩ <;>
      exact ((W.adjacent_iff x x).mpr ⟨p,source,target⟩).ne rfl

/-- An already witnessed Test rejection gives an undirected path of
physically Connect-sent edges in the rejection prestate. -/
theorem rejection_service_connect_graph_reachable
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p msg tail} (event : ∃ t, r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (W.incident i) W.weight
      {r.stateAt n (.inl i) with inbox := tail} msg) :
    (ConnectSentGraph W r n).Reachable (W.source p) (W.target p) := by
  have physical := rejection_service_already_connects_endpoints W run distinct event head cause
  have reachable {x y : Node} (path : Relation.EqvGen (ConnectSentEdge W.toLinks r n) x y) :
      (ConnectSentGraph W r n).Reachable x y := by
    induction path with
    | rel x y edge =>
      exact SimpleGraph.Adj.reachable (show (ConnectSentGraph W r n).Adj x y from Or.inl edge)
    | refl => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  exact reachable (initiated_paths_are_in_connect_history run physical)

/-- With one physical port per ordered pair, a later Connect sent on
the rejected port either repeats an already present undirected edge or
makes the physical Connect history cyclic. In particular, if no reverse
Connect preceded rejection, the later send closes a cycle. -/
theorem later_rejected_port_connect_has_earlier_reverse_or_cycle
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e p}, W.source e = W.source p → W.target e = W.target p → e = p)
    {n c i p msg tail remote t} (event : ∃ u, r.events.get? n = some (.internal i (),u))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (W.incident i) W.weight
      {r.stateAt n (.inl i) with inbox := tail} msg)
    (later : n < c)
    (sent : r.events.get? c = some (.send p (.connect remote),t)) :
    (∃ a < n, ∃ l u, r.events.get? a = some (.send (W.reverse p) (.connect l),u)) ∨
      ¬ (ConnectSentGraph W r (c+1)).IsAcyclic := by
  let old := ConnectSentGraph W r n
  let newer := ConnectSentGraph W r (c+1)
  have reachable : old.Reachable (W.source p) (W.target p) :=
    rejection_service_connect_graph_reachable W run distinct event head cause
  by_cases previous : ∃ a < n, ∃ l u, r.events.get? a = some (.send (W.reverse p) (.connect l),u)
  · exact Or.inl previous
  · have missing : ¬ old.Adj (W.source p) (W.target p) := by
      rintro (⟨q,src,dst,a,prior,l,u,earlier⟩ | ⟨q,src,dst,a,prior,l,u,earlier⟩)
      · have same := onePort src dst
        subst q
        exact no_later_connect_send run (prior.trans later) earlier sent
      · have same : q = W.reverse p :=
          onePort (src.trans (W.source_reverse p).symm) (dst.trans (W.target_reverse p).symm)
        subst q
        exact previous ⟨a,prior,l,u,earlier⟩
    have endpointsDifferent : W.source p ≠ W.target p := by
      intro same
      have edge : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
      exact edge.ne same
    have olderSubset : old ≤ newer := by
      intro x y xy
      rcases xy with ⟨q,src,dst,a,before,l,u,oldSend⟩ | ⟨q,src,dst,a,before,l,u,oldSend⟩
      · exact Or.inl ⟨q,src,dst,a,before.trans (later.trans (Nat.lt_succ_self c)),l,u,oldSend⟩
      · exact Or.inr ⟨q,src,dst,a,before.trans (later.trans (Nat.lt_succ_self c)),l,u,oldSend⟩
    have newAdj : newer.Adj (W.source p) (W.target p) :=
      Or.inl ⟨p,rfl,rfl,c,Nat.lt_succ_self c,remote,t,sent⟩
    have singleEdge : SimpleGraph.edge (W.source p) (W.target p) ≤ newer :=
      (SimpleGraph.edge_le_iff (G := newer)).2 (.inr newAdj)
    right
    intro acyclic
    have subset := sup_le olderSubset singleEdge
    have both := SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp (acyclic.anti subset)
    exact (both.2 reachable).elim endpointsDifferent missing

/-- In the exact higher reciprocal case, preserving acyclicity of the
physical Connect history would require a forward Connect before the
first rejection. This is a conditional obligation on that history. -/
theorem higher_reciprocal_requires_early_forward_connect_or_cycle
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f) :
    ∃ n < reply.connectSend, ∃ u msg tail,
      r.events.get? n = some (.internal (W.target e) (),u) ∧
      (r.stateAt n (.inl (W.target e))).status (W.reverse e) = .basic ∧
      (r.stateAt n (.inl (W.target e))).inbox = (W.reverse e,msg) :: tail ∧
      ((∃ c < n, ∃ tag v, r.events.get? c = some (.send e (.connect tag),v)) ∨
        ¬ (ConnectSentGraph W r (reply.connectSend+1)).IsAcyclic) := by
  rcases higher_reciprocal_same_core_has_parallel_or_earlier_rejection W run distinct
    reply announcement weight same named with
      ⟨p,q,_,different,src,dst⟩ | ⟨j,k,after,before,origin,n,old,u,msg,tail,event,basic,head,cause,_⟩
  · exact (different (onePort src dst)).elim
  · have earlier := old.trans (after.trans before)
    have obstruction := later_rejected_port_connect_has_earlier_reverse_or_cycle W run distinct
      onePort ⟨u,event⟩ head cause earlier reply.connectEvent
    rw [W.reverse_reverse] at obstruction
    exact ⟨n,earlier,u,msg,tail,event,basic,head,obstruction⟩


end DistributedAlgorithms.GHS.Protocol

