import DistributedAlgorithms.IOA.AsyncGHSConnectBeforeRejection

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- An edge is present once either endpoint marks that link Branch. -/
def BranchGraph (W : WeightedLinks Node Port)
    (s : Config Node Port) : SimpleGraph Node where
  Adj x y :=
    (∃ e, W.source e = x ∧ W.target e = y ∧ HasBranch s x e) ∨
    (∃ e, W.source e = y ∧ W.target e = x ∧ HasBranch s y e)
  symm := by
    constructor
    intro x y h
    exact h.symm
  loopless := by
    constructor
    intro x h
    rcases h with ⟨e,source,target,_⟩ | ⟨e,source,target,_⟩ <;>
      exact ((W.adjacent_iff x x).mpr ⟨e,source,target⟩).ne rfl

theorem branch_graph_mono (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network W.toLinks)) {m n} (earlier : m ≤ n) :
    BranchGraph W (r.stateAt m) ≤ BranchGraph W (r.stateAt n) := by
  intro x y edge
  rcases edge with ⟨p,source,target,marked⟩ | ⟨p,source,target,marked⟩
  · exact Or.inl ⟨p,source,target,branch_persists run earlier marked⟩
  · exact Or.inr ⟨p,source,target,branch_persists run earlier marked⟩

/-- Every edge in the earlier physical Initiate history is already in
the graph of local Branch marks. This includes a successor announcement
sent from a Rejected port, since the reverse Connect sender is Branch. -/
theorem initiated_edge_in_branch_graph
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n i j}
    (edge : InitiatedEdge W.toLinks r n i j) :
    (BranchGraph W (r.stateAt n)).Adj i j := by
  obtain ⟨e,src,dst,a,prior,l,f,m,t,sent,k,earlier,p,level,u,which,connected⟩ :=
    initiated_edge_has_prior_connection run edge
  have mark := branch_persists run.2 ((earlier.trans prior).le) (sent_connect_has_branch run connected)
  rcases which with rfl | rfl
  · exact Or.inl ⟨p,src,dst,src ▸ mark⟩
  · exact Or.inr ⟨W.reverse e,(W.source_reverse e).trans dst,(W.target_reverse e).trans src,
      ((W.source_reverse e).trans dst) ▸ mark⟩

theorem initiated_path_in_branch_graph
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n i j}
    (path : InitiatedConnected W.toLinks r n i j) :
    (BranchGraph W (r.stateAt n)).Reachable i j := by
  induction path with
  | rel x y edge => exact (initiated_edge_in_branch_graph W run edge).reachable
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- A Branch mark on a previously unmarked link closes a cycle if
the endpoints were already connected by other marked edges. -/
theorem later_mark_closes_branch_cycle
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n c p} (path : (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p))
    (noForward : ¬ HasBranch (r.stateAt n) (W.source p) p)
    (noReverse : ¬ HasBranch (r.stateAt n) (W.target p) (W.reverse p))
    (later : n ≤ c)
    (marked : HasBranch (r.stateAt c) (W.source p) p ∨
      HasBranch (r.stateAt c) (W.target p) (W.reverse p)) :
    ¬ (BranchGraph W (r.stateAt c)).IsAcyclic := by
  let old := BranchGraph W (r.stateAt n)
  let newer := BranchGraph W (r.stateAt c)
  have absent : ¬ old.Adj (W.source p) (W.target p) := by
    rintro (⟨e,src,dst,mark⟩ | ⟨e,src,dst,mark⟩)
    · have same := onePort src dst
      exact noForward (same ▸ mark)
    · have same : e = W.reverse p :=
        onePort (src.trans (W.source_reverse p).symm) (dst.trans (W.target_reverse p).symm)
      exact noReverse (same ▸ mark)
  have adj : newer.Adj (W.source p) (W.target p) := by
    rcases marked with first | second
    · exact Or.inl ⟨p,rfl,rfl,first⟩
    · exact Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,second⟩
  have different : W.source p ≠ W.target p :=
    ((W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩).ne
  have addEdge : SimpleGraph.edge (W.source p) (W.target p) ≤ newer :=
    (SimpleGraph.edge_le_iff (G := newer)).2 (.inr adj)
  intro acyclic
  have combined := acyclic.anti (sup_le (branch_graph_mono W run later) addEdge)
  have obstruction := (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp combined).2 path
  exact obstruction.elim different absent


/-- If the two local ports of a rejected edge were both unmarked Branch
at rejection, a later Branch mark on that edge closes a cycle in the
graph of actual Branch marks. -/
theorem rejected_edge_later_mark_closes_branch_cycle
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n c i p msg tail} (event : ∃ t, r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (W.incident i) W.weight
      {r.stateAt n (.inl i) with inbox := tail} msg)
    (noForward : ¬ HasBranch (r.stateAt n) (W.source p) p)
    (noReverse : ¬ HasBranch (r.stateAt n) (W.target p) (W.reverse p))
    (later : n ≤ c)
    (marked : HasBranch (r.stateAt c) (W.source p) p ∨
      HasBranch (r.stateAt c) (W.target p) (W.reverse p)) :
    ¬ (BranchGraph W (r.stateAt c)).IsAcyclic := by
  have path : (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p) :=
    initiated_path_in_branch_graph W run
      (rejection_service_already_connects_endpoints W run distinct event head cause)
  exact later_mark_closes_branch_cycle W run.2 onePort path noForward noReverse later marked


/-- The higher reciprocal case either already had the opposite Branch
mark at first rejection or creates a cycle of actual Branch marks. -/
theorem higher_reciprocal_needs_early_opposite_branch_or_cycle
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f) :
    ∃ n < reply.connectSend, ∃ t msg tail,
      r.events.get? n = some (.internal (W.target e) (),t) ∧
      (r.stateAt n (.inl (W.target e))).status (W.reverse e) = .basic ∧
      (r.stateAt n (.inl (W.target e))).inbox = (W.reverse e,msg) :: tail ∧
      RejectionCause (W.incident (W.target e)) W.weight
        {r.stateAt n (.inl (W.target e)) with inbox := tail} msg ∧
      (HasBranch (r.stateAt n) (W.source e) e ∨
        ¬ (BranchGraph W (r.stateAt reply.connectSend)).IsAcyclic) := by
  rcases higher_reciprocal_same_core_has_parallel_or_earlier_rejection W run distinct
    reply announcement weight same named with
      ⟨p,q,_,different,src,dst⟩ | ⟨j,k,after,before,_,n,old,t,msg,tail,event,basic,head,cause,_⟩
  · exact (different (onePort src dst)).elim
  · have earlier := old.trans (after.trans before)
    refine ⟨n,earlier,t,msg,tail,event,basic,head,cause,?_⟩
    by_cases opposite : HasBranch (r.stateAt n) (W.source e) e
    · exact Or.inl opposite
    · have localMissing : ¬ HasBranch (r.stateAt n) (W.source (W.reverse e)) (W.reverse e) := by
        rw [W.source_reverse]
        intro mark
        exact Status.basic.noConfusion (basic.symm.trans mark)
      have oppositeMissing : ¬ HasBranch (r.stateAt n) (W.target (W.reverse e))
          (W.reverse (W.reverse e)) := by
        rwa [W.target_reverse,W.reverse_reverse]
      have laterMark : HasBranch (r.stateAt reply.connectSend)
          (W.source (W.reverse e)) (W.reverse e) := by
        rw [W.source_reverse]
        exact reply.connectBranch
      exact Or.inr (rejected_edge_later_mark_closes_branch_cycle W run distinct onePort
        ⟨t,event⟩ head cause localMissing oppositeMissing earlier.le (.inl laterMark))



end DistributedAlgorithms.GHS.Protocol

