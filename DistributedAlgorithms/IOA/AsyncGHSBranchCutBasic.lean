import DistributedAlgorithms.IOA.AsyncGHSBranchGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Each currently Rejected port has its endpoints in the same
connected component of the graph of actual Branch marks. -/
theorem rejected_port_endpoints_branch_connected
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n p} (rejected : (r.stateAt n (.inl (W.source p))).status p = .rejected) :
    (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p) := by
  obtain ⟨j,earlier,t,msg,tail,event,_,head,cause⟩ :=
    rejected_mark_has_basic_origin run rejected
  have historical := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
  exact initiated_path_in_branch_graph W run (initiated_path_persists earlier.le historical)

/-- A physical port leaving a Branch component is Basic at its owner.
One-sided Branch edges count toward the component; no forest premise is needed. -/
theorem branch_component_outgoing_port_is_basic
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n root p} (inside : (BranchGraph W (r.stateAt n)).Reachable root (W.source p))
    (outside : ¬ (BranchGraph W (r.stateAt n)).Reachable root (W.target p)) :
    (r.stateAt n (.inl (W.source p))).status p = .basic := by
  cases mark : (r.stateAt n (.inl (W.source p))).status p with
  | basic => rfl
  | branch =>
    have edge : (BranchGraph W (r.stateAt n)).Adj (W.source p) (W.target p) :=
      Or.inl ⟨p,rfl,rfl,mark⟩
    exact (outside (inside.trans edge.reachable)).elim
  | rejected =>
    exact (outside (inside.trans (rejected_port_endpoints_branch_connected W run distinct mark))).elim


/-- A ready Test crossing between Branch components stages Accept.
Both source and destination ports are Basic at the service prestate,
so the existing foreign-Test proof also preserves probe accounting. -/
theorem ready_branch_component_crossing_test_accepts
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n p t tail level core}
    (event : r.events.get? n = some (.internal (W.source p) (),t))
    (head : (r.stateAt n (.inl (W.source p))).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl (W.source p))).phase ≠ .asleep)
    (ready : level ≤ (r.stateAt n (.inl (W.source p))).level)
    (crossing : ¬ (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p)) :
    (p,.accept) ∈ (t (.inl (W.source p))).outbox ∧
      (ProbeMessageInvariant W.toLinks (r.stateAt n) → ProbeMessageInvariant W.toLinks t) := by
  have pending : Packet.test level core ∈ pendingOn W.toLinks (r.stateAt n) (W.reverse p) := by
    unfold pendingOn
    rw [W.reverse_reverse,W.target_reverse]
    exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr
      (head ▸ List.mem_cons_self ..)))
  have foreign : core ≠ (r.stateAt n (.inl (W.source p))).core := by
    intro same
    have matchingCore : core = (r.stateAt n (.inl (W.target (W.reverse p)))).core := by
      rw [W.target_reverse]
      exact same
    have inside := initiated_path_in_branch_graph W run
      (matching_test_endpoints_connected W run distinct pending matchingCore)
    have reversed : (BranchGraph W (r.stateAt n)).Reachable (W.target p) (W.source p) := by
      simpa only [W.source_reverse,W.target_reverse] using inside
    exact crossing reversed.symm
  have senderActive : (r.stateAt n (.inl (W.target p))).status (W.reverse p) ≠ .rejected := by
    intro rejected
    have connected := rejected_port_endpoints_branch_connected W run distinct
      (p := W.reverse p) (by rwa [W.source_reverse])
    exact crossing (by simpa only [W.source_reverse,W.target_reverse] using connected.symm)
  refine ⟨?_, fun inv => awake_foreign_test_preserves W.toLinks run event head awake ready foreign senderActive inv⟩
  rw [service_head_effect run.2 event head]
  simp only [dispatch,receiveTest,wake,awake,ite_false,ite_eq_right (Nat.not_lt_of_ge ready),
    ite_eq_left foreign,emit]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)



end DistributedAlgorithms.GHS.Protocol

