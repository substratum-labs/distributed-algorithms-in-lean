import DistributedAlgorithms.IOA.AsyncGHSBranchCutBasic

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The selection snapshot and the corresponding handler poststate agree
on all port marks in all three Test-producing branches. -/
theorem ProbeOrigin.least_basic_after_dispatch
    {ports : List Port} {weight : Port → Nat} {s : State Port}
    {p e msg l f} (origin : ProbeOrigin ports weight s p msg e l f) :
    LeastBasic ports weight (dispatch ports weight s p msg) e := by
  have transport {old new : State Port} (same : new.status = old.status)
      (selected : LeastBasic ports weight old e) : LeastBasic ports weight new e := by
    unfold LeastBasic at *
    rwa [same]
  cases origin with
  | initiate selected =>
    apply transport _ selected
    simp only [dispatch,receiveInitiate,ite_true,probe_keeps_status]
  | reject selected =>
    apply transport _ selected
    simp only [dispatch,probe_keeps_status]
  | crossed ready same pending selected =>
    apply transport _ selected
    simp only [dispatch,receiveTest,ite_eq_right (Nat.not_lt_of_ge ready),
      ite_eq_right (not_not_intro same),ite_eq_left pending,probe_keeps_status]

/-- An actual Test-producing service chooses a minimum among the ports
at its owner that leave the post-service Branch component. The chosen
port itself may have been an internal Basic port. -/
theorem probe_bounds_component_outgoing_weights
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j i out input msg tail level core t}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (input,msg) :: tail)
    (origin : ProbeOrigin (W.incident i) W.weight {r.stateAt j (.inl i) with inbox := tail}
      input msg out level core) :
    ∀ q, W.source q = i →
      ¬ (BranchGraph W (r.stateAt (j+1))).Reachable i (W.target q) →
      W.weight out ≤ W.weight q := by
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have selected := origin.least_basic_after_dispatch
  rw [← service_head_effect run.2 event head, ← post] at selected
  intro q owner outside
  have basic := branch_component_outgoing_port_is_basic W run distinct
    (p := q) (by rw [owner]) outside
  rw [owner] at basic
  exact selected.2.2 q ((W.incident_exact i q).2 owner) basic

/-- The exact accepted probe bounds every outgoing edge incident to its
owner at any later observation. If the probed edge still crosses there,
it is a lightest outgoing edge among that owner's ports at that time. -/
theorem AcceptExchange.outgoing_weight_bound
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p} (exchange : AcceptExchange W.toLinks r n i p)
    {m} (later : exchange.probeService < m) :
    ∀ q, W.source q = i →
      ¬ (BranchGraph W (r.stateAt m)).Reachable i (W.target q) →
      W.weight p ≤ W.weight q := by
  intro q owner outside
  apply probe_bounds_component_outgoing_weights W run distinct exchange.probeEvent
    exchange.probeHead exchange.probeResult q owner
  intro path
  exact outside (path.mono (branch_graph_mono W run.2 later))


/-- If a candidate still crosses a Branch component cut and the report
minimum covers a probe from each boundary vertex, the candidate is
lightest across the whole cut. The coverage and report bound are the
obligations for the actual report tree. -/
theorem candidate_is_lightest_with_boundary_reports
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {m root e}
    (sourceInside : (BranchGraph W (r.stateAt m)).Reachable root (W.source e))
    (targetOutside : ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target e))
    (covered : ∀ x, (BranchGraph W (r.stateAt m)).Reachable root x →
      (∃ q, W.source q = x ∧ ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target q)) →
      ∃ n p, ∃ _exchange : AcceptExchange W.toLinks r n x p,
        n ≤ m ∧ W.weight e ≤ W.weight p) :
    ∃ cut : Set Node, W.source e ∈ cut ∧ W.target e ∉ cut ∧
      W.graph.Adj (W.source e) (W.target e) ∧
      ∀ x y, x ∈ cut → y ∉ cut → W.graph.Adj x y →
        W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(x,y) := by
  let G := BranchGraph W (r.stateAt m)
  let cut : Set Node := {x | G.Reachable root x}
  refine ⟨cut,sourceInside,targetOutside,(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,?_⟩
  intro x y inCut outCut edge
  obtain ⟨q,source,target⟩ := (W.adjacent_iff x y).1 edge
  have boundary : ¬ G.Reachable root (W.target q) := by rwa [target]
  obtain ⟨n,p,exchange,earlier,bound⟩ := covered x inCut ⟨q,source,boundary⟩
  have probeFirst : exchange.probeService < m :=
    (exchange.timeProbe.trans (exchange.timeTest.trans (exchange.timeReply.trans
      (exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered))))).trans_le earlier
  have localBound := exchange.outgoing_weight_bound W run distinct probeFirst q source
    (fun path => boundary ((show G.Reachable root x from inCut).trans path))
  have result := bound.trans localBound
  rwa [W.correct_weight,W.correct_weight,source,target] at result



end DistributedAlgorithms.GHS.Protocol

