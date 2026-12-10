import DistributedAlgorithms.IOA.AsyncGHSReportedWeightOrigin
import DistributedAlgorithms.IOA.AsyncGHSProbeComponentMinimum

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- No Initiate is serviced by this process in the half-open interval. -/
def NoInstallation (r : Path (Config Node Port) (Action Node Port)) (i : Node) (a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → ∀ t p level core mode tail,
    r.events.get? j = some (.internal i (),t) →
    (r.stateAt j (.inl i)).inbox ≠ (p,.initiate level core mode) :: tail

/-- A value from an actual local Accept can reach another process via
nonparent Report services and intervals without an Initiate reset.
The service times and physical send witnesses belong to the same run. -/
inductive ReportContribution (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (v : Nat) : Node → Nat → Prop
  | accept {i j p t tail}
      (event : r.events.get? j = some (.internal i (),t))
      (head : (r.stateAt j (.inl i)).inbox = (p,.accept) :: tail)
      (weight : G.weight p = v) :
      ReportContribution G r v i (j+1)
  | hold {i a b} (prior : ReportContribution G r v i a)
      (ordered : a ≤ b) (stable : NoInstallation r i a b) :
      ReportContribution G r v i b
  | forward {j d n p w sent received t tail}
      (prior : ReportContribution G r v (G.target p) j)
      (beforeDelivery : j < d) (beforeService : d < n)
      (sendEvent : r.events.get? j = some (.send (G.reverse p) (.report w),sent))
      (receiveEvent : r.events.get? d = some (.receive (G.reverse p) (.report w),received))
      (service : r.events.get? n = some (.internal (G.source p) (),t))
      (head : (r.stateAt n (.inl (G.source p))).inbox = (p,.report w) :: tail)
      (nonparent : (r.stateAt n (.inl (G.source p))).parent ≠ some p) :
      ReportContribution G r v (G.source p) (n+1)

/-- The actual protocol minimum is at most any value that reaches it
through the witnessed Report contribution chain, including ties. -/
theorem ReportContribution.minimum_le
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {v i n}
    (contribution : ReportContribution G r v i n) :
    candidateWeight (r.stateAt n (.inl i)).bestWeight ≤ (v : WithTop Nat) := by
  induction contribution with
  | accept event head weight =>
    have result := (serviced_accept_minimum run.2 event head).2
    simpa only [Path.stateAt,event,result,weight] using
      (min_le_right (candidateWeight _ ) (v : WithTop Nat))
  | hold _ ordered stable ih =>
    exact (local_minimum_persists_without_installation run.2 ordered stable).trans ih
  | forward _ _ _ sendEvent _ service head nonparent ih =>
    have snapshot := (sent_report_has_ready_minimum run sendEvent).1
    rw [G.source_reverse] at snapshot
    rw [snapshot] at ih
    have aggregated := (serviced_nonparent_report_minimum run.2 service head nonparent).2
    simp only [Path.stateAt,service,aggregated]
    exact (min_le_right _ _).trans ih


/-- With a witnessed contribution to the root from each boundary
owner, the root's stored finite minimum certifies any still-crossing
candidate of that weight. -/
theorem reported_candidate_is_lightest_with_contribution_coverage
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {m root e}
    (stored : (r.stateAt m (.inl root)).bestWeight = some (W.weight e))
    (sourceInside : (BranchGraph W (r.stateAt m)).Reachable root (W.source e))
    (targetOutside : ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target e))
    (covered : ∀ x, (BranchGraph W (r.stateAt m)).Reachable root x →
      (∃ q, W.source q = x ∧ ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target q)) →
      ∃ n p, ∃ _exchange : AcceptExchange W.toLinks r n x p,
        n ≤ m ∧ ReportContribution W.toLinks r (W.weight p) root m) :
    ∃ cut : Set Node, W.source e ∈ cut ∧ W.target e ∉ cut ∧
      W.graph.Adj (W.source e) (W.target e) ∧
      ∀ x y, x ∈ cut → y ∉ cut → W.graph.Adj x y →
        W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(x,y) := by
  refine candidate_is_lightest_with_boundary_reports W run distinct sourceInside targetOutside ?_
  intro x inside boundary
  obtain ⟨n,p,exchange,earlier,contributed⟩ := covered x inside boundary
  refine ⟨n,p,exchange,earlier,?_⟩
  have bound := contributed.minimum_le run
  rw [stored] at bound
  exact WithTop.coe_le_coe.mp bound



end DistributedAlgorithms.GHS.Protocol

