import DistributedAlgorithms.IOA.AsyncGHSLiveProbeSearchFrontier

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A strictly lighter late frontier edge already selected at the
frontier Report must complete before another certified fresh exit
can be staged in that same completed component. -/
theorem SearchReportFrontier.lighter_link_completes_before_other_certified_staging
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor leaf root m stage chosen tag}
    (front : SearchReportFrontier W r anchor leaf root m)
    (late : front.reportAt < front.completedAt)
    (meets : front.reportAt ≤ stage)
    (before : stage < anchor)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (earlier : ∀ h < anchor, BoundaryCertificate W r h)
    (bound : candidateWeight (some (W.weight chosen)) ≤
      candidateWeight (r.stateAt m (.inl root)).bestWeight)
    (lighter : W.weight front.nextPort < W.weight chosen)
    (staged : FreshConnectStaging W r chosen tag stage)
    (sameComponent : (CompletedJoinGraph W r stage).Reachable (W.source front.nextPort) (W.source chosen)) :
    front.completedAt < stage := by
  by_contra! stillOpen
  have reportBefore := late.trans front.beforeAnchor
  have linked : InitiatesUseCompletedLinks W r anchor := fun h hh => (earlier h hh).completedInitiate
  have pending := front.late_lighter_link_is_pending run distinct late forest
    (fun h hh => linked h (hh.trans reportBefore)) bound lighter
  have missingAtReport : ¬ (CompletedJoinGraph W r front.reportAt).Adj
      (W.source front.nextPort) (W.target front.nextPort) :=
    fun edge => front.fresh (completed_join_graph_mono W late.le edge)
  have stagedCert h (hh : h < anchor) e tag action state event old new missing :=
    (earlier h hh).staging e tag ⟨action,state,event,old,new,missing⟩
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun h hh => (earlier h hh).upper) forest linked stagedCert
  obtain ⟨wasMinimum,_⟩ := pending.certified_from_earlier_staging run distinct missingAtReport
    (fun h hr => stagedCert h (hr.trans reportBefore) front.nextPort)
    (fun h hr => previous h (hr.trans reportBefore))
  have missingAtStage : ¬ (CompletedJoinGraph W r stage).Adj
      (W.source front.nextPort) (W.target front.nextPort) :=
    fun edge => front.fresh (completed_join_graph_mono W stillOpen edge)
  obtain ⟨retains,_⟩ := pending_minimum_and_level_survive_certified_interval W distinct
    meets wasMinimum missingAtStage (fun h _ hs => previous h (hs.trans before))
  have selected := ((earlier stage before).staging chosen tag staged).1
  have equal := minimum_exit_ports_agree distinct onePort retains selected sameComponent
  exact (Nat.ne_of_lt lighter) (congrArg W.weight equal)


end DistributedAlgorithms.GHS.Protocol

