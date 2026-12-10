import DistributedAlgorithms.IOA.AsyncGHSReciprocalAcceptCoreCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The staged exit's weight is its saved candidate. A successful
numerical ChangeRoot route bounds that edge by the winning local
candidate and strictly by the exact peer Report. A routing obstruction
remains explicit. -/
theorem CertifiedWinningConnectRoute.exit_weight_bounds_report_comparison
    (run : r.IsExecution (network W.toLinks))
    {q tag sendAt h} (route : CertifiedWinningConnectRoute W r q tag sendAt)
    (trace : WinningComparisonReportTrace W r route.root route.comparison)
    (positive : 0 < tag) (before : route.stage ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (linked : InitiatesUseCompletedLinks W r h) :
    (candidateWeight (some (W.weight q)) ≤
        candidateWeight (r.stateAt route.comparison (.inl route.root)).bestWeight ∧
      candidateWeight (some (W.weight q)) <
        candidateWeight (r.stateAt trace.peerSend (.inl (W.source (W.reverse trace.parent)))).bestWeight) ∨
      ChangeRootWeightObstruction W.toLinks r route.stage route.stage := by
  obtain ⟨act,state,event,absent,queued,_⟩ := route.staged
  have best : (r.stateAt route.stage (.inl (W.source q))).bestHop = some q := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event absent queued with wake | winner
    · exact (Nat.ne_of_gt positive wake.2.2).elim
    · exact winner.1
  obtain ⟨_,_,_,_,_,_,_,weight,_⟩ :=
    best_hop_on_open_link_has_uninterrupted_accept run before best fresh linked
  obtain ⟨p,value,t,tail,event,head,parent,_,wins⟩ := route.report
  have traceHead := trace.head
  rw [trace.owner] at traceHead
  have samePayload := congrArg Prod.snd (List.cons.inj (head.symm.trans traceHead)).1
  have valueEq := Packet.report.inj samePayload
  have winsPeer := (improves_iff_lt _ _).1 wins
  rw [valueEq,← (sent_report_has_ready_minimum run trace.peerSent).1] at winsPeer
  rcases route.bound with bound | obstruction
  · rw [weight] at bound
    exact Or.inl ⟨bound,bound.trans_lt winsPeer⟩
  · exact Or.inr obstruction

/-- An earlier local Report in the same installation epoch supplies
the comparison's bound as well. Local candidate minima cannot
increase without an installation. -/
theorem CertifiedWinningConnectRoute.exit_weight_le_own_report_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    {q tag sendAt h reportAt p value state} (route : CertifiedWinningConnectRoute W r q tag sendAt)
    (trace : WinningComparisonReportTrace W r route.root route.comparison)
    (sent : r.events.get? reportAt = some (.send p (.report value),state))
    (owner : W.source p = route.root)
    (observed : reportAt ≤ route.comparison)
    (epoch : NoInstallation r route.root reportAt route.comparison)
    (positive : 0 < tag) (before : route.stage ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (linked : InitiatesUseCompletedLinks W r h) :
    candidateWeight (some (W.weight q)) ≤
      candidateWeight value ∨
      ChangeRootWeightObstruction W.toLinks r route.stage route.stage := by
  rcases route.exit_weight_bounds_report_comparison run trace positive before fresh linked with
    ⟨bound,_⟩ | obstruction
  · have fromReport := local_minimum_persists_without_installation run.2 observed epoch
    have advertised := (sent_report_has_ready_minimum run sent).1
    rw [owner] at advertised
    rw [advertised] at fromReport
    exact Or.inl (bound.trans fromReport)
  · exact Or.inr obstruction

/-- A lighter frontier of the exact peer Report, still on the
staging component's side, must have completed before the chosen
edge was staged, unless the actual route has a weight obstruction. -/
theorem CertifiedWinningConnectRoute.lighter_peer_frontier_precedes_stage_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q tag sendAt anchor leaf} (route : CertifiedWinningConnectRoute W r q tag sendAt)
    (trace : WinningComparisonReportTrace W r route.root route.comparison)
    (front : SearchReportFrontier W r anchor leaf (W.source (W.reverse trace.parent)) trace.peerSend)
    (late : front.reportAt < front.completedAt) (meets : front.reportAt ≤ trace.peerSend)
    (before : route.stage < anchor)
    (positive : 0 < tag)
    (fresh : ¬ (CompletedJoinGraph W r anchor).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (earlier : ∀ h < anchor, BoundaryCertificate W r h)
    (lighter : W.weight front.nextPort < W.weight q)
    (sameComponent : (CompletedJoinGraph W r route.stage).Reachable (W.source front.nextPort) (W.source q)) :
    front.completedAt < route.stage ∨ ChangeRootWeightObstruction W.toLinks r route.stage route.stage := by
  have linked : InitiatesUseCompletedLinks W r anchor := fun j ja => (earlier j ja).completedInitiate
  rcases route.exit_weight_bounds_report_comparison run trace positive before.le fresh linked with
    ⟨_,bound⟩ | obstruction
  · have peerBefore := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
    exact Or.inl (front.lighter_link_completes_before_other_certified_staging run distinct onePort late
      (meets.trans (peerBefore.le.trans route.comparisonBeforeStage)) before forest earlier bound.le
      lighter route.staged sameComponent)
  · exact Or.inr obstruction

/-- The same ordering holds for a lighter frontier of the winner's
own Report under the explicit uninterrupted local epoch. -/
theorem CertifiedWinningConnectRoute.lighter_own_frontier_precedes_stage_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q tag sendAt anchor leaf reportAt p value state}
    (route : CertifiedWinningConnectRoute W r q tag sendAt)
    (trace : WinningComparisonReportTrace W r route.root route.comparison)
    (sent : r.events.get? reportAt = some (.send p (.report value),state))
    (owner : W.source p = route.root)
    (observed : reportAt ≤ route.comparison)
    (epoch : NoInstallation r route.root reportAt route.comparison)
    (front : SearchReportFrontier W r anchor leaf route.root reportAt)
    (late : front.reportAt < front.completedAt) (meets : front.reportAt ≤ reportAt)
    (before : route.stage < anchor)
    (positive : 0 < tag)
    (fresh : ¬ (CompletedJoinGraph W r anchor).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (earlier : ∀ h < anchor, BoundaryCertificate W r h)
    (lighter : W.weight front.nextPort < W.weight q)
    (sameComponent : (CompletedJoinGraph W r route.stage).Reachable (W.source front.nextPort) (W.source q)) :
    front.completedAt < route.stage ∨ ChangeRootWeightObstruction W.toLinks r route.stage route.stage := by
  have linked : InitiatesUseCompletedLinks W r anchor := fun j ja => (earlier j ja).completedInitiate
  rcases route.exit_weight_le_own_report_or_obstruction run trace sent owner observed epoch
    positive before.le fresh linked with bound | obstruction
  · have advertised := (sent_report_has_ready_minimum run sent).1
    rw [owner] at advertised
    exact Or.inl (front.lighter_link_completes_before_other_certified_staging run distinct onePort late
      (meets.trans (observed.trans route.comparisonBeforeStage)) before forest earlier
      (advertised.symm ▸ bound) lighter route.staged sameComponent)
  · exact Or.inr obstruction


end DistributedAlgorithms.GHS.Protocol

