import DistributedAlgorithms.IOA.AsyncGHSWinningStagingCertificate
import DistributedAlgorithms.IOA.AsyncGHSProbeComponentMinimum

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An exact accepted Test bounds any port leaving its owner's
completed component unless that port itself has a pending Connect.
A Rejected port cannot leave the completed component when its
historical initiating links were completed. -/
theorem AcceptExchange.completed_exit_weight_or_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p} (exchange : AcceptExchange W.toLinks r n i p) {m q}
    (later : exchange.probeService < m)
    (owner : W.source q = i)
    (outside : ¬ (CompletedJoinGraph W r m).Reachable i (W.target q))
    (linked : InitiatesUseCompletedLinks W r m) :
    W.weight p ≤ W.weight q ∨ PendingJoin W.toLinks (r.stateAt m) q := by
  let j := exchange.probeService + 1
  have jm : j ≤ m := later
  have post := exchange.probeResult.least_basic_after_dispatch
  have after : r.stateAt j = exchange.afterProbe := by simp only [j,Path.stateAt,exchange.probeEvent]
  rw [← service_head_effect run.2 exchange.probeEvent exchange.probeHead,← after] at post
  have outsideAtOwner : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q) := by
    rwa [owner]
  cases mark : (r.stateAt j (.inl (W.source q))).status q with
  | basic =>
    have marked : (r.stateAt j (.inl i)).status q = .basic := by rwa [owner] at mark
    exact Or.inl (post.2.2 q ((W.incident_exact i q).2 owner) marked)
  | branch =>
    have marked : HasBranch (r.stateAt j) (W.source q) q := mark
    have laterMark := branch_persists run.2 jm marked
    rcases branch_has_pending_or_completed_join run laterMark with pending | done | reverse
    · exact Or.inr pending
    · have edge : (CompletedJoinGraph W r m).Adj (W.source q) (W.target q) :=
        Or.inl ⟨q,rfl,rfl,done⟩
      exact (outsideAtOwner edge.reachable).elim
    · have edge : (CompletedJoinGraph W r m).Adj (W.source q) (W.target q) :=
        Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,reverse⟩
      exact (outsideAtOwner edge.reachable).elim
  | rejected =>
    obtain ⟨k,kj,t,msg,tail,event,_,head,cause⟩ := rejected_mark_has_basic_origin run mark
    have earlier := kj.le.trans jm
    have connected := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
    have retained := (linked.reachable earlier connected).mono (completed_join_graph_mono W earlier)
    exact (outsideAtOwner retained).elim

/-- A lighter port leaving a completed fragment at the winning
Connect's staging has a pending request, or no accepted probe at its
owner contributes to either exact Report bound used by that win. -/
theorem lighter_completed_exit_is_pending_or_missing_from_report
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j root k peer a e q}
    (linked : InitiatesUseCompletedLinks W r j)
    (crossing : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q))
    (lighter : W.weight q < W.weight e)
    (chosen : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (wins : candidateWeight (r.stateAt k (.inl root)).bestWeight <
      candidateWeight (r.stateAt a (.inl peer)).bestWeight) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      ∀ b p, ∀ _exchange : AcceptExchange W.toLinks r b (W.source q) p,
        b ≤ j → ¬ (ReportContribution W.toLinks r (W.weight p) root k ∨
          ReportContribution W.toLinks r (W.weight p) peer a) := by
  classical
  by_cases pending : PendingJoin W.toLinks (r.stateAt j) q
  · exact Or.inl pending
  · refine Or.inr (fun b p exchange bj values => ?_)
    have afterProbe := (exchange.timeProbe.trans (exchange.timeTest.trans (exchange.timeReply.trans
      (exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered))))).trans_le bj
    have selectedToLighter := (exchange.completed_exit_weight_or_pending run distinct
      afterProbe rfl crossing linked).resolve_right pending
    have candidateToSelected : W.weight e ≤ W.weight p := by
      rcases values with localValue | remoteValue
      · exact WithTop.coe_le_coe.mp (chosen.trans (localValue.minimum_le run))
      · exact WithTop.coe_le_coe.mp (chosen.trans (wins.le.trans (remoteValue.minimum_le run)))
    exact (Nat.not_le_of_gt lighter) (candidateToSelected.trans selectedToLighter)


end DistributedAlgorithms.GHS.Protocol

