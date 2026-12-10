import DistributedAlgorithms.IOA.AsyncGHSStrictReciprocalObstruction
import DistributedAlgorithms.IOA.AsyncGHSNoDropJoinThreshold

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Before the first level drop, the strict absorption's already sent
reciprocal request traces to an actual Accept and a prior overlap of
distinct cores inside the higher endpoint's old completed component. -/
theorem strict_first_completion_reciprocal_send_has_prior_core_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n a e incoming tag t u tail}
    (hn : h < n) (an : a < n)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (event : r.events.get? h = some (.internal (W.target e) (),t))
    (head : (r.stateAt h (.inl (W.target e))).inbox = (W.reverse e,.connect incoming) :: tail)
    (lower : incoming < (r.stateAt h (.inl (W.target e))).level)
    (reciprocal : r.events.get? a = some (.send (W.reverse e) (.connect tag),u))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (noDrop : ∀ k < h, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    a < h ∧ ∃ stage < a, ∃ action state,
      r.events.get? stage = some (action,state) ∧
      (W.reverse e,.connect tag) ∈ (state (.inl (W.target e))).outbox ∧
      ∃ accept < stage, ∃ afterAccept acceptTail,
        r.events.get? accept = some (.internal (W.source (W.reverse e)) (),afterAccept) ∧
        (r.stateAt accept (.inl (W.source (W.reverse e)))).inbox = (W.reverse e,.accept) :: acceptTail ∧
        ∃ exchange :
        AcceptExchange W.toLinks r accept (W.source (W.reverse e)) (W.reverse e),
        exchange.testLevel ≤ (r.stateAt h (.inl (W.source e))).level ∧
        ∃ rise : LiveAcceptRankRise W r (W.reverse e) h exchange.testSend accept tag,
          ∃ previous, exchange.testCore = some previous ∧ previous ≠ rise.core ∧
            ∃ p q, W.weight p = previous ∧ W.weight q = rise.core ∧
              ∃ overlap : FirstCoreOverlap W r p q (rise.installation+1),
                overlap.service < accept ∧
                (CompletedJoinGraph W r h).Reachable (W.target e) (W.source overlap.port) ∧
                (CompletedJoinGraph W r h).Reachable (W.target e) (W.target overlap.port) := by
  obtain ⟨ah,rank,overhigh,_⟩ := strict_first_completion_reciprocal_send_has_prior_obstruction
    run distinct onePort hn an fresh event head lower reciprocal forest earlier
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (s := {r.stateAt h (.inl (W.target e)) with inbox := tail})
    (ports := W.incident (W.target e)) (w := W.weight)
    (fun asleep => coreless_level_invariant.stateAt run h _
      (sleeping_core_invariant.stateAt run h _ asleep))
  have completed : JoinCompletedAt W.toLinks r e h :=
    ⟨incoming,t,tail,event,head,Or.inl (by rwa [wakeLevel])⟩
  have forestAtH := forest.anti (branch_graph_mono W run.2 hn.le)
  have prior : ∀ k < h, BoundaryCertificate W r k := fun k kh => earlier k (kh.trans hn)
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (prior k kh).completedInitiate
  have reverseFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have reverseRank : tag = completedLevels W r h (W.source (W.reverse e)) := by
    rw [W.source_reverse]
    exact rank.symm
  have reverseHigh : (r.stateAt h (.inl (W.target (W.reverse e)))).level < tag := by
    rwa [W.target_reverse]
  have noRejection k (kh : k ≤ h) :
      (r.stateAt k (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .rejected := by
    rw [W.source_reverse]
    exact (first_completed_edge_cannot_have_prior_rejection W run distinct
      kh completed fresh forestAtH linked).2
  obtain ⟨stage,sa,action,state,staged,queued,accept,acceptStage,afterAccept,acceptTail,acceptEvent,acceptHead,_,exchange,low,⟨rise⟩⟩ :=
    overhigh_physical_connect_has_live_rank_rise run reciprocal ah reverseRank reverseFresh
      noRejection prior noDrop reverseHigh
  obtain ⟨previous,named,different,p,q,pName,qName,overlap,_,fromSource,toTarget⟩ :=
    rise.has_earlier_overlap_between_distinct_cores run distinct onePort exchange
      (acceptStage.trans (sa.trans ah)) (low.trans_lt reverseHigh) linked noDrop forestAtH
  have earlierOverlap := overlap.before.trans_le (Nat.succ_le_of_lt rise.beforeAccept)
  rw [W.source_reverse] at queued
  have reaches {v} (path : (CompletedJoinGraph W r h).Reachable (W.source (W.reverse e)) v) :
      (CompletedJoinGraph W r h).Reachable (W.target e) v := by
    rw [← W.source_reverse]
    exact path
  have lowAtCut :=
    low.trans_eq (congrArg (fun x => (r.stateAt h (.inl x)).level) (W.target_reverse e))
  exact ⟨ah,stage,sa,action,state,staged,queued,accept,acceptStage,afterAccept,acceptTail,acceptEvent,acceptHead,
    exchange,lowAtCut,
    rise,previous,named,different,p,q,pName,qName,overlap,earlierOverlap,reaches fromSource,reaches toTarget⟩


end DistributedAlgorithms.GHS.Protocol

