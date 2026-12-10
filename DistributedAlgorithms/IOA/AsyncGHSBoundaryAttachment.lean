import DistributedAlgorithms.IOA.AsyncGHSBranchMstStep

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A later boundary port can get its lower bound from a historical
probe in the winning comparison, or across an attachment edge.
The latter cases use the independent singleton or earlier cut
minimum of the attached side. -/
inductive ConnectBoundaryEvidence (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (j : Nat) (root : Node) (k : Nat) (peer : Node) (a : Nat) : Port → Prop
  | reported {e p h b}
      (exchange : AcceptExchange W.toLinks r b (W.source e) p)
      (probeBefore : exchange.probeService < h)
      (historical : h ≤ j)
      (outside : ¬ (BranchGraph W (r.stateAt h)).Reachable (W.source e) (W.target e))
      (value : ReportContribution W.toLinks r (W.weight p) root k ∨
        ReportContribution W.toLinks r (W.weight p) peer a) :
      ConnectBoundaryEvidence W r j root k peer a e
  | wakeAttachment {e p h tag}
      (earlier : h < j)
      (woke : WakeConnect (W.incident (W.source e)) W.weight (r.stateAt h (.inl (W.source e))) p tag)
      (attachment : ConnectBoundaryEvidence W r j root k peer a (W.reverse p)) :
      ConnectBoundaryEvidence W r j root k peer a e
  | fragmentAttachment {e p h otherRoot}
      (earlier : h < j)
      (cut : LightestOutgoingAt W r h otherRoot p)
      (inside : (BranchGraph W (r.stateAt h)).Reachable otherRoot (W.source e))
      (outside : ¬ (BranchGraph W (r.stateAt h)).Reachable otherRoot (W.target e))
      (attachment : ConnectBoundaryEvidence W r j root k peer a (W.reverse p)) :
      ConnectBoundaryEvidence W r j root k peer a e

/-- The lower bound transfers through a finite attachment witness.
No new direct Report contribution is needed on the attached side. -/
theorem ConnectBoundaryEvidence.weight_lower_bound
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j root k peer a q selected}
    (evidence : ConnectBoundaryEvidence W r j root k peer a q)
    (localBound : candidateWeight (some (W.weight selected)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (peerBound : candidateWeight (some (W.weight selected)) ≤
      candidateWeight (r.stateAt a (.inl peer)).bestWeight) :
    W.weight selected ≤ W.weight q := by
  induction evidence with
  | @reported e p h b exchange probeBefore historical outside value =>
    have comparison := exchange.outgoing_weight_bound W run distinct probeBefore e rfl outside
    rcases value with own | remote
    · exact (WithTop.coe_le_coe.mp (localBound.trans (own.minimum_le run))).trans comparison
    · exact (WithTop.coe_le_coe.mp (peerBound.trans (remote.minimum_le run))).trans comparison
  | @wakeAttachment e p h tag earlier woke attachment ih =>
    have attached := least_spec W.weight woke.2.1
    have minimal := attached.2 e ((W.incident_exact _ _).mpr rfl)
    rw [W.weight_reverse] at ih
    exact ih.trans minimal
  | @fragmentAttachment e p h otherRoot earlier cut inside outside attachment ih =>
    have adjacent : W.graph.Adj (W.source e) (W.target e) := (W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩
    have smaller := cut.2.2.2 _ _ inside outside adjacent
    have minimal : W.weight p ≤ W.weight e := by simpa only [W.correct_weight] using smaller
    rw [W.weight_reverse] at ih
    exact ih.trans minimal

/-- Coverage can use historical reports or certified attachments on
each current boundary port. This admits a newly included node that
has not yet contributed a Report to the winning comparison. -/
def WinningConnectAttachmentCoverage (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (j : Nat) (root : Node) (k : Nat) (peer : Node) (a : Nat) : Prop :=
  ∀ e, (BranchGraph W (r.stateAt j)).Reachable root (W.source e) →
    ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) →
    ConnectBoundaryEvidence W r j root k peer a e

/-- With attachment-aware coverage, the selected port is lightest
on the current marked component boundary. -/
theorem winning_connect_lightest_of_attachment_coverage
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j root k peer a e}
    (inside : (BranchGraph W (r.stateAt j)).Reachable root (W.source e))
    (outside : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e))
    (selected : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (wins : candidateWeight (r.stateAt k (.inl root)).bestWeight <
      candidateWeight (r.stateAt a (.inl peer)).bestWeight)
    (coverage : WinningConnectAttachmentCoverage W r j root k peer a) :
    LightestOutgoingAt W r j root e := by
  refine ⟨inside,outside,(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,?_⟩
  intro x y inCut outCut edge
  obtain ⟨q,source,target⟩ := (W.adjacent_iff x y).1 edge
  have evidence := coverage q (source.symm ▸ inCut) (target.symm ▸ outCut)
  have bound := evidence.weight_lower_bound W run distinct selected (selected.trans wins.le)
  rwa [W.correct_weight,W.correct_weight,source,target] at bound


end DistributedAlgorithms.GHS.Protocol

