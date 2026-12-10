import DistributedAlgorithms.IOA.AsyncGHSSameCoreSettledRelay
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A drop on any process in the certified prefix yields the first
actual network-wide drop and an even earlier joining service between
the core of the stale incoming packet and the higher local core. -/
theorem drop_before_boundary_has_earlier_core_join
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n k i} (earlierDrop : k < n)
    (drop : (r.stateAt (k+1) (.inl i)).level < (r.stateAt k (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    ∃ first ≤ k, ∃ node, ∃ opening : LevelDropInstallations W.toLinks r node first,
      (∀ h < first, ∀ p, (r.stateAt h (.inl p)).level ≤ (r.stateAt (h+1) (.inl p)).level) ∧
      ∃ h ≤ first, ∃ name, (r.stateAt h (.inl node)).core = some name ∧
        name ≠ opening.incoming.core ∧
        ∃ high low, W.weight high = name ∧ W.weight low = opening.incoming.core ∧
          ∃ overlap : FirstCoreOverlap W r high low h,
            overlap.service < first ∧
            (opening.incoming.sentAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source low) (W.target low)) := by
  classical
  let Drops j := ∃ node : Node, (r.stateAt (j+1) (.inl node)).level < (r.stateAt j (.inl node)).level
  have hasDrop : ∃ j, Drops j := ⟨k,i,drop⟩
  let first := Nat.find hasDrop
  have byGiven : first ≤ k := Nat.find_min' hasDrop ⟨i,drop⟩
  have firstBefore := byGiven.trans_lt earlierDrop
  have nondecreasing (h : Nat) (prior : h < first) (node : Node) :
      (r.stateAt h (.inl node)).level ≤ (r.stateAt (h+1) (.inl node)).level :=
    Nat.le_of_not_gt (fun bad => (Nat.find_min hasDrop prior) ⟨node,bad⟩)
  obtain ⟨node,lower⟩ := Nat.find_spec hasDrop
  obtain ⟨opening⟩ := level_drop_has_ordered_installations run lower
  obtain ⟨h,_,hf,_,name,named,different,high,low,highWeight,lowWeight,overlap,containsLow,_⟩ :=
    opening.first_drop_has_prior_core_join W run distinct onePort
      (forest.anti (branch_graph_mono W run.2 firstBefore.le))
      (fun a af => linked a (af.trans firstBefore)) nondecreasing
  exact ⟨first,byGiven,node,opening,nondecreasing,h,hf,name,named,different,
    high,low,highWeight,lowWeight,overlap,overlap.before.trans_le hf,containsLow⟩


end DistributedAlgorithms.GHS.Protocol

