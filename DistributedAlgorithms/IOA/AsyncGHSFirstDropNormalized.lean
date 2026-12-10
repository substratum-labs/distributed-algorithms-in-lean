import DistributedAlgorithms.IOA.AsyncGHSFirstDropDescent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Unifies both branches of `first_level_drop_has_fitted_overlap_history`
by applying `FirstCoreOverlap.fitting_service_is_absorption_or_equal_rank_birth`
to the direct fitting case as well. Every first installed-level drop
before a certified boundary therefore exposes a fitting earlier
`FirstCoreOverlap` whose certified `Connect` is either a strict
absorption (`fitted.tag < level(target)` and `completedLevels(source) <
completedLevels(target)`) or an equal-rank core birth
(`CompletedRankOrigin W r terminal.port terminal.service (fitted.tag + 1)`). -/
theorem first_level_drop_has_classified_fitting_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n k i} (earlierDrop : k < n)
    (drop : (r.stateAt (k+1) (.inl i)).level < (r.stateAt k (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ first ≤ k, ∃ node, Nonempty (LevelDropInstallations W.toLinks r node first) ∧
      (∀ m < first, ∀ x, (r.stateAt m (.inl x)).level ≤ (r.stateAt (m+1) (.inl x)).level) ∧
      ∃ c d limit, limit ≤ first ∧
        ∃ terminal : FirstCoreOverlap W r c d limit,
          ∃ fitted : CertifiedOverlapConnect W r terminal.port terminal.service,
            (fitted.tag < (r.stateAt terminal.service (.inl (W.target terminal.port))).level ∧
              completedLevels W r terminal.service (W.source terminal.port) <
                completedLevels W r terminal.service (W.target terminal.port)) ∨
              CompletedRankOrigin W r terminal.port terminal.service (fitted.tag+1) := by
  obtain ⟨first,fk,node,opening,noDrop,h,hf,name,named,different,high,low,highName,lowName,
    overlap,_,_⟩ := drop_before_boundary_has_earlier_core_join run distinct onePort earlierDrop
      drop forest (fun j jn => (earlier j jn).completedInitiate)
  have firstBefore := fk.trans_lt earlierDrop
  have beforeDrop : (BranchGraph W (r.stateAt first)).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 firstBefore.le)
  have prior j (jf : j < first) := earlier j (jf.trans firstBefore)
  have localForest := beforeDrop.anti (branch_graph_mono W run.2 hf)
  obtain ⟨join⟩ := overlap.certified_physical_connect run distinct onePort localForest
    (fun j jh => prior j (jh.trans_le hf))
  by_cases fits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level
  · have classification := overlap.fitting_service_is_absorption_or_equal_rank_birth
      run distinct onePort hf join fits beforeDrop prior noDrop
    exact ⟨first,fk,node,⟨opening⟩,noDrop,high,low,h,hf,overlap,join,classification⟩
  · obtain ⟨c,d,limit,terminal,limitBefore,_,_,_,_,_,fitted,fit⟩ :=
      overlap.overhigh_has_fitting_predecessor_inside_old_source run distinct onePort hf join
        (Nat.lt_of_not_ge fits) beforeDrop prior noDrop
    have limitLe : limit ≤ first := (limitBefore.trans (overlap.before.trans_le hf)).le
    have classification := terminal.fitting_service_is_absorption_or_equal_rank_birth
      run distinct onePort limitLe fitted fit beforeDrop prior noDrop
    exact ⟨first,fk,node,⟨opening⟩,noDrop,c,d,limit,limitLe,terminal,fitted,classification⟩


end DistributedAlgorithms.GHS.Protocol

