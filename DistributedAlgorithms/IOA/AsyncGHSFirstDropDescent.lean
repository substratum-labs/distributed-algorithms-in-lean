import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapOldSide

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An overlap with an over-high physical request precedes the first
drop only through a fitting overlap strictly earlier in the source's
old component. Both endpoints are separated from the destination. -/
theorem FirstCoreOverlap.overhigh_has_fitting_predecessor_inside_old_source
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n bound p q} (bn : bound ≤ n)
    (outer : FirstCoreOverlap W r p q bound)
    (join : CertifiedOverlapConnect W r outer.port outer.service)
    (tooHigh : (r.stateAt outer.service (.inl (W.target outer.port))).level < join.tag)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (noDrop : ∀ k < n, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    ∃ c d limit, ∃ terminal : FirstCoreOverlap W r c d limit,
      limit < outer.service ∧ terminal.service < outer.service ∧
      (CompletedJoinGraph W r outer.service).Reachable (W.source outer.port) (W.source terminal.port) ∧
      (CompletedJoinGraph W r outer.service).Reachable (W.source outer.port) (W.target terminal.port) ∧
      ¬ (CompletedJoinGraph W r outer.service).Reachable (W.target outer.port) (W.source terminal.port) ∧
      ¬ (CompletedJoinGraph W r outer.service).Reachable (W.target outer.port) (W.target terminal.port) ∧
      ∃ fitted : CertifiedOverlapConnect W r terminal.port terminal.service,
        fitted.tag ≤ (r.stateAt terminal.service (.inl (W.target terminal.port))).level := by
  have sn := outer.before.trans_le bn
  have forestAtService := forest.anti (branch_graph_mono W run.2 sn.le)
  have prior k (ks : k < outer.service) := earlier k (ks.trans sn)
  have monotone k (ks : k < outer.service) := noDrop k (ks.trans sn)
  obtain ⟨stage,sa,_,_,_,_,accept,acceptStage,_,_,_,_,_,exchange,low,⟨rise⟩⟩ :=
    join.overhigh_before_drop_has_live_rank_rise run distinct outer.completed outer.fresh
      forestAtService prior monotone tooHigh
  have acceptBefore := acceptStage.trans (sa.trans (join.beforeDelivery.trans join.beforeService))
  obtain ⟨_,_,_,p',q',_,_,inner,innerBefore,inside,_⟩ :=
    rise.has_earlier_overlap_between_distinct_cores run distinct onePort exchange acceptBefore
      (low.trans_lt tooHigh) (fun k ks => (prior k ks).completedInitiate) monotone forestAtService
  have riseBefore := (Nat.succ_le_of_lt rise.beforeAccept).trans_lt acceptBefore
  obtain ⟨c,d,limit,terminal,limitBefore,terminalBefore,toSource,toTarget,fitted,fit⟩ :=
    inner.has_fitting_earlier_service run distinct onePort riseBefore.le forestAtService prior monotone
  have lift := completed_join_graph_mono W (Nat.succ_le_of_lt innerBefore) (r := r)
  have fromSource := inside.trans (toSource.mono lift)
  have fromTarget := inside.trans (toTarget.mono lift)
  exact ⟨c,d,limit,terminal,limitBefore.trans_lt riseBefore,terminalBefore.trans_lt innerBefore,
    fromSource,fromTarget,
    fun path => outer.separate (fromSource.trans path.symm),
    fun path => outer.separate (fromTarget.trans path.symm),fitted,fit⟩

/-- The first physical level drop has a prior core overlap. If that
overlap's actual request does not fit, the earlier fitting event
takes place strictly inside its source component before it joined. -/
theorem first_level_drop_has_fitted_overlap_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n k i} (earlierDrop : k < n)
    (drop : (r.stateAt (k+1) (.inl i)).level < (r.stateAt k (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ first ≤ k, ∃ node, ∃ opening : LevelDropInstallations W.toLinks r node first,
      ∃ h ≤ first, ∃ name, (r.stateAt h (.inl node)).core = some name ∧
        name ≠ opening.incoming.core ∧
        ∃ high low, W.weight high = name ∧ W.weight low = opening.incoming.core ∧
          ∃ overlap : FirstCoreOverlap W r high low h,
            (opening.incoming.sentAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source low) (W.target low)) ∧
            ∃ join : CertifiedOverlapConnect W r overlap.port overlap.service,
              join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level ∨
              ∃ c d limit, ∃ terminal : FirstCoreOverlap W r c d limit,
                limit < overlap.service ∧ terminal.service < overlap.service ∧
                (CompletedJoinGraph W r overlap.service).Reachable
                  (W.source overlap.port) (W.source terminal.port) ∧
                (CompletedJoinGraph W r overlap.service).Reachable
                  (W.source overlap.port) (W.target terminal.port) ∧
                ¬ (CompletedJoinGraph W r overlap.service).Reachable
                  (W.target overlap.port) (W.source terminal.port) ∧
                ¬ (CompletedJoinGraph W r overlap.service).Reachable
                  (W.target overlap.port) (W.target terminal.port) ∧
                ∃ fitted : CertifiedOverlapConnect W r terminal.port terminal.service,
                  (fitted.tag < (r.stateAt terminal.service (.inl (W.target terminal.port))).level ∧
                    completedLevels W r terminal.service (W.source terminal.port) <
                      completedLevels W r terminal.service (W.target terminal.port)) ∨
                    CompletedRankOrigin W r terminal.port terminal.service (fitted.tag+1) := by
  obtain ⟨first,fk,node,opening,noDrop,h,hf,name,named,different,high,low,highName,lowName,
    overlap,_,lowPresent⟩ := drop_before_boundary_has_earlier_core_join run distinct onePort earlierDrop
      drop forest (fun j jn => (earlier j jn).completedInitiate)
  have firstBefore := fk.trans_lt earlierDrop
  have beforeDrop : (BranchGraph W (r.stateAt first)).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 firstBefore.le)
  have prior j (jf : j < first) := earlier j (jf.trans firstBefore)
  have localForest := beforeDrop.anti (branch_graph_mono W run.2 hf)
  obtain ⟨join⟩ := overlap.certified_physical_connect run distinct onePort localForest
    (fun j jh => prior j (jh.trans_le hf))
  refine ⟨first,fk,node,opening,h,hf,name,named,different,high,low,highName,lowName,
    overlap,lowPresent,join,?_⟩
  by_cases fits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level
  · exact Or.inl fits
  · obtain ⟨c,d,limit,terminal,limitBefore,when,fromSource,toTarget,separateSource,separateTarget,fitted,fit⟩ :=
      overlap.overhigh_has_fitting_predecessor_inside_old_source run distinct onePort hf join
        (Nat.lt_of_not_ge fits) beforeDrop prior noDrop
    have classification := terminal.fitting_service_is_absorption_or_equal_rank_birth run distinct onePort
      (limitBefore.trans (overlap.before.trans_le hf)).le fitted fit beforeDrop prior noDrop
    exact Or.inr ⟨c,d,limit,terminal,limitBefore,when,fromSource,toTarget,separateSource,separateTarget,
      fitted,classification⟩


end DistributedAlgorithms.GHS.Protocol

