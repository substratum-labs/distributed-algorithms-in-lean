import DistributedAlgorithms.IOA.AsyncGHSJoinObstructionReduction
import DistributedAlgorithms.IOA.AsyncGHSSameLevelSearchingDescent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Reduces Case 1 of Component 4 (`counts`) — a searching `Initiate`
serviced at `k` while `i` has a live `testing` slot — under a certified
prefix `earlier : ∀ m < k + 1, BoundaryCertificate W r m` and MST `T`:
either an earlier physical exception holds (installed-level drop `< k + 1`,
lower-tag `Connect` handler, direct `(l, f)` `SettledAbsorption`,
component-attached `SettledAbsorption`, off-core searching wave with rank
rise, or bounded off-core reciprocal rank-rise join), or `i` is in strict
local level lag `(r.stateAt k (.inl i)).level < completedLevels W r k i`
with `(r.stateAt k (.inl i)).level ≤ l ∧ l ≤ completedLevels W r k i`. -/
theorem searching_initiate_live_slot_requires_lag_or_exception
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {k i p l f u tail T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (earlier : ∀ m < k + 1, BoundaryCertificate W r m)
    (forest : (BranchGraph W (r.stateAt (k + 1))).IsAcyclic)
    (kEvent : r.events.get? k = some (.internal i (),u))
    (kHead : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .searching) :: tail) :
    (∃ d < k + 1, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ b < k + 1, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ root absorbed, absorbed < k + 1 ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ q m root absorbed tag core, absorbed < m ∧ m < k + 1 ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r m).Reachable (W.source root) (W.source q)) ∨
    (∃ m < k + 1, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage l f last ∧
      completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) ∨
    (∃ root h j b, h < j ∧ j < b ∧ b < k ∧
      JoinCompletedAt W.toLinks r root h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
      (∀ m, h+1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
        completedLevels W r (h+1) (W.source root)) ∧
      completedLevels W r (h+1) (W.source root) < completedLevels W r (j+1) (W.source root) ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
        let cut := (CompletedJoinGraph W r (j+1)).deleteEdges {s(W.source root,W.target root)}
        (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
        (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) ∨
    ((r.stateAt k (.inl i)).level < completedLevels W r k i ∧
      (r.stateAt k (.inl i)).level ≤ l ∧ l ≤ completedLevels W r k i) := by
  have postEq : r.stateAt (k + 1) = u := by simp only [Path.stateAt,kEvent]
  have postLev : (r.stateAt (k + 1) (.inl i)).level = l := by
    rw [postEq,service_head_effect run.2 kEvent kHead,dispatch_initiate_sets_level]
  by_cases dropHere : l < (r.stateAt k (.inl i)).level
  · exact Or.inl ⟨k,Nat.lt_succ_self k,i,by simpa only [postLev] using dropHere⟩
  have leIn : (r.stateAt k (.inl i)).level ≤ l := Nat.le_of_not_gt dropHere
  have graphUnchanged : CompletedJoinGraph W r (k + 1) = CompletedJoinGraph W r k := by
    rcases completed_join_graph_step W (r := r) (n := k) with unchanged | ⟨e,done,_,_⟩
    · exact unchanged
    · obtain ⟨tag,v,tail',ev',head',_⟩ := done
      have eqAct := (Prod.mk.inj (Option.some.inj (kEvent.symm.trans ev'))).1
      have eqNode : i = W.target e := (PointToPoint.Action.internal.inj eqAct).1
      subst eqNode
      have eqPkt := (Prod.mk.inj (List.cons.inj (kHead.symm.trans head')).1).2
      cases eqPkt
  have rankSame : completedLevels W r (k + 1) i = completedLevels W r k i :=
    congrFun (completedLevels_at_unchanged_graph W graphUnchanged) i
  by_cases overRank : completedLevels W r k i < l
  · have excess : completedLevels W r (k + 1) i < (r.stateAt (k + 1) (.inl i)).level := by
      rw [rankSame,postLev]
      exact overRank
    rcases certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core
        run distinct onePort minimum earlier excess with
      ⟨z,zk,x,dec⟩ | ⟨q,m,root,absorbed,tag,core,absLt,mk,abs,reach⟩ | offCore
    · exact Or.inl ⟨z,zk.trans (Nat.lt_succ_self k),x,dec⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,m,root,absorbed,tag,core,absLt,
        mk.trans (Nat.lt_succ_self k),abs,reach⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCore)))))
  have leRank : l ≤ completedLevels W r k i := Nat.le_of_not_gt overRank
  by_cases lag : (r.stateAt k (.inl i)).level < completedLevels W r k i
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lag,leIn,leRank⟩)))))
  have upperK : (r.stateAt k (.inl i)).level ≤ completedLevels W r k i :=
    (earlier k (Nat.lt_succ_self k)).upper i
  have alignedK : (r.stateAt k (.inl i)).level = completedLevels W r k i :=
    le_antisymm upperK (Nat.le_of_not_gt lag)
  have sameLev : (r.stateAt k (.inl i)).level = l :=
    le_antisymm leIn (leRank.trans_eq alignedK.symm)
  have rankEq : completedLevels W r k i = l := alignedK.symm.trans sameLev
  have posL : 0 < l := by
    obtain ⟨d,_,_,_,_,recv⟩ := inbox_head_occurrence_has_delivery W.toLinks run kHead
    obtain ⟨s,_,_,sent,_⟩ := receive_has_wire_occurrence run recv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hLev,_⟩ := sent_initiate_has_seed run sent
    omega
  rcases aligned_same_level_searching_reinstall_reduces_to_exception
      run distinct onePort forest earlier (Nat.lt_succ_self k) posL kEvent kHead sameLev rankEq with
    drop | ⟨q0,birth,birthLt,cert,stage,stageLt,obs⟩ | lowConnect |
    ⟨m,mLt,core',exc⟩ | settled |
    ⟨m,mLt,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,last,sLtL,lLtM,swr,rankRise | ⟨cert,j,jLt,obs⟩⟩
  · exact Or.inl drop
  · rcases obs.drop_or_settled_absorption run
        (stageLt.trans (cert.beforeDelivery.trans cert.beforeService)) birthLt earlier with
      ⟨z,zb,x,dec⟩ | ⟨m,mLt,root,absorbed,tag,core,absLt,abs,reach⟩
    · exact Or.inl ⟨z,zb.trans birthLt,x,dec⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨W.reverse q0,m,root,absorbed,tag,core,absLt,
        (mLt.trans (stageLt.trans (cert.beforeDelivery.trans cert.beforeService))).trans birthLt,
        abs,reach⟩)))
  · exact Or.inr (Or.inl lowConnect)
  · have mSuccLe : m + 1 ≤ k + 1 := Nat.succ_le_of_lt mLt
    rcases exc.prior_drop_or_connect_obstruction run distinct onePort
        (forest.anti (branch_graph_mono W run.2 mSuccLe))
        (fun a am => earlier a (am.trans_le mSuccLe)) with
      ⟨z,zm,x,dec⟩ | ⟨q,h,a,stage,tag,s,sa,ah,hm,_,cSent,obs⟩
    · exact Or.inl ⟨z,zm.trans_le mSuccLe,x,dec⟩
    · rcases obs.drop_or_settled_absorption run (sa.trans ah) (hm.trans_le mSuccLe) earlier with
        ⟨z,zh,x,dec⟩ | ⟨m',m'Lt,root,absorbed,tag',core',absLt,abs,reach⟩
      · exact Or.inl ⟨z,zh.trans (hm.trans_le mSuccLe),x,dec⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,m',root,absorbed,tag',core',absLt,
          (m'Lt.trans (sa.trans ah)).trans (hm.trans_le mSuccLe),abs,reach⟩)))
  · exact Or.inr (Or.inr (Or.inl settled))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m,mLt,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,last,sLtL,lLtM,swr,rankRise⟩))))
  · have r0Lt : r0 < k + 1 := (r0LtS.trans sLtM).trans mLt
    rcases obs.drop_or_settled_absorption run
        (jLt.trans (cert.beforeDelivery.trans cert.beforeService)) r0Lt earlier with
      ⟨z,zr,x,dec⟩ | ⟨m',m'Lt,root',absorbed,tag',core',absLt,abs,reach⟩
    · exact Or.inl ⟨z,zr.trans r0Lt,x,dec⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨root,m',root',absorbed,tag',core',absLt,
        (m'Lt.trans (jLt.trans (cert.beforeDelivery.trans cert.beforeService))).trans r0Lt,
        abs,reach⟩)))


end DistributedAlgorithms.GHS.Protocol

