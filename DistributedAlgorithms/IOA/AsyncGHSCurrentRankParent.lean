import DistributedAlgorithms.IOA.AsyncGHSInstalledLogicalCoreMatch
import DistributedAlgorithms.IOA.AsyncGHSSearchingReciprocalRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The current-rank handler installs a logical parent or a core peer,
unless its name has an earlier exception or its off-core wave uses a
previously completed link with rank growth or an older obstruction. -/
theorem current_rank_initiate_parent_or_protocol_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f m t tail core birth}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (logical : LogicalParticipationCore W r n i core birth)
    (incoming : l = completedLevels W r n i)
    (forest : (BranchGraph W (r.stateAt (n+1))).IsAcyclic)
    (earlier : ∀ k < n+1, BoundaryCertificate W r k) :
    (t (.inl i)).parent = some p ∧
      (logicalCoreChild (CompletedJoinGraph W r n) (W.source core) (W.target core) (W.target p) i ∨
        s(W.target p,i) = s(W.source core,W.target core) ∨
        CoreRankOriginException W r (n+1) f l ∨
        ∃ root stage h, h < stage ∧ stage < n ∧ W.weight root ≠ f ∧
          JoinCompletedAt W.toLinks r root h ∧
          ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
          ((m = .settled ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f)) ∨
            (m = .searching ∧ ∃ last, stage < last ∧ last < n ∧ SearchingWaveRoot W r root stage l f last)) ∧
          (completedLevels W r (h+1) (W.source root) < completedLevels W r n (W.source root) ∨
            ∃ cert : CertifiedOverlapConnect W r root h, ∃ j < cert.sendAt,
              JoinLevelObstruction W.toLinks r root cert.tag j h)) := by
  have parent : (t (.inl i)).parent = some p := by
    rw [service_head_effect run.2 event head, dispatch_initiate_sets_parent]
  refine ⟨parent,?_⟩
  rcases current_rank_initiate_installs_logical_core_or_exception run distinct onePort
    event head logical incoming forest earlier with named | exception
  · have preForest := forest.anti (branch_graph_mono W run.2 (Nat.le_succ n))
    have priorCerts : ∀ k < n, BoundaryCertificate W r k := fun k kn => earlier k (kn.trans (Nat.lt_succ_self _))
    cases m
    case settled =>
      obtain ⟨_,_,child | peer | ⟨root,stage,old,absorption,offCore,h,hstage,join,fresh,residual⟩⟩ :=
        matched_settled_parent_or_reciprocal_rank_history run distinct onePort event head logical named preForest priorCerts
      · exact Or.inl child
      · exact Or.inr (Or.inl peer)
      · exact Or.inr (Or.inr (Or.inr
          ⟨root,stage,h,hstage,old,offCore,join,fresh,Or.inl ⟨rfl,absorption⟩,residual⟩))
    case searching =>
      have linked : InitiatesUseCompletedLinks W r n := fun k kn => (priorCerts k kn).completedInitiate
      have completedForest := preForest.anti (completed_join_graph_le_branch W run n)
      obtain ⟨_,_,child | peer | ⟨root,stage,last,lastn,stageLast,origin,offCore,completed,sameComponent⟩⟩ :=
        searching_installation_has_logical_parent_or_prior_join run distinct onePort
          event head logical named linked completedForest
      · exact Or.inl child
      · exact Or.inr (Or.inl peer)
      · have old := stageLast.trans lastn
        obtain ⟨h,hstage,join,fresh,residual⟩ :=
          origin.off_core_reciprocal_has_rank_rise_or_obstruction run distinct onePort
            offCore completed old (logical.along_component sameComponent)
            (fun eq => offCore (eq.trans named)) preForest priorCerts
        exact Or.inr (Or.inr (Or.inr ⟨root,stage,h,hstage,old,offCore,join,fresh,
          Or.inr ⟨rfl,last,stageLast,lastn,origin⟩,residual⟩))
  · exact Or.inr (Or.inr (Or.inl exception))


end DistributedAlgorithms.GHS.Protocol

