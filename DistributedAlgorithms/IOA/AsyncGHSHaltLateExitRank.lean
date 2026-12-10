import DistributedAlgorithms.IOA.AsyncGHSHaltUnmarkedCut
import DistributedAlgorithms.IOA.AsyncGHSProbeCoreJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The first late attachment of a lightest remaining exit is lighter
than that exit whenever the new owner comes from a side whose minimum
cut was certified. Otherwise a lower-rank Connect came from the
halted side into the higher-rank side already containing the owner. -/
theorem HaltReportTrace.late_minimum_exit_attachment_weight_or_strict_rank
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n} (trace : HaltReportTrace W r i h)
    (late : trace.HasLateMinimumExit n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k < n, BoundaryCertificate W r k) :
    ∃ q j e, min trace.localInstall.installation trace.peerInstall.installation ≤ j ∧ j < n ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source q) (W.target q) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
      (W.weight e < W.weight q ∨
        ((CompletedJoinGraph W r j).Reachable i (W.source e) ∧
          (CompletedJoinGraph W r j).Reachable (W.target e) (W.source q) ∧
          completedLevels W r j (W.source e) < completedLevels W r j (W.target e))) := by
  obtain ⟨q,exit,within,j,e,after,jn,completed,fresh,notBefore,sides⟩ := late
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort jn completed fresh forest certified
  have joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,j,jn,completed⟩
  have inGraph (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
    (W.adjacent_iff _ _).mpr ⟨p,rfl,rfl⟩
  have differs : W.weight e ≠ W.weight q := by
    intro weight
    have same := distinct (inGraph e) (inGraph q) (by simpa only [← W.correct_weight] using weight)
    exact exit.2.1 ((adj_congr_of_sym2 _ same).mp joined).reachable
  have outside {x} (link : (CompletedJoinGraph W r j).Reachable x (W.source q)) :
      ¬ (CompletedJoinGraph W r j).Reachable x (W.target q) := by
    intro crossed
    exact exit.2.1 ((link.symm.trans crossed).mono (completed_join_graph_mono W jn.le))
  refine ⟨q,j,e,after,jn,exit,within,completed,fresh,notBefore,?_⟩
  rcases sides with ⟨haltSide,lateSide⟩ | ⟨_,lateSide⟩
  · by_cases lower : completedLevels W r j (W.target e) ≤ completedLevels W r j (W.source e)
    · have weightOrder := (cert.completedCut.2 lower).2.2 _ _ lateSide (outside lateSide) exit.1
      exact Or.inl (Nat.lt_of_le_of_ne
        (by simpa only [W.correct_weight,Sym2.eq_swap] using weightOrder) differs)
    · exact Or.inr ⟨haltSide,lateSide,Nat.lt_of_not_ge lower⟩
  · have weightOrder := cert.minimum.2.2 _ _ lateSide (outside lateSide) exit.1
    exact Or.inl (Nat.lt_of_le_of_ne (by simpa only [W.correct_weight] using weightOrder) differs)

/-- After the actual parent Report halts this node, no handler in
its remaining history can change the installed tag. -/
theorem HaltReportTrace.installed_level_preserved_after_halt
    (run : r.IsExecution (network W.toLinks)) {i h n}
    (trace : HaltReportTrace W r i h) (later : h ≤ n) :
    (r.stateAt n (.inl i)).level = (r.stateAt h (.inl i)).level := by
  refine (metadata_preserved_without_installation run later ?_).2.1
  intro j hj jn t p l f mode tail event head
  rcases hj.eq_or_lt with equal | after
  · subst j
    obtain ⟨labels,headAtHalt⟩ := trace.labeledHead
    have raw := (inbox_occurrences_erase W.toLinks run i h).symm
    rw [headAtHalt,List.map_cons] at raw
    have clash := congrArg Prod.snd (List.cons.inj (raw.symm.trans head)).1
    cases clash
  · exact trace.no_later_handler run after t event

/-- At an aligned observation the heavier late attachment predates
the local parent installation. The retained installed tag was already
bounded by the logical rank at that exact handler. -/
theorem HaltReportTrace.late_minimum_exit_is_lighter_or_attached_before_local_installation
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n} (trace : HaltReportTrace W r i h)
    (late : trace.HasLateMinimumExit n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (observed : h ≤ n)
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i) :
    ∃ q j e, min trace.localInstall.installation trace.peerInstall.installation ≤ j ∧ j < n ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source q) (W.target q) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
      (W.weight e < W.weight q ∨ j < trace.localInstall.installation) := by
  obtain ⟨q,j,e,after,jn,exit,within,completed,fresh,notBefore,lighter | ⟨inside,_,rank⟩⟩ :=
    trace.late_minimum_exit_attachment_weight_or_strict_rank run distinct onePort late forest
      (fun k kn => certified k kn.le)
  · exact ⟨q,j,e,after,jn,exit,within,completed,fresh,notBefore,.inl lighter⟩
  refine ⟨q,j,e,after,jn,exit,within,completed,fresh,notBefore,.inr ?_⟩
  by_contra! afterInstall
  have nextBefore : trace.localInstall.installation + 1 ≤ n :=
    (Nat.succ_le_of_lt trace.localInstall.installedBeforeObservation).trans observed
  have old := trace.localInstall.tag_le_rank_at_handler run ((certified _ nextBefore).upper _)
  rw [trace.owner] at old
  have upper := old.trans (completedLevels_mono W afterInstall i)
  have rise : completedLevels W r j i < completedLevels W r (j+1) i := by
    rw [completedLevels_at_fresh_join W completed fresh]
    unfold joinedLevels joinedLevel
    rw [ite_eq_left (Or.inl inside.symm),ite_eq_right rank.ne,max_eq_right rank.le]
    exact (completedLevels_eq_of_reachable W inside).trans_lt rank
  have impossible := (upper.trans_lt rise).trans_le (completedLevels_mono W jn i)
  rw [← trace.installed_level_preserved_after_halt run observed,aligned] at impossible
  exact (Nat.lt_irrefl _) impossible

/-- At an aligned later observation, the halt's own tag cannot be
the lagging one. Remaining obstructions have an exact peer or
parent history, or a late exit with the refined weight bound. -/
theorem HaltReportTrace.aligned_unmarked_observation_has_refined_obstruction
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n i} (trace : HaltReportTrace W r i h)
    (observed : h ≤ n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (unmarked : ∀ q, (CompletedJoinGraph W r n).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) →
      ¬ HasBranch (r.stateAt n) (W.source q) q)
    (incomplete : ¬ (CompletedJoinGraph W r n).Preconnected) :
    trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory ∨
      ∃ q j e, min trace.localInstall.installation trace.peerInstall.installation ≤ j ∧ j < n ∧
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source q) (W.target q) ∧
        (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
        JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
        (W.weight e < W.weight q ∨ j < trace.localInstall.installation) := by
  have upper : completedLevels W r h i ≤ (r.stateAt h (.inl i)).level := by
    rw [← trace.installed_level_preserved_after_halt run observed,aligned]
    exact completedLevels_mono W observed _
  rcases trace.unmarked_incomplete_halt_has_precise_obstruction run networkConnected distinct onePort
    observed (forest.anti (branch_graph_mono W run.2 observed)) (fun k kh => certified k (kh.trans observed))
    unmarked incomplete with localLag | peerLag | localException | peerException | late
  · rcases localLag with old | ⟨j,_,jh,_,rise,_⟩
    · rw [trace.owner] at old
      exact (Nat.not_lt_of_ge ((completedLevels_mono W trace.localInstall.installedBeforeObservation.le _).trans upper) old).elim
    · rw [trace.owner] at rise
      exact (Nat.not_lt_of_ge ((completedLevels_mono W jh _).trans upper) rise).elim
  · exact Or.inl peerLag
  · exact Or.inr (Or.inl localException)
  · exact Or.inr (Or.inr (Or.inl peerException))
  · exact Or.inr (Or.inr (Or.inr
      (trace.late_minimum_exit_is_lighter_or_attached_before_local_installation run distinct onePort late
        forest certified observed aligned)))


end DistributedAlgorithms.GHS.Protocol

