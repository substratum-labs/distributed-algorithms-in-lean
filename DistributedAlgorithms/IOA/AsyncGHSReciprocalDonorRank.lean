import DistributedAlgorithms.IOA.AsyncGHSReciprocalCoreBarrier

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The first reciprocal service on a distinct edge either sends from a
higher rank, with an earlier obstruction, or leaves the donor below the
retained birth rank. In the second case an actual later fresh completion
raises the donor through that threshold before the strict absorption. -/
theorem ReciprocalBirthHistory.distinct_root_has_obstruction_or_later_donor_rise
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag core} {crossing : ProbeRankCrossing W r e a k tag}
    {entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core}
    (history : ReciprocalBirthHistory W r crossing entry)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (named : W.weight crossing.port = core)
    (different : W.weight history.root ≠ core)
    (incoming : entry.level = tag+1)
    (retained : completedLevels W r k (W.source e) = tag+1)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    (∃ cert : CertifiedOverlapConnect W r history.root history.first, ∃ h < cert.sendAt,
      JoinLevelObstruction W.toLinks r history.root cert.tag h history.first) ∨
    (∃ h p, history.first < h ∧ h < history.stage ∧
      completedLevels W r h (W.target history.root) < tag+1 ∧
      tag+1 ≤ completedLevels W r (h+1) (W.target history.root) ∧
      JoinCompletedAt W.toLinks r p h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
      Nonempty (CertifiedOverlapConnect W r p h)) := by
  classical
  let root := history.root
  let first := history.first
  let stage := history.stage
  let low := history.absorption.incomingLevel
  let threshold := tag+1
  have below : low < threshold := history.absorption.lower.trans_eq incoming
  have stageBefore := history.beforeWave.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  have stageForest := forest.anti (branch_graph_mono W run.2 stageBefore.le)
  have prefixCert : ∀ h < stage, BoundaryCertificate W r h :=
    fun h hh => earlier h (hh.trans stageBefore)
  by_cases hot : low < completedLevels W r first (W.source root)
  · exact Or.inl (history.absorption.higher_reciprocal_first_completion_has_prior_obstruction
      run distinct onePort history.completed history.beforeAbsorption history.fresh hot stageForest prefixCert)
  have firstValue : completedLevels W r (first+1) (W.target root) =
      joinedLevel (completedLevels W r first (W.source root)) low := by
    rw [completedLevels_at_fresh_join W history.completed history.fresh, joinedLevels,
      ite_eq_left (Or.inr (Reachable.refl _)), history.donorRank]
  have afterFirst : completedLevels W r (first+1) (W.target root) < threshold := by
    by_contra! reaches
    by_cases equal : completedLevels W r first (W.source root) = low
    · have equalsThreshold : low+1 = threshold := by
        rw [firstValue, joinedLevel, ite_eq_left equal, equal] at reaches
        exact le_antisymm (Nat.succ_le_of_lt below) reaches
      have otherBirth : CompletedRankOrigin W r root first threshold :=
        ⟨history.completed,history.fresh,equal.trans history.donorRank.symm,
          equalsThreshold.symm.trans (congrArg (·+1) equal.symm)⟩
      have awake : (r.stateAt stage (.inl (W.source root))).phase ≠ .asleep := by
        rw [(history.absorption.settled_and_reciprocal run).1]
        decide
      have rootName : (r.stateAt stage (.inl (W.source root))).core = some core := by
        change (r.stateAt history.stage (.inl (W.source history.root))).core = some core
        have awake' : (r.stateAt history.stage (.inl (W.source history.root))).phase ≠ .asleep := awake
        simpa [wake,awake'] using history.absorption.wokenCore
      obtain ⟨p,pName,_,toSource,toTarget⟩ :=
        stored_core_in_completed_component W run
          (fun h hh => (earlier h (hh.trans stageBefore)).completedInitiate) rootName
      have graphEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
        (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
      have sameEdge : s(W.source p,W.target p) = s(W.source crossing.port,W.target crossing.port) := by
        apply distinct (graphEdge p) (graphEdge crossing.port)
        simpa only [← W.correct_weight] using pName.trans named.symm
      have rooted : (CompletedJoinGraph W r stage).Reachable (W.source root) (W.source crossing.port) := by
        rcases Sym2.eq_iff.mp sameEdge with ⟨src,_⟩ | ⟨_,dst⟩
        · exact src ▸ toSource
        · exact dst ▸ toTarget
      have afterCrossing : (CompletedJoinGraph W r (crossing.service+1)).Reachable (W.source e)
          (W.source crossing.port) := by
        have grow := completed_join_graph_mono W (r := r) (Nat.le_succ crossing.service)
        rcases crossing.attached with source | target
        · exact source.symm.mono grow
        · exact (target.symm.mono grow).trans (birth.edge_after (Nat.lt_succ_self _)).symm.reachable
      have fromProbe := afterCrossing.mono
        (completed_join_graph_mono W (Nat.succ_le_of_lt crossing.beforeInstall))
      have fromRoot := rooted.mono (completed_join_graph_mono W stageBefore.le)
      obtain ⟨_,id⟩ := completed_rank_origin_unique run forest retained birth crossing.beforeInstall
        otherBirth (history.beforeAbsorption.trans stageBefore) fromProbe (fromProbe.trans fromRoot.symm)
      have nameMatches : W.weight root = core := id ▸ named
      exact different nameMatches
    · rw [firstValue, joinedLevel, ite_eq_right equal, max_eq_right (Nat.le_of_not_gt hot)] at reaches
      exact (Nat.not_le_of_lt below) reaches
  have stageValue : threshold ≤ completedLevels W r stage (W.target root) := by
    have atRoot : threshold ≤ completedLevels W r stage (W.source root) :=
      incoming.symm.trans_le ((history.absorption.root_level run).symm.trans_le
        ((earlier stage stageBefore).upper (W.source root)))
    have joined : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root) :=
      Or.inl ⟨root,rfl,rfl,first,history.beforeAbsorption,history.completed⟩
    exact atRoot.trans_eq (completedLevels_eq_of_reachable W joined.reachable)
  let reached (h : Nat) := first+1 ≤ h ∧ threshold ≤ completedLevels W r h (W.target root)
  have existsReached : ∃ h, reached h := ⟨stage,Nat.succ_le_of_lt history.beforeAbsorption,stageValue⟩
  have found := Nat.find_spec existsReached
  have byStage := Nat.find_min' existsReached
    (show reached stage from ⟨Nat.succ_le_of_lt history.beforeAbsorption,stageValue⟩)
  have strictly : first+1 < Nat.find existsReached := by
    apply lt_of_le_of_ne found.1
    intro eq
    exact Nat.not_le_of_lt afterFirst (eq.symm ▸ found.2)
  obtain ⟨h,step⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find existsReached ≠ 0)
  have hs : h < stage := by omega
  have prior : completedLevels W r h (W.target root) < threshold := by
    by_contra! high
    exact Nat.find_min existsReached (by omega : h < Nat.find existsReached)
      ⟨by omega,high⟩
  have next : threshold ≤ completedLevels W r (h+1) (W.target root) := by
    change threshold ≤ completedLevels W r h.succ (W.target root)
    rw [← step]
    exact found.2
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨p,done,fresh,_⟩
  · rw [completedLevels_at_unchanged_graph W unchanged] at next
    exact (Nat.not_le_of_lt prior next).elim
  · exact Or.inr ⟨h,p,by omega,hs,prior,next,done,fresh,
      certified_first_physical_connect run distinct onePort hs done fresh stageForest prefixCert⟩


end DistributedAlgorithms.GHS.Protocol

