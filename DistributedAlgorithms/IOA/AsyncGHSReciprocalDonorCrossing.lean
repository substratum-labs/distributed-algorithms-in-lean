import DistributedAlgorithms.IOA.AsyncGHSReciprocalDeferralWindow

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem ProbeRankCrossing.birth_reachable_at_install
    {e a k tag} (crossing : ProbeRankCrossing W r e a k tag) :
    (CompletedJoinGraph W r k).Reachable (W.source e) (W.source crossing.port) := by
  have grow := completed_join_graph_mono W (r := r) crossing.beforeInstall.le
  rcases crossing.attached with source | target
  · exact source.symm.mono grow
  · have edge : (CompletedJoinGraph W r k).Adj
      (W.source crossing.port) (W.target crossing.port) :=
      Or.inl ⟨crossing.port,rfl,rfl,crossing.service,crossing.beforeInstall,crossing.completed⟩
    exact (target.symm.mono grow).trans edge.symm.reachable

private theorem ReciprocalBirthHistory.donor_in_probe_component
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e a k tag core} {crossing : ProbeRankCrossing W r e a k tag}
    {entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core}
    (history : ReciprocalBirthHistory W r crossing entry)
    (name : W.weight crossing.port = core)
    (linked : InitiatesUseCompletedLinks W r k) :
    (CompletedJoinGraph W r k).Reachable (W.source e) (W.target history.root) := by
  have stageBefore := history.beforeWave.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  have awake : (r.stateAt history.stage (.inl (W.source history.root))).phase ≠ .asleep := by
    rw [(history.absorption.settled_and_reciprocal run).1]
    decide
  have installed : (r.stateAt history.stage (.inl (W.source history.root))).core = some core := by
    simpa [wake,awake] using history.absorption.wokenCore
  obtain ⟨p,pName,_,pSource,pTarget⟩ :=
    stored_core_in_completed_component W run (fun j hj => linked j (hj.trans stageBefore)) installed
  have graphEdge (port : Port) : s(W.source port,W.target port) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨port,rfl,rfl⟩
  have sameEdge : s(W.source p,W.target p) = s(W.source crossing.port,W.target crossing.port) := by
    apply distinct (graphEdge p) (graphEdge crossing.port)
    simpa only [← W.correct_weight] using pName.trans name.symm
  have rootPath : (CompletedJoinGraph W r history.stage).Reachable (W.source history.root)
      (W.source crossing.port) := by
    rcases Sym2.eq_iff.mp sameEdge with ⟨source,_⟩ | ⟨_,target⟩
    · exact source ▸ pSource
    · exact target ▸ pTarget
  have rootEdge : (CompletedJoinGraph W r k).Adj (W.source history.root) (W.target history.root) :=
    Or.inl ⟨history.root,rfl,rfl,history.first,history.beforeAbsorption.trans stageBefore,history.completed⟩
  exact crossing.birth_reachable_at_install.trans
    ((rootPath.mono (completed_join_graph_mono W stageBefore.le)).symm.trans rootEdge.reachable)

/-- The additional rank-raising completion either is the original birth
or attaches a lower-ranked component to the original birth component.
If the higher component sends the Connect, it has an earlier routing
obstruction. -/
inductive RetainedDonorCrossingCase (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) {e a k tag}
    (crossing : ProbeRankCrossing W r e a k tag) {p h}
    (cert : CertifiedOverlapConnect W r p h) (donor : Node) : Prop where
  | sameBirth (atBirth : h = crossing.service) (port : p = crossing.port)
  | attachesToBirth (older : crossing.service < h)
      (lowSide : (CompletedJoinGraph W r h).Reachable (W.source p) donor)
      (highSide : (CompletedJoinGraph W r h).Reachable (W.target p) (W.source crossing.port))
      (retains : completedLevels W r h (W.target p) = tag+1)
  | priorObstruction (older : crossing.service < h)
      (lowSide : (CompletedJoinGraph W r h).Reachable (W.target p) donor)
      (highSide : (CompletedJoinGraph W r h).Reachable (W.source p) (W.source crossing.port))
      {j} (prior : j < cert.sendAt)
      (obstruction : JoinLevelObstruction W.toLinks r p cert.tag j h)

theorem ReciprocalBirthHistory.classify_retained_donor_crossing
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag core} {crossing : ProbeRankCrossing W r e a k tag}
    {entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core}
    (history : ReciprocalBirthHistory W r crossing entry)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (named : W.weight crossing.port = core)
    (retained : completedLevels W r k (W.source e) = tag+1)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ j < k, BoundaryCertificate W r j)
    {h p} (before : h < k)
    (low : completedLevels W r h (W.target history.root) < tag+1)
    (rise : tag+1 ≤ completedLevels W r (h+1) (W.target history.root))
    (done : JoinCompletedAt W.toLinks r p h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p))
    (cert : CertifiedOverlapConnect W r p h) :
    RetainedDonorCrossingCase W r crossing cert (W.target history.root) := by
  classical
  let donor := W.target history.root
  let left := completedLevels W r h (W.source p)
  let right := completedLevels W r h (W.target p)
  let H := CompletedJoinGraph W r h
  have linked : InitiatesUseCompletedLinks W r k := fun j jk => (earlier j jk).completedInitiate
  have atDonor := history.donor_in_probe_component run distinct named linked
  have bound : completedLevels W r k donor = tag+1 :=
    (completedLevels_eq_of_reachable W atDonor).symm.trans retained
  have exactRise : completedLevels W r (h+1) donor = tag+1 :=
    le_antisymm ((completedLevels_mono W (Nat.succ_le_of_lt before) donor).trans_eq bound) rise
  have update := congrFun (completedLevels_at_fresh_join W done fresh) donor
  have attached : H.Reachable (W.source p) donor ∨ H.Reachable (W.target p) donor := by
    by_contra no
    rw [joinedLevels, ite_eq_right no] at update
    exact (Nat.not_le_of_lt low) (update ▸ rise)
  have value : joinedLevel left right = tag+1 := by
    rw [joinedLevels, ite_eq_left attached] at update
    exact update.symm.trans exactRise
  have grow := completed_join_graph_mono W (r := r) before.le
  have newLink : (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) :=
    Or.inl ⟨p,rfl,rfl,h,before,done⟩
  have adjacentBirth (v : Node) (high : completedLevels W r h v = tag+1)
      (near : (CompletedJoinGraph W r k).Reachable (W.source e) v) :
      crossing.service < h ∧ H.Reachable v (W.source crossing.port) := by
    have positive : 0 < completedLevels W r h v := by rw [high]; exact Nat.zero_lt_succ _
    obtain ⟨q,time,th,born,path⟩ := positive_completed_rank_has_origin (W := W) (r := r) h v positive
    rw [high] at born
    obtain ⟨sameTime,samePort⟩ := completed_rank_origin_unique run forest retained
      birth crossing.beforeInstall born (th.trans before) crossing.birth_reachable_at_install
      (near.trans (path.mono grow))
    exact ⟨sameTime.symm ▸ th,samePort.symm ▸ path⟩
  by_cases equal : left = right
  · have same : left+1 = tag+1 := by simpa only [joinedLevel, ite_eq_left equal] using value
    have second : CompletedRankOrigin W r p h (tag+1) := ⟨done,fresh,equal,same.symm⟩
    have leftPath : (CompletedJoinGraph W r k).Reachable (W.source e) (W.source p) := by
      rcases attached with source | target
      · exact atDonor.trans (source.mono grow).symm
      · exact (atDonor.trans (target.mono grow).symm).trans newLink.symm.reachable
    obtain ⟨atBirth,port⟩ := completed_rank_origin_unique run forest retained birth crossing.beforeInstall
      second before crossing.birth_reachable_at_install leftPath
    exact .sameBirth atBirth.symm port.symm
  have highest : max left right = tag+1 := by simpa only [joinedLevel, ite_eq_right equal] using value
  rcases attached with source | target
  · have lowLeft : left < tag+1 := (completedLevels_eq_of_reachable W source).trans_lt low
    have rightExact : right = tag+1 := by
      rcases le_total left right with lower | higher
      · rwa [max_eq_right lower] at highest
      · rw [max_eq_left higher] at highest
        exact (lowLeft.ne highest).elim
    have near := (atDonor.trans (source.mono grow).symm).trans newLink.reachable
    obtain ⟨old,path⟩ := adjacentBirth (W.target p) rightExact near
    exact .attachesToBirth old source path rightExact
  · have lowRight : right < tag+1 := (completedLevels_eq_of_reachable W target).trans_lt low
    have leftExact : left = tag+1 := by
      rcases le_total left right with lower | higher
      · rw [max_eq_right lower] at highest
        exact (lowRight.ne highest).elim
      · rwa [max_eq_left higher] at highest
    have near := (atDonor.trans (target.mono grow).symm).trans newLink.symm.reachable
    obtain ⟨old,path⟩ := adjacentBirth (W.source p) leftExact near
    obtain ⟨_,j,prior,_,_,_,_,obstruction⟩ :=
      cert.higher_rank_source_has_prior_obstruction run distinct onePort done fresh
        (forest.anti (branch_graph_mono W run.2 before.le))
        (fun j jh => linked j (jh.trans before))
        (fun j jh => (earlier j (jh.trans_lt before)).counts)
        ((earlier h before).upper (W.target p)) (lowRight.trans_eq leftExact.symm)
    exact .priorObstruction old target path prior obstruction

/-- On a root edge distinct from the original birth, the first
reciprocal completion already has a prior obstruction or the exact
subsequent donor join has one of the three retained birth cases. -/
theorem ReciprocalBirthHistory.distinct_root_has_classified_donor_join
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
      ∃ cert : CertifiedOverlapConnect W r p h,
        RetainedDonorCrossingCase W r crossing cert (W.target history.root)) := by
  rcases history.distinct_root_has_obstruction_or_later_donor_rise run distinct onePort birth named
    different incoming retained forest earlier with prior | ⟨h,p,after,before,low,rise,done,fresh,⟨cert⟩⟩
  · exact Or.inl prior
  · have absorptionBefore := history.beforeWave.trans (entry.beforeDelivery.trans entry.beforeInstallation)
    exact Or.inr ⟨h,p,after,before,low,rise,cert,
      history.classify_retained_donor_crossing run distinct onePort birth named retained
        forest earlier (before.trans absorptionBefore) low rise done fresh cert⟩


end DistributedAlgorithms.GHS.Protocol

