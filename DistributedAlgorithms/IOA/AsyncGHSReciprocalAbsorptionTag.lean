import DistributedAlgorithms.IOA.AsyncGHSProbeBirthAbsorption

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The donor tag of a physical reciprocal Connect matches its completed
rank at the first service on that edge. -/
theorem reciprocal_send_tag_at_first_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e first stage tag sendAt u}
    (connect : r.events.get? sendAt = some (.send (W.reverse e) (.connect tag),u))
    (sentBefore : sendAt < stage)
    (done : JoinCompletedAt W.toLinks r e first)
    (before : first < stage)
    (fresh : ¬ (CompletedJoinGraph W r first).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (earlier : ∀ h < stage, BoundaryCertificate W r h) :
    ∃ staged ≤ first, FreshConnectStaging W r (W.reverse e) tag staged ∧
      completedLevels W r first (W.target e) = tag := by
  let q := W.reverse e
  have donor : W.source q = W.target e := W.source_reverse e
  have absorber : W.target q = W.source e := W.target_reverse e
  have linkAt {n} (before : first < n) :
      (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) := by
    rw [donor,absorber]
    exact Or.inr ⟨e,rfl,rfl,first,before,done⟩
  have linked : InitiatesUseCompletedLinks W r stage := fun h hh => (earlier h hh).completedInitiate
  obtain ⟨a,asend,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run connect
  have aBefore := asend.trans sentBefore
  have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have queued := next ▸ (window (a+1) (Nat.lt_succ_self _) asend).1
  have notBranch := connect_generation_requires_unselected run event absent queued
  have early : a ≤ first := by
    by_contra! late
    have marks := completed_link_marks_both_ends run distinct onePort (linkAt late)
      (forest.anti (branch_graph_mono W run.2 aBefore.le))
      (fun h ha => linked h (ha.trans aBefore))
    exact notBranch marks.1
  have freshAtFirst : ¬ (CompletedJoinGraph W r first).Adj (W.source q) (W.target q) := by
    rw [donor,absorber]
    exact fun edge => fresh edge.symm
  have missing := fun edge => freshAtFirst (completed_join_graph_mono W early edge)
  have staged : FreshConnectStaging W r q tag a :=
    ⟨action,state,event,absent,queued,missing⟩
  obtain ⟨minimum,rank⟩ := (earlier a aBefore).staging q tag staged
  have supported h (hh : h < stage) p tag action state event old new missing :=
    (earlier h hh).staging p tag ⟨action,state,event,old,new,missing⟩
  have prior := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun h hh => (earlier h hh).upper) forest linked supported
  obtain ⟨_,retained⟩ :=
    pending_minimum_and_level_survive_certified_interval W distinct early minimum freshAtFirst
      (fun h _ hh => prior h (hh.trans before))
  have retainedTag := retained.trans rank.symm
  rw [donor] at retainedTag
  exact ⟨a,early,staged,retainedTag⟩

/-- Specialize reciprocal tag provenance to a settled absorption. -/
theorem SettledAbsorption.reciprocal_tag_at_first_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e first stage level core}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (done : JoinCompletedAt W.toLinks r e first)
    (before : first < stage)
    (fresh : ¬ (CompletedJoinGraph W r first).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (earlier : ∀ h < stage, BoundaryCertificate W r h) :
    ∃ staged ≤ first, FreshConnectStaging W r (W.reverse e) root.incomingLevel staged ∧
      completedLevels W r first (W.target e) = root.incomingLevel := by
  exact reciprocal_send_tag_at_first_completion run distinct onePort
    root.connect root.earlier done before fresh forest earlier

/-- If the reciprocal first completion sent from the higher logical
side, its exact physical request had an older routing obstruction. -/
theorem SettledAbsorption.higher_reciprocal_first_completion_has_prior_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e first stage level core}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (done : JoinCompletedAt W.toLinks r e first)
    (before : first < stage)
    (fresh : ¬ (CompletedJoinGraph W r first).Adj (W.source e) (W.target e))
    (higher : root.incomingLevel < completedLevels W r first (W.source e))
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (earlier : ∀ h < stage, BoundaryCertificate W r h) :
    ∃ cert : CertifiedOverlapConnect W r e first, ∃ h < cert.sendAt,
      JoinLevelObstruction W.toLinks r e cert.tag h first := by
  obtain ⟨_,_,_,rank⟩ := root.reciprocal_tag_at_first_completion run distinct onePort
    done before fresh forest earlier
  have higherRank : completedLevels W r first (W.target e) < completedLevels W r first (W.source e) :=
    rank.trans_lt higher
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort before done fresh forest earlier
  obtain ⟨_,h,prior,_,_,_,_,exception⟩ :=
    cert.higher_rank_source_has_prior_obstruction run distinct onePort done fresh
      (forest.anti (branch_graph_mono W run.2 before.le))
      (fun j jFirst => (earlier j (jFirst.trans before)).completedInitiate)
      (fun j jFirst => (earlier j (jFirst.trans_lt before)).counts)
      ((earlier first before).upper (W.target e)) higherRank
  exact ⟨cert,h,prior,exception⟩


end DistributedAlgorithms.GHS.Protocol

