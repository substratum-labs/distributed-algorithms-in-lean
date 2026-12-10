import DistributedAlgorithms.IOA.AsyncGHSStableCandidate
import DistributedAlgorithms.IOA.AsyncGHSChangeRootOrigin
import DistributedAlgorithms.IOA.AsyncGHSStableControl
import DistributedAlgorithms.IOA.AsyncGHSRelayRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The two directions of an edge are the currently selected Branch
hops at their respective endpoints. -/
def MutualBranchBest (G : Links Node Port)
    (s : Config Node Port) (p : Port) : Prop :=
  (s (.inl (G.source p))).bestHop = some p ∧ HasBranch s (G.source p) p ∧
    (s (.inl (G.source (G.reverse p)))).bestHop = some (G.reverse p) ∧
    HasBranch s (G.source (G.reverse p)) (G.reverse p)

/-- Following the selected Branch port in both directions after the
stable boundary exhibits the mutual selection at that same boundary. -/
theorem opposite_changeRoot_sends_expose_stable_mutual_best
    (run : r.IsExecution (network G))
    {b a n p t u} (first : r.events.get? a = some (.send p .changeRoot,t))
    (second : r.events.get? n = some (.send (G.reverse p) .changeRoot,u))
    (old : b ≤ a) (newer : b ≤ n)
    (stableBest : ∀ k ≥ b, ∀ i, (r.stateAt k (.inl i)).bestHop = (r.stateAt b (.inl i)).bestHop)
    (stableStatus : ∀ k ≥ b, ∀ i q,
      (r.stateAt k (.inl i)).status q = (r.stateAt b (.inl i)).status q) :
    MutualBranchBest G (r.stateAt b) p := by
  obtain ⟨leftBest,leftBranch⟩ := sent_changeRoot_uses_current_best run first
  obtain ⟨rightBest,rightBranch⟩ := sent_changeRoot_uses_current_best run second
  refine ⟨(stableBest a old _).symm.trans leftBest,?_,
    (stableBest n newer _).symm.trans rightBest,?_⟩
  · exact (stableStatus a old _ _).symm.trans leftBranch
  · exact (stableStatus n newer _ _).symm.trans rightBranch

/-- An actual late relay either advances the forest rank or witnesses
a mutually selected Branch edge. Both sends must be on the stabilized
suffix, so this does not confuse an earlier epoch with the frozen one. -/
theorem late_changeRoot_relay_rank_or_backtrack
    [Finite Node] (W : WeightedLinks Node Port)
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {H : SimpleGraph Node} (acyclic : H.IsAcyclic)
    (contained : ∀ k, BranchGraph W (r.stateAt k) ≤ H)
    {b a n e p u t}
    (older : r.events.get? a = some (.send (W.reverse p) .changeRoot,u))
    (owned : W.source p = W.source e)
    (sent : r.events.get? n = some (.send e .changeRoot,t))
    (firstLate : b ≤ a) (secondLate : b ≤ n)
    (stableBest : ∀ k ≥ b, ∀ i, (r.stateAt k (.inl i)).bestHop = (r.stateAt b (.inl i)).bestHop)
    (stableStatus : ∀ k ≥ b, ∀ i q,
      (r.stateAt k (.inl i)).status q = (r.stateAt b (.inl i)).status q) :
    (relaySourceSide H (W.source (W.reverse p)) (W.target (W.reverse p))).ncard <
      (relaySourceSide H (W.source e) (W.target e)).ncard ∨
    p = e ∧ MutualBranchBest W.toLinks (r.stateAt b) e := by
  by_cases same : p = e
  · subst p
    exact Or.inr ⟨rfl,opposite_changeRoot_sends_expose_stable_mutual_best
      run sent older secondLate firstLate stableBest stableStatus⟩
  · have here : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owned
    have differs : W.source (W.reverse p) ≠ W.target e := by
      rw [W.source_reverse]
      exact fun sameTarget => same (onePort owned sameTarget)
    have left := (sent_changeRoot_uses_current_best run older).2
    have right := (sent_changeRoot_uses_current_best run sent).2
    have linkLeft : H.Adj (W.source (W.reverse p)) (W.target (W.reverse p)) :=
      contained a (Or.inl ⟨_,rfl,rfl,left⟩)
    have linkRight : H.Adj (W.target (W.reverse p)) (W.target e) :=
      here.symm ▸ contained n (show (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e) from
        Or.inl ⟨e,rfl,rfl,right⟩)
    exact Or.inl (by simpa only [here] using relaySourceSide_card_lt H acyclic linkLeft linkRight differs)

/-- Candidate and port status snapshots stabilize together in the
live fair Branch-forest case. -/
theorem branch_forest_stable_routing [Countable Node] [Countable Port] [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ b, (∀ k ≥ b, ∀ i, (r.stateAt k (.inl i)).bestHop = (r.stateAt b (.inl i)).bestHop ∧
      (r.stateAt k (.inl i)).bestWeight = (r.stateAt b (.inl i)).bestWeight) ∧
      (∀ k ≥ b, ∀ i p, (r.stateAt k (.inl i)).status p = (r.stateAt b (.inl i)).status p) := by
  obtain ⟨stableStart,_,_,noInstall,metadata⟩ := stable_control_suffix_of_branch_forest W fair live onePort forest
  obtain ⟨b,later,best⟩ := stable_candidate_suffix fair.1 noInstall
  refine ⟨b,best,fun k after i p => ?_⟩
  exact ((metadata k (later.trans after) i).2.2.2 p).trans ((metadata b later i).2.2.2 p).symm

/-- A late actual ChangeRoot send traces to a winning parent Report
or to the ordinal-matched incoming ChangeRoot for its producing
service. A predecessor from the same stabilized suffix either grows
the forest rank or exposes an actual directional backtrack. -/
theorem late_changeRoot_send_classified
    [Finite Node] (W : WeightedLinks Node Port)
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {H : SimpleGraph Node} (acyclic : H.IsAcyclic)
    (contained : ∀ k, BranchGraph W (r.stateAt k) ≤ H)
    {b n e t} (sent : r.events.get? n = some (.send e .changeRoot,t))
    (late : b ≤ n)
    (stableBest : ∀ k ≥ b, ∀ i, (r.stateAt k (.inl i)).bestHop = (r.stateAt b (.inl i)).bestHop)
    (stableStatus : ∀ k ≥ b, ∀ i p,
      (r.stateAt k (.inl i)).status p = (r.stateAt b (.inl i)).status p) :
    ∃ j < n, WinningParentReportAt r (W.source e) j ∨
      ∃ p d a u v w tail,
        a < d ∧ d < j ∧ r.events.get? j = some (.internal (W.source e) (),u) ∧
        (r.stateAt j (.inl (W.source e))).inbox = (p,.changeRoot) :: tail ∧
        r.events.get? d = some (.receive (W.reverse p) .changeRoot,v) ∧
        r.events.get? a = some (.send (W.reverse p) .changeRoot,w) ∧
        WireOccurrenceMatch r (W.reverse p) a d ∧
        (a < b ∨
          (relaySourceSide H (W.source (W.reverse p)) (W.target (W.reverse p))).ncard <
            (relaySourceSide H (W.source e) (W.target e)).ncard ∨
          p = e ∧ MutualBranchBest W.toLinks (r.stateAt b) e) := by
  obtain ⟨j,before,u,p,m,tail,event,head,_,_,trigger,_⟩ :=
    sent_changeRoot_has_staging_window run sent
  refine ⟨j,before,?_⟩
  rcases trigger with rfl | ⟨value,rfl,parent,settled,wins⟩
  · obtain ⟨d,beforeJ,labels,v,atHead,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery W.toLinks (atHead ▸ List.mem_cons_self ..)
    obtain ⟨a,beforeD,w,earlier,ordinal⟩ := receive_has_wire_occurrence run received
    refine Or.inr ⟨p,d,a,u,v,w,tail,beforeD,beforeJ,event,head,received,earlier,ordinal,?_⟩
    by_cases current : b ≤ a
    · have owned : W.source p = W.source e := (W.target_reverse p).symm.trans owner
      exact Or.inr (late_changeRoot_relay_rank_or_backtrack W run onePort acyclic contained
        earlier owned sent current late stableBest stableStatus)
    · exact Or.inl (Nat.lt_of_not_ge current)
  · exact Or.inl ⟨p,value,u,tail,event,head,parent,settled,wins⟩



end DistributedAlgorithms.GHS.Protocol

