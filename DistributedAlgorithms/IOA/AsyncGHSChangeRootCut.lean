import DistributedAlgorithms.IOA.AsyncGHSChangeRootWeight

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Connectivity and the candidate bound hold for the same winning
Report in the actual ChangeRoot chain. -/
theorem ChangeRootChain.winning_component_and_candidate_bound
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {e n} (chain : ChangeRootChain W.toLinks r e n)
    {q} (observed : n ≤ q) :
    ∃ root k, k < n ∧ WinningParentReportAt r root k ∧
      (BranchGraph W (r.stateAt q)).Reachable root (W.target e) ∧
      (candidateWeight (r.stateAt q (.inl (W.target e))).bestWeight ≤
          candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
        ChangeRootWeightObstruction W.toLinks r n q) := by
  induction chain generalizing q with
  | @root e n t j sent earlier winner best branch =>
    have mark : HasBranch (r.stateAt q) (W.source e) e :=
      branch_persists run.2 (earlier.le.trans observed) branch
    have edge : (BranchGraph W (r.stateAt q)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,mark⟩
    exact ⟨_,j,earlier,winner,edge.reachable,
      changeRoot_hop_bound_or_obstruction run sent earlier observed best branch⟩
  | @relay e n t j u p tail a d v w sent earlier serviced head best branch
      beforeDelivery beforeService reverseSend delivery ordinal ancestry ih =>
    have received := beforeDelivery.trans beforeService
    have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have arrival : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owner
    obtain ⟨root,k,prior,winner,path,upstream⟩ := ih received.le
    rw [arrival] at path upstream
    have newer := earlier.le.trans observed
    have mark : HasBranch (r.stateAt q) (W.source e) e := branch_persists run.2 newer branch
    have edge : (BranchGraph W (r.stateAt q)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,mark⟩
    refine ⟨root,k,prior.trans (received.trans earlier),winner,
      (path.mono (branch_graph_mono W run.2 newer)).trans edge.reachable,?_⟩
    rcases upstream with upper | barrier
    · rcases changeRoot_hop_bound_or_obstruction run sent earlier observed best branch with lower | obstacle
      · exact Or.inl (lower.trans upper)
      · exact Or.inr obstacle
    · exact Or.inr (barrier.extend (received.trans earlier).le (earlier.le.trans observed))

/-- A non-wake staging state, with the actual origin of the weight
comparison and its route witness or obstruction. -/
def WinningConnectAt (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (j : Nat) : Prop :=
  (r.stateAt j (.inl (W.source e))).bestHop = some e ∧
  ¬ HasBranch (r.stateAt j) (W.source e) e ∧
  ∃ root k, k ≤ j ∧ WinningParentReportAt r root k ∧
    (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
    (candidateWeight (r.stateAt j (.inl (W.source e))).bestWeight ≤
        candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
      ChangeRootWeightObstruction W.toLinks r j j)

/-- The exact staging service identifies the selection before any
physical send needs to occur. -/
theorem staged_connect_has_wake_or_winning_component_bound
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {j e l a u}
    (event : r.events.get? j = some (a,u))
    (absent : (e,Packet.connect l) ∉ (r.stateAt j (.inl (W.source e))).outbox)
    (staged : (e,Packet.connect l) ∈ (u (.inl (W.source e))).outbox) :
    WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
      WinningConnectAt W r e j := by
  rcases actual_connect_generation run event absent staged with ⟨_,woke⟩ |
    ⟨p,msg,tail,rfl,head,cause⟩
  · exact Or.inl woke
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact Or.inl woke
    | parentReport route parent ready wins =>
      exact Or.inr ⟨route.1,route.2.1,_,j,le_rfl,
        ⟨p,_,u,tail,event,head,parent,ready,wins⟩,Reachable.refl _,Or.inl le_rfl⟩
    | changeRoot route =>
      obtain ⟨d,deliveredBefore,labels,v,labeled,delivered⟩ :=
        inbox_head_occurrence_has_delivery W.toLinks run head
      obtain ⟨a,sentBefore,w,reply,ordinal⟩ := receive_has_wire_occurrence run delivered
      have prior := sentBefore.trans deliveredBefore
      obtain ⟨root,k,earlier,winner,path,bounds⟩ :=
        (sent_changeRoot_has_chain run reply).winning_component_and_candidate_bound W run prior.le
      have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
      have arrival : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owner
      rw [arrival] at path bounds
      exact Or.inr ⟨route.1,route.2.1,root,k,(earlier.trans prior).le,winner,path,
        bounds.imp_right (fun obstruction => obstruction.extend prior.le le_rfl)⟩

/-- The physical send exposes its actual earlier staging witness. -/
theorem sent_connect_has_wake_or_winning_component_bound
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e l t}
    (sent : r.events.get? n = some (.send e (.connect l),t)) :
    ∃ j < n,
      WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
        WinningConnectAt W r e j := by
  obtain ⟨j,before,a,u,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  exact ⟨j,before,staged_connect_has_wake_or_winning_component_bound W run event absent staged⟩

/-- Coverage is evaluated on the component at Connect staging,
while contributions retain the earlier winning comparison and the
opposite endpoint's physical Report snapshot. -/
def WinningConnectCoverage (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat)
    (root : Node) (k : Nat) (peer : Node) (a : Nat) : Prop :=
  ∀ x, (BranchGraph W (r.stateAt j)).Reachable root x →
    (∃ e, W.source e = x ∧ ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e)) →
    ∃ b p, ∃ _exchange : AcceptExchange W.toLinks r b x p,
      b ≤ j ∧ (ReportContribution W.toLinks r (W.weight p) root k ∨
        ReportContribution W.toLinks r (W.weight p) peer a)

/-- The edge is lightest over the boundaries of the actual marked
component at the indicated observation. -/
def LightestOutgoingAt (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) (root : Node) (e : Port) : Prop :=
  (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
  ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) ∧
  W.graph.Adj (W.source e) (W.target e) ∧
  ∀ x y, (BranchGraph W (r.stateAt j)).Reachable root x →
    ¬ (BranchGraph W (r.stateAt j)).Reachable root y → W.graph.Adj x y →
    W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(x,y)

/-- A route weight bounded by the winning comparison's candidate
suffices for the cut certificate with two-sided boundary coverage.
The cut observation can be later than the comparison itself. -/
theorem winning_connect_lightest_of_boundary_coverage
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j root k peer a e}
    (inside : (BranchGraph W (r.stateAt j)).Reachable root (W.source e))
    (outside : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e))
    (selected : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (wins : candidateWeight (r.stateAt k (.inl root)).bestWeight <
      candidateWeight (r.stateAt a (.inl peer)).bestWeight)
    (coverage : WinningConnectCoverage W r j root k peer a) :
    LightestOutgoingAt W r j root e := by
  refine ⟨inside,outside,(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,?_⟩
  intro x y inCut outCut edge
  obtain ⟨q,source,target⟩ := (W.adjacent_iff x y).1 edge
  have boundary : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target q) := target.symm ▸ outCut
  obtain ⟨b,p,exchange,earlier,localValue | remoteValue⟩ := coverage x inCut ⟨q,source,boundary⟩
  all_goals
    have probeFirst : exchange.probeService < j :=
      (exchange.timeProbe.trans (exchange.timeTest.trans (exchange.timeReply.trans
        (exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered))))).trans_le earlier
    have localBound := exchange.outgoing_weight_bound W run distinct probeFirst q source
      (fun path => boundary (inCut.trans path))
  · have weight := WithTop.coe_le_coe.mp (selected.trans (localValue.minimum_le run))
    have bound := weight.trans localBound
    rwa [W.correct_weight,W.correct_weight,source,target] at bound
  · have weight := WithTop.coe_le_coe.mp (selected.trans (wins.le.trans (remoteValue.minimum_le run)))
    have bound := weight.trans localBound
    rwa [W.correct_weight,W.correct_weight,source,target] at bound

/-- A concrete, crossing Connect with a route weight certificate
and the exact competing Report whose boundary coverage remains due. -/
def WinningConnectCutCandidate (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) (e : Port) : Prop :=
  ∃ root k p value a d u v labels,
    k ≤ j ∧ WinningParentReportAt r root k ∧
    inboxOccurrences W.toLinks r root k = (d,p,.report value) :: labels ∧
    a < d ∧ d < k ∧
    r.events.get? a = some (.send (W.reverse p) (.report value),u) ∧
    r.events.get? d = some (.receive (W.reverse p) (.report value),v) ∧
    WireOccurrenceMatch r (W.reverse p) a d ∧
    (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
    ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) ∧
    (∃ b < j, Nonempty (AcceptExchange W.toLinks r b (W.source e) e)) ∧
    candidateWeight (some (W.weight e)) ≤ candidateWeight (r.stateAt k (.inl root)).bestWeight ∧
    candidateWeight (r.stateAt k (.inl root)).bestWeight <
        candidateWeight (r.stateAt a (.inl (W.target p))).bestWeight ∧
    (WinningConnectCoverage W r j root k (W.target p) a → LightestOutgoingAt W r j root e)

/-- An actual Connect in an acyclic Branch graph is from wake, uses
a link with its opposite end already marked, has a concrete route
obstruction, or gives a crossing candidate with the needed numerical
comparison and the precise remaining coverage obligation. -/
theorem sent_connect_cut_candidate_or_route_obstruction
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n e l t} (sent : r.events.get? n = some (.send e (.connect l),t))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ j < n,
      WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
      HasBranch (r.stateAt j) (W.target e) (W.reverse e) ∨
      ChangeRootWeightObstruction W.toLinks r j j ∨
      WinningConnectCutCandidate W r j e := by
  obtain ⟨j,before,woke | ⟨best,unmarked,root,k,prior,winner,inside,bound | obstacle⟩⟩ :=
    sent_connect_has_wake_or_winning_component_bound W run sent
  · exact ⟨j,before,Or.inl woke⟩
  · by_cases opposite : HasBranch (r.stateAt j) (W.target e) (W.reverse e)
    · exact ⟨j,before,Or.inr (Or.inl opposite)⟩
    · have outside : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) := by
        intro same
        exact later_mark_closes_branch_cycle W run.2 onePort (inside.symm.trans same)
          unmarked opposite before.le (Or.inl (sent_connect_has_branch run sent)) forest
      obtain ⟨b,old,accepted,weight⟩ :=
        outgoing_best_hop_has_exact_accept W run best (fun path => outside (inside.trans path))
      have selected := weight ▸ bound
      obtain ⟨p,value,t,tail,event,head,parent,ready,wins⟩ := winner
      obtain ⟨d,receivedFirst,labels,v,labeled,delivery⟩ :=
        inbox_head_occurrence_has_delivery W.toLinks run head
      obtain ⟨a,sentFirst,u,report,ordinal⟩ := receive_has_wire_occurrence run delivery
      have physicalValue := (sent_report_has_ready_minimum run report).1
      rw [W.source_reverse] at physicalValue
      have comparison := (improves_iff_lt ..).mp wins
      rw [←physicalValue] at comparison
      exact ⟨j,before,Or.inr (Or.inr (Or.inr
        ⟨root,k,p,value,a,d,u,v,labels,prior,⟨p,value,t,tail,event,head,parent,ready,wins⟩,labeled,
         sentFirst,receivedFirst,report,delivery,ordinal,inside,outside,⟨b,old,accepted⟩,selected,comparison,
         winning_connect_lightest_of_boundary_coverage W run distinct inside outside selected comparison⟩))⟩
  · exact ⟨j,before,Or.inr (Or.inr (Or.inl obstacle))⟩


end DistributedAlgorithms.GHS.Protocol

