import DistributedAlgorithms.IOA.AsyncGHSChangeRootOrigin
import DistributedAlgorithms.IOA.AsyncGHSBestHopWitness


namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The root of a physical ChangeRoot chain is already connected
to the message's destination in the actual Branch graph at send. -/
theorem ChangeRootChain.winning_root_reaches_target
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {e n} (chain : ChangeRootChain W.toLinks r e n) :
    ∃ root j, j < n ∧ WinningParentReportAt r root j ∧
      (BranchGraph W (r.stateAt n)).Reachable root (W.target e) := by
  induction chain with
  | @root e n t j sent earlier started best branch =>
    have mark : HasBranch (r.stateAt n) (W.source e) e := branch_persists run.2 earlier.le branch
    have edge : (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,mark⟩
    exact ⟨_,j,earlier,started,edge.reachable⟩
  | @relay e n t j u p tail a d v w sent earlier serviced head best branch
      beforeDelivery beforeService reverseSend delivery ordinal ancestry ih =>
    obtain ⟨root,k,before,started,path⟩ := ih
    have previousToNow := beforeDelivery.trans (beforeService.trans earlier)
    have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have arrival : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owner
    have prefixPath := path.mono (branch_graph_mono W run.2 previousToNow.le)
    rw [arrival] at prefixPath
    have mark : HasBranch (r.stateAt n) (W.source e) e := branch_persists run.2 earlier.le branch
    have edge : (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,mark⟩
    exact ⟨root,k,before.trans previousToNow,started,prefixPath.trans edge.reachable⟩

/-- A non-wake Connect is staged by following a non-Branch best hop
from a node already connected to the winning comparison's root.
The component is observed before the staging marks the new port. -/
theorem sent_connect_has_wake_or_winning_component
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e l t}
    (sent : r.events.get? n = some (.send e (.connect l),t)) :
    ∃ j < n, ∃ a u, r.events.get? j = some (a,u) ∧
      (WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
       ((r.stateAt j (.inl (W.source e))).bestHop = some e ∧
        ¬ HasBranch (r.stateAt j) (W.source e) e ∧
        ∃ root k, k ≤ j ∧ WinningParentReportAt r root k ∧
          (BranchGraph W (r.stateAt j)).Reachable root (W.source e))) := by
  obtain ⟨j,before,a,u,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  refine ⟨j,before,a,u,event,?_⟩
  rcases actual_connect_generation run event absent staged with ⟨_,woke⟩ |
    ⟨p,msg,tail,rfl,head,cause⟩
  · exact Or.inl woke
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact Or.inl woke
    | parentReport route parent ready wins =>
      exact Or.inr ⟨route.1,route.2.1,_,j,le_rfl,
        ⟨p,_,u,tail,event,head,parent,ready,wins⟩,Reachable.refl _⟩
    | changeRoot route =>
      obtain ⟨d,deliveredBefore,labels,v,labeled,delivered⟩ :=
        inbox_head_occurrence_has_delivery W.toLinks run head
      obtain ⟨s,sentBefore,w,reply,ordinal⟩ := receive_has_wire_occurrence run delivered
      have ancestry := sent_changeRoot_has_chain run reply
      obtain ⟨root,k,earlier,started,path⟩ := ancestry.winning_root_reaches_target W run
      have prior := sentBefore.trans deliveredBefore
      have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
      have arrival : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owner
      have connected := path.mono (branch_graph_mono W run.2 prior.le)
      rw [arrival] at connected
      exact Or.inr ⟨route.1,route.2.1,root,k,(earlier.trans prior).le,started,connected⟩

/-- Under acyclicity at the physical send, a non-wake Connect with
neither endpoint's port already Branch must leave the actual
Branch component of the winning comparison at selection. If the edge
was already present, the opposite mark accounts for that adjacency. -/
theorem sent_connect_has_wake_opposite_mark_or_leaves_winning_component
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n e l t} (sent : r.events.get? n = some (.send e (.connect l),t))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ j < n,
      (WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
        ((r.stateAt j (.inl (W.source e))).bestHop = some e ∧
          ∃ root k, k ≤ j ∧ WinningParentReportAt r root k ∧
            (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
            (HasBranch (r.stateAt j) (W.target e) (W.reverse e) ∨
              ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e)))) := by
  obtain ⟨j,before,a,u,event,woke | ⟨best,unmarked,root,k,prior,winner,path⟩⟩ :=
    sent_connect_has_wake_or_winning_component W run sent
  · exact ⟨j,before,Or.inl woke⟩
  · refine ⟨j,before,Or.inr ⟨best,root,k,prior,winner,path,?_⟩⟩
    by_cases opposite : HasBranch (r.stateAt j) (W.target e) (W.reverse e)
    · exact Or.inl opposite
    · right
      intro same
      exact later_mark_closes_branch_cycle W run.2 onePort (path.symm.trans same)
        unmarked opposite before.le (Or.inl (sent_connect_has_branch run sent)) forest

/-- A ChangeRoot hop follows an accepted port or a saved Report from
the next node. In the Report case, an increase in the next node's
candidate by observation requires a real intervening installation. -/
theorem sent_changeRoot_candidate_at_next_node
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e t q}
    (sent : r.events.get? n = some (.send e .changeRoot,t)) (later : n ≤ q) :
    ∃ j < n,
      ((∃ a < j, Nonempty (AcceptExchange G r a (G.source e) e) ∧
          (r.stateAt j (.inl (G.source e))).bestWeight = some (G.weight e)) ∨
       (∃ b < j, ∃ v u, r.events.get? b = some (.send (G.reverse e) (.report (some v)),u) ∧
          (r.stateAt b (.inl (G.target e))).bestWeight = some v ∧
          (r.stateAt j (.inl (G.source e))).bestWeight = some v ∧
          (candidateWeight (r.stateAt q (.inl (G.target e))).bestWeight ≤
              candidateWeight (some v) ∨
           ∃ k, b ≤ k ∧ k < q ∧ ∃ w p l f mode tail,
             r.events.get? k = some (.internal (G.target e) (),w) ∧
             (r.stateAt k (.inl (G.target e))).inbox = (p,.initiate l f mode) :: tail))) := by
  obtain ⟨j,before,u,p,msg,tail,event,head,best,branch,cause⟩ := sent_changeRoot_has_origin run sent
  refine ⟨j,before,?_⟩
  rcases best_hop_has_exact_probe_or_peer_snapshot run best with accepted |
    ⟨b,earlier,v,t,report,oldWeight,stored⟩
  · exact Or.inl accepted
  · refine Or.inr ⟨b,earlier,v,t,report,oldWeight,stored,?_⟩
    by_cases stable : NoInstallation r (G.target e) b q
    · have decreases := local_minimum_persists_without_installation run.2
        ((earlier.trans before).le.trans later) stable
      rw [oldWeight] at decreases
      exact Or.inl decreases
    · right
      by_contra! noInstall
      exact stable (fun k start endAt w p l f mode tail service head =>
        noInstall k start endAt w p l f mode tail service head)


end DistributedAlgorithms.GHS.Protocol

