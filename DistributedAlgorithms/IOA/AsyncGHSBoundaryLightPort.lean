import DistributedAlgorithms.IOA.AsyncGHSBoundaryCoverageInterval

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A later light crossing port was exposed by an actual attachment
if the original component boundary was above the weight threshold.
The result identifies exactly which old component contains its source. -/
theorem later_light_boundary_port_has_entry
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {first last root k peer a q threshold} (ordered : first ≤ last)
    (coverage : WinningConnectAttachmentCoverage W r first root k peer a)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (localBound : candidateWeight (some (W.weight threshold)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (peerBound : candidateWeight (some (W.weight threshold)) ≤
      candidateWeight (r.stateAt a (.inl peer)).bestWeight)
    (inside : (BranchGraph W (r.stateAt last)).Reachable root (W.source q))
    (outside : ¬ (BranchGraph W (r.stateAt last)).Reachable root (W.target q))
    (light : W.weight q < W.weight threshold) :
    ∃ j, first ≤ j ∧ j < last ∧ ∃ action t p,
      r.events.get? j = some (action,t) ∧
      (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.source q) ∧
      IncomingBranchAttachment W r j root p ∧
      (∀ h, first ≤ h → h ≤ j →
        ¬ (BranchGraph W (r.stateAt h)).Reachable root (W.source q)) := by
  classical
  let hits (h : Nat) := first ≤ h ∧
    (BranchGraph W (r.stateAt h)).Reachable root (W.source q)
  have outsideUntil {h : Nat} (before : h ≤ last) :
      ¬ (BranchGraph W (r.stateAt h)).Reachable root (W.target q) :=
    fun path => outside (path.mono (branch_graph_mono W run.2 before))
  have absentAtStart : ¬ (BranchGraph W (r.stateAt first)).Reachable root (W.source q) := by
    intro path
    have evidence := coverage q path (outsideUntil ordered)
    exact light.not_ge (evidence.weight_lower_bound W run distinct localBound peerBound)
  have someHit : ∃ h, hits h := ⟨last,ordered,inside⟩
  have leastHit : ∃ h, hits h ∧ h ≤ last ∧ ∀ i, i < h → ¬ hits i :=
    ⟨Nat.find someHit, Nat.find_spec someHit,
      Nat.find_min' someHit ⟨ordered,inside⟩, fun _ earlier => Nat.find_min someHit earlier⟩
  obtain ⟨h,⟨afterStart,reached⟩,beforeEnd,minimal⟩ := leastHit
  cases h with
  | zero =>
    have equal : first = 0 := Nat.eq_zero_of_le_zero afterStart
    exact (absentAtStart (equal.symm ▸ reached)).elim
  | succ j =>
    have after : first ≤ j := by
      by_contra tooLate
      have equal : first = j + 1 := Nat.le_antisymm afterStart (Nat.lt_of_not_ge tooLate)
      exact absentAtStart (equal.symm ▸ reached)
    have earlier (h : Nat) (lower : first ≤ h) (upper : h ≤ j) :
        ¬ (BranchGraph W (r.stateAt h)).Reachable root (W.source q) :=
      fun path => minimal h (Nat.lt_succ_of_le upper) ⟨lower,path⟩
    have absent := earlier j after (Nat.le_refl j)
    cases event : r.events.get? j with
    | none =>
      have unchanged : r.stateAt (j+1) = r.stateAt j := by simp only [Path.stateAt,event]
      exact (absent (unchanged ▸ reached)).elim
    | some hit =>
      obtain ⟨action,t⟩ := hit
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      rcases branch_graph_step_eq_or_add_edge W run event with same | ⟨e,_,_,joined⟩
      · rw [post,same] at reached
        exact (absent reached).elim
      · rw [←post] at joined
        have attach (p : Port) (attachment : IncomingBranchAttachment W r j root p) :
            ∃ p, (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.source q) ∧
              IncomingBranchAttachment W r j root p := by
          have component := component_after_one_edge (BranchGraph W (r.stateAt j))
            (x := W.source q) attachment.2.1 attachment.2.2
          exact ⟨p,((component.mp (attachment.1 ▸ reached)).resolve_left absent),attachment⟩
        have oriented : ∃ p, (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.source q) ∧
            IncomingBranchAttachment W r j root p := by
          by_cases sameSide : (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ↔
              (BranchGraph W (r.stateAt j)).Reachable root (W.target e)
          · have unchanged := component_unchanged_by_internal_or_external_edge
              (BranchGraph W (r.stateAt j)) (x := W.source q) sameSide
            exact (absent (unchanged.mp (joined ▸ reached))).elim
          · by_cases source : (BranchGraph W (r.stateAt j)).Reachable root (W.source e)
            · have target : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) :=
                fun has => sameSide ⟨fun _ => has,fun _ => source⟩
              apply attach (W.reverse e)
              simpa only [IncomingBranchAttachment,W.source_reverse,W.target_reverse]
                using And.intro joined ⟨source,target⟩
            · have target : (BranchGraph W (r.stateAt j)).Reachable root (W.target e) := by
                by_contra missing
                exact sameSide ⟨fun h => (source h).elim,fun h => (missing h).elim⟩
              exact attach e ⟨by rw [joined,edge_comm (W.source e) (W.target e)],target,source⟩
        obtain ⟨p,side,attachment⟩ := oriented
        exact ⟨j,after,Nat.lt_of_succ_le beforeEnd,action,t,p,event,side,attachment,earlier⟩

/-- The first numerical loss of the boundary lower bound exposes a
specific newly attached port lighter than the attachment edge.
The lighter port physically crosses the old incoming-side cut. -/
theorem first_light_boundary_exposes_lighter_cut_port
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {first last root k peer a threshold} (ordered : first ≤ last)
    (coverage : WinningConnectAttachmentCoverage W r first root k peer a)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (localBound : candidateWeight (some (W.weight threshold)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (peerBound : candidateWeight (some (W.weight threshold)) ≤
      candidateWeight (r.stateAt a (.inl peer)).bestWeight)
    (laterLight : ∃ q, (BranchGraph W (r.stateAt last)).Reachable root (W.source q) ∧
      ¬ (BranchGraph W (r.stateAt last)).Reachable root (W.target q) ∧
      W.weight q < W.weight threshold) :
    ∃ j, first ≤ j ∧ j < last ∧ ∃ action t p q,
      r.events.get? j = some (action,t) ∧ IncomingBranchAttachment W r j root p ∧
      (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.source q) ∧
      ¬ (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.target q) ∧
      W.weight q < W.weight threshold ∧ W.weight threshold ≤ W.weight p ∧
      ¬ LightestOutgoingAt W r j (W.source p) p := by
  classical
  let fails (h : Nat) := first ≤ h ∧ ∃ q,
    (BranchGraph W (r.stateAt h)).Reachable root (W.source q) ∧
    ¬ (BranchGraph W (r.stateAt h)).Reachable root (W.target q) ∧
    W.weight q < W.weight threshold
  have failure : ∃ h, fails h := ⟨last,ordered,laterLight⟩
  obtain ⟨after,q,inside,outside,light⟩ := Nat.find_spec failure
  have earliest := Nat.find_min' failure (show fails last from ⟨ordered,laterLight⟩)
  obtain ⟨j,fromFirst,before,action,t,p,event,fromIncoming,attachment,_⟩ :=
    later_light_boundary_port_has_entry W run after coverage distinct localBound peerBound
      inside outside light
  have stillOutside : ¬ (BranchGraph W (r.stateAt (j+1))).Reachable root (W.target q) :=
    fun path => outside (path.mono (branch_graph_mono W run.2 (Nat.succ_le_of_lt before)))
  have sourceJoined : (BranchGraph W (r.stateAt (j+1))).Reachable root (W.source p) := by
    rw [attachment.1]
    exact (component_after_one_edge _ attachment.2.1 attachment.2.2).2 (Or.inr (Reachable.refl _))
  have outsideIncoming : ¬ (BranchGraph W (r.stateAt j)).Reachable (W.source p) (W.target q) :=
    fun path => stillOutside (sourceJoined.trans (path.mono (branch_graph_mono W run.2 (Nat.le_succ j))))
  have attachmentBound : W.weight threshold ≤ W.weight p := by
    by_contra notBound
    have reversed : W.weight (W.reverse p) < W.weight threshold := by
      rw [W.weight_reverse]
      exact Nat.lt_of_not_ge notBound
    apply Nat.find_min failure before
    exact ⟨fromFirst,W.reverse p,by simpa only [W.source_reverse] using attachment.2.1,
      by simpa only [W.target_reverse] using attachment.2.2,reversed⟩
  refine ⟨j,fromFirst,before.trans_le earliest,action,t,p,q,event,attachment,
    fromIncoming,outsideIncoming,light,attachmentBound,?_⟩
  intro cert
  have adjacent : W.graph.Adj (W.source q) (W.target q) := (W.adjacent_iff ..).2 ⟨q,rfl,rfl⟩
  have bound := cert.2.2.2 _ _ fromIncoming outsideIncoming adjacent
  rw [←W.correct_weight p,←W.correct_weight q] at bound
  exact light.not_ge (attachmentBound.trans bound)



end DistributedAlgorithms.GHS.Protocol

