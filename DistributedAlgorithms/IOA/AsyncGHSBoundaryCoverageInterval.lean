import DistributedAlgorithms.IOA.AsyncGHSBoundaryGrowth

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- An edge with both endpoints on the same side of an old
component boundary cannot change that component. -/
theorem component_unchanged_by_internal_or_external_edge {V : Type}
    (G : SimpleGraph V) {root u v x : V}
    (sameSide : G.Reachable root u ↔ G.Reachable root v) :
    (G ⊔ edge u v).Reachable root x ↔ G.Reachable root x := by
  have closed {a b : V} (walk : (G ⊔ edge u v).Walk a b)
      (start : G.Reachable root a) : G.Reachable root b := by
    induction walk with
    | nil => exact start
    | @cons a b c next rest ih =>
      apply ih
      rcases next with old | joined
      · exact start.trans old.reachable
      · obtain ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ := (edge_adj ..).1 joined
        · exact sameSide.mp start
        · exact sameSide.mpr start
  constructor
  · rintro ⟨walk⟩
    exact closed walk (Reachable.refl _)
  · exact fun old => old.mono le_sup_left

/-- The port points from an outside old component into the covered
one, and its edge is the whole undirected graph change. -/
def IncomingBranchAttachment (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) (root : Node) (p : Port) : Prop :=
  BranchGraph W (r.stateAt (j+1)) =
    BranchGraph W (r.stateAt j) ⊔ edge (W.target p) (W.source p) ∧
  (BranchGraph W (r.stateAt j)).Reachable root (W.target p) ∧
  ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.source p)

omit [DecidableEq Node] in
private theorem coverage_kept_by_same_component
    {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}
    {j root k peer a} (coverage : WinningConnectAttachmentCoverage W r j root k peer a)
    (same : ∀ x, (BranchGraph W (r.stateAt (j+1))).Reachable root x ↔
      (BranchGraph W (r.stateAt j)).Reachable root x) :
    WinningConnectAttachmentCoverage W r (j+1) root k peer a := by
  intro q inside outside
  have evidence := coverage q ((same _).mp inside) (fun path => outside ((same _).mpr path))
  exact evidence.extend_boundary_observation (Nat.le_succ j)

/-- Coverage persists in an actual event unless a new component
joins without its own lightest-cut certificate for that attachment. -/
theorem winning_coverage_step_or_uncertified_attachment
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {j root k peer a action t} (event : r.events.get? j = some (action,t))
    (coverage : WinningConnectAttachmentCoverage W r j root k peer a) :
    WinningConnectAttachmentCoverage W r (j+1) root k peer a ∨
      ∃ p, IncomingBranchAttachment W r j root p ∧
        ¬ LightestOutgoingAt W r j (W.source p) p := by
  classical
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have attach (p : Port) (incoming : IncomingBranchAttachment W r j root p) :
      WinningConnectAttachmentCoverage W r (j+1) root k peer a ∨
        ∃ p, IncomingBranchAttachment W r j root p ∧
          ¬ LightestOutgoingAt W r j (W.source p) p := by
    by_cases cut : LightestOutgoingAt W r j (W.source p) p
    · exact Or.inl (winning_coverage_after_certified_attachment W
        incoming.1 incoming.2.1 incoming.2.2 cut coverage)
    · exact Or.inr ⟨p,incoming,cut⟩
  rcases branch_graph_step_eq_or_add_edge W run event with same | ⟨e,fresh,marked,join⟩
  · rw [←post] at same
    exact Or.inl (coverage_kept_by_same_component coverage (fun x => by rw [same]))
  · rw [←post] at join
    by_cases sameSide : (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ↔
        (BranchGraph W (r.stateAt j)).Reachable root (W.target e)
    · exact Or.inl (coverage_kept_by_same_component coverage (fun x => by
        rw [join]
        exact component_unchanged_by_internal_or_external_edge _ sameSide))
    · by_cases source : (BranchGraph W (r.stateAt j)).Reachable root (W.source e)
      · have target : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) :=
          fun has => sameSide ⟨fun _ => has,fun _ => source⟩
        apply attach (W.reverse e)
        simpa only [IncomingBranchAttachment,W.source_reverse,W.target_reverse]
          using (show BranchGraph W (r.stateAt (j+1)) =
            BranchGraph W (r.stateAt j) ⊔ edge (W.source e) (W.target e) ∧
            (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
            ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) from
            ⟨join,source,target⟩)
      · have target : (BranchGraph W (r.stateAt j)).Reachable root (W.target e) := by
          by_contra missing
          exact sameSide ⟨fun h => (source h).elim,fun h => (missing h).elim⟩
        exact attach e ⟨by rw [join,edge_comm (W.source e) (W.target e)],target,source⟩

/-- A first loss of established boundary coverage over an execution
interval exposes a real attachment with no earlier lightest-edge
certificate for the incoming side in its full prestate component. -/
theorem winning_coverage_failure_has_uncertified_attachment
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {first last root k peer a} (ordered : first ≤ last)
    (initial : WinningConnectAttachmentCoverage W r first root k peer a)
    (missing : ¬ WinningConnectAttachmentCoverage W r last root k peer a) :
    ∃ j, first ≤ j ∧ j < last ∧
      (∀ h, first ≤ h → h ≤ j → WinningConnectAttachmentCoverage W r h root k peer a) ∧
      (¬ WinningConnectAttachmentCoverage W r (j+1) root k peer a) ∧
      ∃ action t p, r.events.get? j = some (action,t) ∧
        IncomingBranchAttachment W r j root p ∧
        ¬ LightestOutgoingAt W r j (W.source p) p := by
  classical
  let fails (h : Nat) := first ≤ h ∧ ¬ WinningConnectAttachmentCoverage W r h root k peer a
  have someFailure : ∃ h, fails h := ⟨last,ordered,missing⟩
  have leastFailure : ∃ h, fails h ∧ h ≤ last ∧ ∀ i, i < h → ¬ fails i :=
    ⟨Nat.find someFailure, Nat.find_spec someFailure,
      Nat.find_min' someFailure ⟨ordered,missing⟩, fun _ earlier => Nat.find_min someFailure earlier⟩
  obtain ⟨h,⟨hfirst,failed⟩,hlast,minimal⟩ := leastFailure
  cases h with
  | zero =>
    have atZero : first = 0 := Nat.eq_zero_of_le_zero hfirst
    exact (failed (atZero ▸ initial)).elim
  | succ j =>
    have before : first ≤ j := by
      by_contra tooLate
      have equal : first = j + 1 := Nat.le_antisymm hfirst (Nat.lt_of_not_ge tooLate)
      exact failed (equal ▸ initial)
    have retainedThrough (i : Nat) (lower : first ≤ i) (upper : i ≤ j) :
        WinningConnectAttachmentCoverage W r i root k peer a := by
      by_contra absent
      exact minimal i (Nat.lt_succ_of_le upper) ⟨lower,absent⟩
    have previous := retainedThrough j before (Nat.le_refl j)
    refine ⟨j,before,Nat.lt_of_succ_le hlast,retainedThrough,failed,?_⟩
    cases event : r.events.get? j with
    | none =>
      have unchanged : r.stateAt (j+1) = r.stateAt j := by simp only [Path.stateAt,event]
      have retained := coverage_kept_by_same_component previous (fun x => by rw [unchanged])
      exact (failed retained).elim
    | some hit =>
      obtain ⟨action,t⟩ := hit
      rcases winning_coverage_step_or_uncertified_attachment W run event previous with
        retained | ⟨p,attachment,uncertified⟩
      · exact (failed retained).elim
      · exact ⟨action,t,p,rfl,attachment,uncertified⟩


end DistributedAlgorithms.GHS.Protocol

