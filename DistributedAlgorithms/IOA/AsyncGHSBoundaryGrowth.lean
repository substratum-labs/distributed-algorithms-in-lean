import DistributedAlgorithms.IOA.AsyncGHSBranchSingleEdge
import DistributedAlgorithms.IOA.AsyncGHSBoundaryAttachment

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Adding an edge from a component to a vertex outside it joins
exactly the two old components. The proof follows an actual walk
in the graph with the new edge. -/
theorem component_after_one_edge {V : Type} (G : SimpleGraph V) {root u v x : V}
    (inside : G.Reachable root u) (outside : ¬ G.Reachable root v) :
    (G ⊔ edge u v).Reachable root x ↔ G.Reachable root x ∨ G.Reachable v x := by
  classical
  have distinct : u ≠ v := fun same => outside (same ▸ inside)
  have closed {a b : V} (walk : (G ⊔ edge u v).Walk a b)
      (start : G.Reachable root a ∨ G.Reachable v a) :
      G.Reachable root b ∨ G.Reachable v b := by
    induction walk with
    | nil => exact start
    | @cons a b c next rest ih =>
      apply ih
      rcases next with old | joined
      · exact start.imp (fun path => path.trans old.reachable) (fun path => path.trans old.reachable)
      · obtain ⟨⟨_,rfl⟩ | ⟨_,rfl⟩,_⟩ := (edge_adj ..).1 joined
        · exact Or.inr (Reachable.refl _)
        · exact Or.inl inside
  constructor
  · rintro ⟨walk⟩
    exact closed walk (Or.inl (Reachable.refl _))
  · rintro (old | other)
    · exact old.mono le_sup_left
    · have joined : (G ⊔ edge u v).Adj u v :=
        Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl,rfl⟩,distinct⟩)
      exact (inside.mono le_sup_left).trans (joined.reachable.trans (other.mono le_sup_left))

omit [DecidableEq Node] in
/-- A historical bound witness can be used at any later comparison
of the component boundary. The historical observations stay fixed. -/
theorem ConnectBoundaryEvidence.extend_boundary_observation
    {W : WeightedLinks Node Port}
    {r : Path (Config Node Port) (Action Node Port)} {j m root k peer a e}
    (evidence : ConnectBoundaryEvidence W r j root k peer a e) (later : j ≤ m) :
    ConnectBoundaryEvidence W r m root k peer a e := by
  induction evidence with
  | reported exchange probeBefore historical outside value =>
    exact .reported exchange probeBefore (historical.trans later) outside value
  | wakeAttachment earlier woke attachment ih =>
    exact .wakeAttachment (earlier.trans_le later) woke ih
  | fragmentAttachment earlier cut inside outside attachment ih =>
    exact .fragmentAttachment (earlier.trans_le later) cut inside outside ih

omit [DecidableEq Node] in
/-- If a single Branch addition attaches a different component by
one of its lightest outgoing edges, the old side's coverage extends
across that attachment. Old-side boundary evidence is reused.
The new side uses the evidence for the attachment, in reverse,
and its own earlier cut minimum. -/
theorem winning_coverage_after_certified_attachment
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    {j root k peer a p}
    (join : BranchGraph W (r.stateAt (j+1)) =
      BranchGraph W (r.stateAt j) ⊔ edge (W.target p) (W.source p))
    (oldSide : (BranchGraph W (r.stateAt j)).Reachable root (W.target p))
    (newSide : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.source p))
    (certified : LightestOutgoingAt W r j (W.source p) p)
    (coverage : WinningConnectAttachmentCoverage W r j root k peer a) :
    WinningConnectAttachmentCoverage W r (j+1) root k peer a := by
  intro q inside outside
  have earlierOutside {x : Node}
      (path : (BranchGraph W (r.stateAt j)).Reachable x (W.target q))
      (base : (BranchGraph W (r.stateAt (j+1))).Reachable root x) : False := by
    apply outside
    exact base.trans (path.mono (by rw [join]; exact le_sup_left))
  rw [join,component_after_one_edge _ oldSide newSide] at inside
  rcases inside with oldVertex | attachedVertex
  · have oldOutside : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target q) :=
      fun path => earlierOutside path (Reachable.refl _)
    exact (coverage q oldVertex oldOutside).extend_boundary_observation (Nat.le_succ j)
  · have boundary : ConnectBoundaryEvidence W r j root k peer a (W.reverse p) :=
      coverage (W.reverse p) (by simpa only [W.source_reverse] using oldSide)
        (by simpa only [W.target_reverse] using newSide)
    have afterPath : (BranchGraph W (r.stateAt (j+1))).Reachable root (W.source p) := by
      rw [join, component_after_one_edge _ oldSide newSide]
      exact Or.inr (Reachable.refl _)
    exact .fragmentAttachment (Nat.lt_succ_self j) certified attachedVertex
      (fun path => earlierOutside path afterPath)
      (boundary.extend_boundary_observation (Nat.le_succ j))

omit [DecidableEq Node] in
/-- If an isolated vertex joins by its wake edge, its singleton
minimum suffices to extend coverage. No Accept or Report from
the just-awakened vertex is needed. -/
theorem winning_coverage_after_isolated_wake
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    {j root k peer a p tag}
    (join : BranchGraph W (r.stateAt (j+1)) =
      BranchGraph W (r.stateAt j) ⊔ edge (W.target p) (W.source p))
    (oldSide : (BranchGraph W (r.stateAt j)).Reachable root (W.target p))
    (newSide : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.source p))
    (isolated : ∀ x, (BranchGraph W (r.stateAt j)).Reachable (W.source p) x →
      x = W.source p)
    (woke : WakeConnect (W.incident (W.source p)) W.weight (r.stateAt j (.inl (W.source p))) p tag)
    (coverage : WinningConnectAttachmentCoverage W r j root k peer a) :
    WinningConnectAttachmentCoverage W r (j+1) root k peer a := by
  apply winning_coverage_after_certified_attachment W join oldSide newSide _ coverage
  refine ⟨Reachable.refl _,fun path => newSide (oldSide.trans path.symm),
    (W.adjacent_iff ..).2 ⟨p,rfl,rfl⟩,?_⟩
  intro x y inside outside edge
  have same := isolated x inside
  subst x
  obtain ⟨q,source,target⟩ := (W.adjacent_iff ..).1 edge
  have minimum := (least_spec W.weight woke.2.1).2 q ((W.incident_exact _ _).mpr source)
  rwa [W.correct_weight,W.correct_weight,source,target] at minimum


end DistributedAlgorithms.GHS.Protocol

