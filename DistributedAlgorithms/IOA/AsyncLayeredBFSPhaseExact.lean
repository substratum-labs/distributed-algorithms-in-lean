import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseOrigin

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def ExactThrough (s : Config Node Edge) (h : Nat) : Prop :=
  ∀ i d, (node s i).depth = some d ↔ d ≤ h ∧ i ∈ frontier G root d

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem ball_has_minimal_layer {i : Node} {h : Nat}
    (reachable : i ∈ ball G root h) : ∃ d ≤ h, i ∈ frontier G root d := by
  classical
  obtain ⟨d,bound,witness⟩ := reachable
  let path (len : Nat) := HopWalk G root i len
  have existsPath : ∃ len, path len := ⟨d,witness⟩
  exact ⟨Nat.find existsPath,(Nat.find_min' existsPath witness).trans bound,
    Nat.find_spec existsPath,fun _ shorter => Nat.find_min existsPath shorter⟩

/-- At an actual phase close every recorded distance is exactly the minimum
hop distance, and every vertex within the new radius is discovered. This is
the safety step from an exact, reciprocally registered start snapshot. -/
theorem root_completion_exact_next_layer (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (oldExact : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) := by
  have known (i : Node) (member : i ∈ ball G root h) :
      ∃ d, (node (r.stateAt a) i).depth = some d := by
    obtain ⟨d,bound,layer⟩ := ball_has_minimal_layer member
    exact ⟨d,(oldExact i d).mpr ⟨bound,layer⟩⟩
  have complete {i : Node} (member : i ∈ ball G root (h+1)) :
      ∃ d, (node (r.stateAt b) i).depth = some d :=
    root_completion_discovers_next_ball run live span (root_entry_has_no_later_phase run ready)
      reciprocal known (fun i boundary => (oldExact i h).mpr ⟨le_rfl,boundary⟩) closed member
  have sound (i : Node) (d : Nat) (value : (node (r.stateAt b) i).depth = some d) :
      d ≤ h+1 ∧ i ∈ frontier G root d := by
    cases old : (node (r.stateAt a) i).depth with
    | some g =>
      have same : d = g := Option.some.inj (value.symm.trans (depth_persists run span old))
      subst g
      obtain ⟨bound,exactDepth⟩ := (oldExact i d).mp old
      exact ⟨bound.trans (Nat.le_succ h),exactDepth⟩
    | none =>
      have bound := recorded_depth_le_root_stamp run value
      rw [active_stamp run closed.1] at bound
      refine ⟨bound,recorded_depth_has_walk run b i d value,?_⟩
      intro g shorter witness
      obtain ⟨m,installed⟩ := known i ⟨g,by omega,witness⟩
      rw [old] at installed
      contradiction
  intro i d
  refine ⟨sound i d,?_⟩
  intro ⟨radius,exactDepth⟩
  obtain ⟨g,installed⟩ := complete ⟨d,radius,exactDepth.1⟩
  obtain ⟨_,exactOther⟩ := sound i g installed
  have ge : d ≤ g := Nat.le_of_not_gt (fun smaller => exactDepth.2 g smaller exactOther.1)
  have le : g ≤ d := Nat.le_of_not_gt (fun smaller => exactOther.2 d smaller exactDepth.1)
  have eq := Nat.le_antisymm le ge
  exact eq ▸ installed

/-- Initially the exact radius-zero snapshot and the reciprocal registration
condition follow from the local initialization. -/
theorem initial_exact_zero (run : r.IsExecution (network G root)) :
    ExactThrough (G := G) (root := root) (r.stateAt 0) 0 := by
  intro i d
  have initial : node (r.stateAt 0) i = start root i := run.1 (.inl i)
  rw [initial]
  constructor
  · intro stored
    by_cases here : i = root
    · subst i
      have zero : 0 = d := Option.some.inj (by simpa [start] using stored)
      subst d
      exact ⟨le_rfl,.zero,fun _ early => (Nat.not_lt_zero _ early).elim⟩
    · simp [start,here] at stored
  · intro ⟨bound,exactDepth⟩
    have zero : d = 0 := Nat.eq_zero_of_le_zero bound
    subst d
    have path := exactDepth.1
    cases path
    simp [start]

theorem first_phase_exact (run : r.IsExecution (network G root)) (live : NoStops r)
    {b : Nat} (closed : CompletedAt r root 0 b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) 1 := by
  have initial (i : Node) : node (r.stateAt 0) i = start root i := run.1 (.inl i)
  apply root_completion_exact_next_layer run live (a := 0) (Nat.zero_le b) _ _ (initial_exact_zero run) closed
  · simp [initial,start]
  · intro e parent
    simp [initial,start] at parent

/-- Once a snapshot is exact through a radius, it stays exact until the
root can raise the bound. Stored depths persist, and any later stored depth
below the same cap was already represented at the earlier snapshot. -/
theorem exact_layer_persists_under_stamp_bound (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b) (old : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (cap : stamp (node (r.stateAt b) root) ≤ h) :
    ExactThrough (G := G) (root := root) (r.stateAt b) h := by
  intro i d
  constructor
  · intro now
    have depthBound := (recorded_depth_le_root_stamp run now).trans cap
    have walk := recorded_depth_has_walk run b i d now
    obtain ⟨g,inRange,layer⟩ := ball_has_minimal_layer ⟨d,depthBound,walk⟩
    have was := (old i g).mpr ⟨inRange,layer⟩
    have same : d = g := Option.some.inj (now.symm.trans (depth_persists run span was))
    exact same.symm ▸ ⟨inRange,layer⟩
  · intro expected
    exact depth_persists run span ((old i d).mpr expected)

/-- No distance bookkeeping can disturb an exact layer between the root's
completion of the preceding phase and its next actual advance boundary. -/
theorem exact_layer_carries_to_advance (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b) (old : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (ready : (node (r.stateAt b) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt b) h :=
  exact_layer_persists_under_stamp_bound run span old (root_entry_has_no_later_phase run ready root)

end DistributedAlgorithms.LayeredBFS
