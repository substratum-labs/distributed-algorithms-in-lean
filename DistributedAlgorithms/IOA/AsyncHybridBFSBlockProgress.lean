import DistributedAlgorithms.IOA.AsyncHybridBFSSuccessorSnapshot

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (ball frontier)

variable {Node Edge : Type} {G : Wiring Node Edge} {root : Node} {b : Block}

/-- If a positive-width completed block adds no vertex, even its first
new layer is empty. Every root-reachable vertex is already in the old
ball. This conclusion does not require knowledge of the diameter. -/
theorem no_growth_covers_component (positive : 0 < b.width)
    (noNew : ∀ i d, b.base < d → d ≤ b.limit → i ∉ frontier G root d) :
    ∀ i n, HopWalk G root i n → i ∈ ball G root b.base := by
  classical
  intro i n walk
  induction walk with
  | zero => exact ⟨0,Nat.zero_le _,HopWalk.zero⟩
  | @extend e n prior ih =>
    obtain ⟨short,inside,route⟩ := ih
    have target : HopWalk G root (G.target e) (short+1) := .extend (e := e) route
    by_cases fit : short+1 ≤ b.base
    · exact ⟨short+1,fit,target⟩
    · have path : ∃ k, HopWalk G root (G.target e) k := ⟨short+1,target⟩
      have best := Nat.find_min' path target
      have minLayer : G.target e ∈ frontier G root (Nat.find path) := by
        exact ⟨Nat.find_spec path,fun _ earlier => Nat.find_min path earlier⟩
      have bounded : Nat.find path ≤ b.limit := by
        unfold Block.limit
        omega
      exact ⟨Nat.find path,Nat.le_of_not_gt (fun exceeds => noNew _ _ exceeds bounded minLayer),
        Nat.find_spec path⟩

/-- A report with no newly labeled node certifies full reachability
and the exact distance and parent outputs for that component. -/
theorem Control.no_growth_report_covers_component [DecidableEq Node] [DecidableEq Edge]
    {old : Node → Option Nat} {parents : Node → Option Edge}
    {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents) (positive : 0 < b.width)
    {n : Nat} {i : Node} {t : Control.Config Node Edge} (report : r.events.get? n = some (.respond i (),t))
    (noNew : ∀ i d, reportLabels (r.stateAt n) i = some d → d ≤ b.base) :
    (∀ j k, HopWalk G root j k → j ∈ ball G root b.base) ∧
    (∀ j d, reportLabels (r.stateAt n) j = some d ↔ j ∈ frontier G root d) ∧
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) := by
  have exact := (Control.actual_report_exact_with_parents run live oldExact oldParents report).2.1
  have covers := no_growth_covers_component (G := G) (root := root) (b := b) positive
    (fun j d past limit layer => (Nat.not_lt_of_ge (noNew j d ((exact j d).mpr ⟨limit,layer⟩)) past))
  refine ⟨covers,?_,Control.report_builds_next_parents run live oldExact oldParents report⟩
  intro j d
  constructor
  · intro installed
    exact ((exact j d).mp installed).2
  · intro layer
    obtain ⟨k,inside,walk⟩ := covers j d layer.1
    have least : d ≤ k := Nat.le_of_not_gt fun smaller => layer.2 k smaller walk
    exact (exact j d).mpr ⟨least.trans (inside.trans (Nat.le_add_right _ _)),layer⟩

end DistributedAlgorithms.HybridBFS
