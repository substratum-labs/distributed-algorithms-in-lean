import DistributedAlgorithms.IOA.AsyncHybridBFSWorkParents

namespace DistributedAlgorithms.HybridBFS.DelayedSeed

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node]

/-- A frontier process waits for an explicit start message. The other
processes already accept bounded search traffic tagged for the block. -/
structure LocalState (Edge : Type) where
  work : HybridBFS.Local Edge
  started : Bool

def project (G : Wiring Node Edge) (i : Node) (b : Block) (frontier : Bool)
    (s : LocalState Edge) : HybridBFS.Local Edge :=
  if frontier = true ∧ s.started = false then
    {s.work with pending := advertise G i b b.base s.work.pending}
  else s.work

def activate (G : Wiring Node Edge) (i : Node) (b : Block) (frontier : Bool)
    (s : LocalState Edge) : LocalState Edge :=
  ⟨project G i b frontier s,true⟩

def acceptSearch (G : Wiring Node Edge) (i : Node) (b : Block) (e : Edge)
    (m : Frame) (s : LocalState Edge) : LocalState Edge :=
  {s with work := receive G i b e m s.work}

omit [DecidableEq Node] in
theorem seeded_receive_no_change {G : Wiring Node Edge} (i : Node) (b : Block) (e : Edge)
    (m : Frame) (s : HybridBFS.Local Edge) (frontier : s.distance = some b.base)
    [DecidableEq Node] :
    receive G i b e m s = s :=
  settled_distance_unchanged i b e m s frontier le_rfl

/-- A start message materializes the frontier seed already present in
the projection, so the work-only execution has no extra event. -/
theorem activation_erases (G : Wiring Node Edge) (i : Node) (b : Block) (frontier : Bool)
    (s : LocalState Edge) :
    project G i b frontier (activate G i b frontier s) = project G i b frontier s := by
  simp [project,activate]

/-- An unstarted frontier is already exact and cannot be improved by a
search frame. Elsewhere the delayed-seed projection is the identity. -/
theorem search_receive_projects (G : Wiring Node Edge) (i : Node) (b : Block)
    (frontier : Bool) (s : LocalState Edge) (e : Edge) (m : Frame)
    (initialDepth : frontier = true → s.work.distance = some b.base) :
    project G i b frontier (acceptSearch G i b e m s) =
      receive G i b e m (project G i b frontier s) := by
  by_cases wait : frontier = true ∧ s.started = false
  · have exactDepth : s.work.distance = some b.base := initialDepth wait.1
    have received := seeded_receive_no_change (G := G) i b e m s.work exactDepth
    have projected : (project G i b frontier s).distance = some b.base := by
      simp [project,wait,exactDepth]
    rw [seeded_receive_no_change (G := G) i b e m _ projected]
    simp [acceptSearch,received]
  · simp [project,acceptSearch,wait]

/-- The eager and delayed initialization differ only in whether the
frontier seed is still virtual. -/
theorem unstarted_initial_projects (G : Wiring Node Edge) (i : Node) (b : Block)
    (distance : Option Nat) (parent : Option Edge) :
    project G i b (decide (distance = some b.base))
      ⟨⟨distance,parent,fun _ => []⟩,false⟩ =
        seed G i b ⟨distance,parent,fun _ => []⟩ := by
  by_cases known : distance = some b.base <;> simp [project,seed,known]

end DistributedAlgorithms.HybridBFS.DelayedSeed
