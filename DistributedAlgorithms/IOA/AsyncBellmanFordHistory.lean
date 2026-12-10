import DistributedAlgorithms.IOA.AsyncBellmanFordModel

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)

def owner (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .invoke i _ | .respond i _ | .internal i _ | .stop i => i

theorem owner_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) :
    localStep G w (owner G a) (node s (owner G a)) a (node t (owner G a)) := by
  have part : Participates (process G root w (owner G a)) (node s (owner G a)) a (node t (owner G a)) :=
    move.2 (.inl (owner G a))
  cases a <;>
    simpa [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem other_node {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) {i : Node} (different : owner G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G root w i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;> simp_all [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

/-- A finite estimate is available forever afterward and can only improve. -/
theorem distance_persists (run : r.IsExecution (network G root w))
    {i : Node} {a b : Nat} (later : a ≤ b) {old : ℝ≥0} (known : (node (r.stateAt a) i).distance = some old) :
    ∃ new ≤ old, (node (r.stateAt b) i).distance = some new := by
  induction later with
  | refl => exact ⟨old,le_rfl,known⟩
  | @step cut _ earlier =>
    obtain ⟨v,le,held⟩ := earlier
    cases hit : r.events.get? cut with
    | none => exact ⟨v,le,by simpa [Path.stateAt,hit] using held⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G a = i
      · subst i
        obtain ⟨new,smaller,holds⟩ := local_distance_nonincreasing G w (owner_step move) held
        exact ⟨new,smaller.trans le,holds⟩
      · rw [other_node move here]
        exact ⟨v,le,held⟩

theorem root_distance_zero (run : r.IsExecution (network G root w)) (k : Nat) :
    (node (r.stateAt k) root).distance = some 0 := by
  have start : node (r.stateAt 0) root = initial G root root := run.1 (.inl root)
  have initialZero : (node (r.stateAt 0) root).distance = some 0 := by rw [start]; simp only [initial,ite_true]
  obtain ⟨distance,atMost,stored⟩ := distance_persists run (Nat.zero_le k) initialZero
  rw [le_antisymm atMost zero_le] at stored
  exact stored

end DistributedAlgorithms.AsyncBellmanFord
