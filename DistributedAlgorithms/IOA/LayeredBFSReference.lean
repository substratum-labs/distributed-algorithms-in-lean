import DistributedAlgorithms.IOA.AsyncBellmanFordBFS

namespace DistributedAlgorithms.LayeredBFS

open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} (G : Wiring Node Edge) (root : Node)

/-- Nodes with a rooted walk of at most the specified length. -/
def ball (depth : Nat) : Set Node :=
  {i | ∃ h ≤ depth, HopWalk G root i h}

/-- Nodes whose first possible search depth is the current depth. -/
def frontier (depth : Nat) : Set Node :=
  {i | HopWalk G root i depth ∧ ∀ h < depth, ¬ HopWalk G root i h}

def advance (depth : Nat) : Set Node :=
  ball G root depth ∪ {i | ∃ e, G.source e ∈ frontier G root depth ∧ G.target e = i}

theorem ball_zero : ball G root 0 = {root} := by
  ext i
  constructor
  · rintro ⟨h,bound,walk⟩
    have zero : h = 0 := by omega
    subst h
    cases walk
    rfl
  · intro eq
    have same : i = root := eq
    subst i
    exact ⟨0,le_rfl,.zero⟩

theorem ball_mono {i : Node} {a b : Nat} (old : i ∈ ball G root a) (later : a ≤ b) :
    i ∈ ball G root b := by
  obtain ⟨h,bound,witness⟩ := old
  exact ⟨h,bound.trans later,witness⟩

/-- A single complete frontier expansion gives exactly the next bounded
hop ball. An edge from a strictly earlier layer cannot discover a new
vertex this time, since its target already has a short enough walk. -/
theorem advance_eq_ball (depth : Nat) : advance G root depth = ball G root (depth+1) := by
  classical
  ext i
  constructor
  · rintro (known | ⟨e,source,eq⟩)
    · exact ball_mono G root known (Nat.le_succ depth)
    · subst i
      exact ⟨depth+1,le_rfl,.extend (e := e) source.1⟩
  · rintro ⟨h,bound,walk⟩
    by_cases early : h ≤ depth
    · exact Or.inl ⟨h,early,walk⟩
    · have last : h = depth+1 := by omega
      subst h
      cases walk with
      | extend previous =>
        rename_i e
        by_cases older : ∃ h < depth, HopWalk G root (G.source e) h
        · obtain ⟨h,lt,prior⟩ := older
          exact Or.inl ⟨h+1,by omega,.extend (e := e) prior⟩
        · exact Or.inr ⟨e,⟨previous,fun h lt hw => older ⟨h,lt,hw⟩⟩,rfl⟩

/-- The first sender of a search to a newly reached vertex is a
valid shortest-path parent for the one-layer phase. -/
theorem new_route_is_shortest (depth : Nat) (e : Edge)
    (source : G.source e ∈ frontier G root depth)
    (notKnown : G.target e ∉ ball G root depth) :
    G.target e ∈ frontier G root (depth+1) :=
  ⟨.extend (e := e) source.1,fun h earlier walk => notKnown ⟨h,by omega,walk⟩⟩

/-- Skipping an edge that returns to a previously discovered vertex does
not change the outcome of one phase. This applies to reverse parent ports. -/
theorem advance_with_omissions (depth : Nat) (allowed : Edge → Prop)
    (onlyOld : ∀ e, G.source e ∈ frontier G root depth → ¬ allowed e →
      G.target e ∈ ball G root depth) :
    ball G root depth ∪ {i | ∃ e, G.source e ∈ frontier G root depth ∧ allowed e ∧ G.target e = i} =
      ball G root (depth+1) := by
  classical
  rw [← advance_eq_ball]
  ext i
  constructor
  · rintro (known | ⟨e,fr,_,eq⟩)
    · exact Or.inl known
    · exact Or.inr ⟨e,fr,eq⟩
  · rintro (known | ⟨e,fr,eq⟩)
    · exact Or.inl known
    · by_cases sends : allowed e
      · exact Or.inr ⟨e,fr,sends,eq⟩
      · exact Or.inl (eq ▸ onlyOld e fr sends)

/-- Stabilization of the hop ball at consecutive layers implies that
every vertex reachable from the root already belongs to that ball. -/
theorem unchanged_ball_complete (depth : Nat) (finished : ball G root (depth+1) = ball G root depth)
    {i : Node} {h : Nat} (walk : HopWalk G root i h) : i ∈ ball G root depth := by
  induction walk with
  | zero => exact ⟨0,Nat.zero_le _, .zero⟩
  | @extend e previous _ ih =>
    obtain ⟨k,limited,prior⟩ := ih
    rw [← finished]
    exact ⟨k+1,Nat.succ_le_succ limited,.extend (e := e) prior⟩

/-- A block with several completed unit expansions selects the same ball
as advancing to the corresponding hop depth. This is the phase reference
for hybrid exploration. -/
theorem completed_block (start layers : Nat) (seen : Nat → Set Node)
    (first : seen 0 = ball G root start)
    (completeStep : ∀ k < layers, seen k = ball G root (start+k) → seen (k+1) = advance G root (start+k)) :
    seen layers = ball G root (start+layers) := by
  have exactAt (k : Nat) (within : k ≤ layers) : seen k = ball G root (start+k) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      rw [completeStep k (by omega) (ih (by omega)),advance_eq_ball,Nat.add_assoc]
  exact exactAt layers le_rfl

end DistributedAlgorithms.LayeredBFS
