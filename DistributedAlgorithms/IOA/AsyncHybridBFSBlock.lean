import DistributedAlgorithms.IOA.LayeredBFSReference

namespace DistributedAlgorithms.HybridBFS

open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} {G : Wiring Node Edge} {root : Node}

structure Block where
  base : Nat
  width : Nat

def Block.limit (b : Block) : Nat := b.base + b.width

structure Frame where
  base : Nat
  distance : Nat
  deriving DecidableEq, Nonempty

structure Local (Edge : Type) where
  distance : Option Nat
  parent : Option Edge
  pending : Edge → List Frame

def Better (trial : Nat) : Option Nat → Prop
  | none => True
  | some current => trial < current

instance (trial : Nat) (distance : Option Nat) : Decidable (Better trial distance) :=
  match distance with
  | none => isTrue trivial
  | some current => inferInstanceAs (Decidable (trial < current))

variable [DecidableEq Node]

/-- Each accepted label is advertised if the corresponding next hop
still lies within this block. No per-layer barrier is used. -/
def advertise (G : Wiring Node Edge) (i : Node) (b : Block) (d : Nat)
    (pending : Edge → List Frame) : Edge → List Frame :=
  fun e => if G.source e = i ∧ d < b.limit then pending e ++ [⟨b.base,d⟩] else pending e

/-- Seed only from the exact old frontier. Other activations come from
receiving a bounded search while this block is in flight. -/
def seed (G : Wiring Node Edge) (i : Node) (b : Block) (s : Local Edge) : Local Edge :=
  if s.distance = some b.base then {s with pending := advertise G i b b.base s.pending} else s

/-- A search is accepted on the current block tag, inside the new
distance interval, and only for a strict improvement. A later shorter
route changes the parent and immediately advertises the improved label. -/
def receive (G : Wiring Node Edge) (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) : Local Edge :=
  let candidate := frame.distance + 1
  if frame.base = b.base ∧ b.base < candidate ∧ candidate ≤ b.limit ∧
      Better candidate s.distance then
    { distance := some candidate
      parent := some e
      pending := advertise G i b candidate s.pending }
  else s

theorem receive_never_raises (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) {d : Nat} (old : s.distance = some d) :
    ∃ d' ≤ d, (receive G i b e frame s).distance = some d' := by
  simp only [receive]
  split
  · rename_i accepted
    have better := accepted.2.2.2
    rw [old] at better
    exact ⟨_,Nat.le_of_lt better,rfl⟩
  · exact ⟨d,le_rfl,old⟩

theorem eligible_receive_installs_no_more (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (tag : frame.base = b.base)
    (lower : b.base < frame.distance+1) (upper : frame.distance+1 ≤ b.limit) :
    ∃ d ≤ frame.distance+1, (receive G i b e frame s).distance = some d := by
  simp only [receive]
  split
  · exact ⟨_,le_rfl,rfl⟩
  · rename_i rejected
    have noImprovement : ¬ Better (frame.distance+1) s.distance :=
      fun better => rejected ⟨tag,lower,upper,better⟩
    cases old : s.distance with
    | none => exact (noImprovement (old ▸ trivial)).elim
    | some d =>
      rw [old] at noImprovement
      exact ⟨d,Nat.le_of_not_gt noImprovement,rfl⟩

theorem receive_preserves_walks (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (source : HopWalk G root (G.source e) frame.distance)
    (old : ∀ d, s.distance = some d → HopWalk G root (G.target e) d ∧ d ≤ b.limit) :
    ∀ d, (receive G (G.target e) b e frame s).distance = some d →
      HopWalk G root (G.target e) d ∧ d ≤ b.limit := by
  intro d stored
  simp only [receive] at stored
  split at stored
  · rename_i accepted
    have length : frame.distance+1 = d := Option.some.inj stored
    rw [← length]
    exact ⟨.extend (e := e) source,accepted.2.2.1⟩
  · exact old d stored

theorem settled_distance_unchanged (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) {d : Nat} (old : s.distance = some d) (settled : d ≤ b.base) :
    receive G i b e frame s = s := by
  apply ite_eq_right
  intro accepted
  have strictlyBetter := accepted.2.2.2
  rw [old] at strictlyBetter
  exact Nat.not_lt_of_ge (settled.trans accepted.2.1.le)
    strictlyBetter

theorem stale_search_ignored (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (stale : frame.base ≠ b.base) :
    receive G i b e frame s = s :=
  ite_eq_right (fun accepts => stale accepts.1)

/-- Remaining opportunities for improving a label within the block.
An unknown node can accept every admissible new depth once. -/
def remaining (b : Block) : Option Nat → Nat
  | none => b.width
  | some d => d - (b.base+1)

/-- Every accepted search spends one opportunity even when the network
has queued many stale advertisements. -/
theorem accepted_search_spends_opportunity (b : Block) (frame : Frame)
    (distance : Option Nat) (lower : b.base < frame.distance+1)
    (upper : frame.distance+1 ≤ b.limit) (better : Better (frame.distance+1) distance) :
    remaining b (some (frame.distance+1)) + 1 ≤ remaining b distance := by
  cases distance with
  | none =>
    simp only [remaining, Block.limit] at upper ⊢
    omega
  | some d =>
    change frame.distance+1 < d at better
    simp only [remaining]
    omega

/-- Waiting frames and future improvement opportunities are charged
to the same budget on each local port. A receive can append one frame
only when it consumes an opportunity. -/
theorem receive_preserves_port_budget (i : Node) (b : Block) (incoming port : Edge)
    (frame : Frame) (s : Local Edge) :
    ((receive G i b incoming frame s).pending port).length +
      remaining b (receive G i b incoming frame s).distance ≤
      (s.pending port).length + remaining b s.distance := by
  simp only [receive]
  split
  · rename_i accepted
    have spent := accepted_search_spends_opportunity b frame s.distance
      accepted.2.1 accepted.2.2.1 accepted.2.2.2
    simp only [advertise]
    split
    · simp only [List.length_append, List.length_singleton]
      omega
    · omega
  · exact le_rfl

omit [DecidableEq Node] in
/-- If a completed block has delivered the required advertisements,
exactness through its new radius follows with no global ordering of
the receptions within the block. Earlier exact depths can stand in
for messages on edges already inside the old ball. -/
theorem exact_at_block_boundary (b : Block) (distance : Node → Option Nat)
    (sound : ∀ i d, distance i = some d → HopWalk G root i d ∧ d ≤ b.limit)
    (old : ∀ i d, i ∈ frontier G root d → d ≤ b.base → distance i = some d)
    (closed : ∀ e d, distance (G.source e) = some d → b.base ≤ d → d < b.limit →
      ∃ g ≤ d+1, distance (G.target e) = some g) :
    ∀ i d, distance i = some d ↔ d ≤ b.limit ∧ i ∈ frontier G root d := by
  classical
  have cover {i n} (walk : HopWalk G root i n) (budget : n ≤ b.limit) :
      ∃ g ≤ n, distance i = some g := by
    induction walk with
    | zero =>
      exact ⟨0,le_rfl,old root 0 ⟨.zero,fun h small => (Nat.not_lt_zero h small).elim⟩ (Nat.zero_le _)⟩
    | @extend e k walk ih =>
      obtain ⟨g,short,source⟩ := ih (by omega)
      by_cases inner : g < b.base
      · have target : HopWalk G root (G.target e) (g+1) := .extend (e := e) (sound _ _ source).1
        let witness : ∃ h, HopWalk G root (G.target e) h := ⟨g+1,target⟩
        have least := Nat.find_min' witness target
        exact ⟨Nat.find witness,by omega,
          old _ _ ⟨Nat.find_spec witness,fun h small => Nat.find_min witness small⟩ (by omega)⟩
      · have outer : b.base ≤ g := Nat.le_of_not_gt inner
        obtain ⟨d,shorter,found⟩ := closed e g source outer (by omega)
        exact ⟨d,by omega,found⟩
  intro i d
  constructor
  · intro stored
    obtain ⟨walk,bound⟩ := sound i d stored
    refine ⟨bound,walk,?_⟩
    intro h shorter path
    obtain ⟨alternative,le,other⟩ := cover path (by omega)
    have same := Option.some.inj (stored.symm.trans other)
    omega
  · rintro ⟨budget,witness,least⟩
    obtain ⟨g,le,found⟩ := cover witness budget
    have ge := Nat.le_of_not_gt (fun shorter => least g shorter (sound _ _ found).1)
    have same : g = d := Nat.le_antisymm le ge
    exact same ▸ found

end DistributedAlgorithms.HybridBFS
