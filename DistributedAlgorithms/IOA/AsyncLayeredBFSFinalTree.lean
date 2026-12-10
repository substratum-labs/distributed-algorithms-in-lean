import DistributedAlgorithms.IOA.AsyncLayeredBFSExplorationCost

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem finish_depth_already_known (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h q : Nat} {i : Node} {d : Nat}
    (finish : RootFinishesAt r root b h) (later : b ≤ q)
    (present : (node (r.stateAt q) i).depth = some d) :
    (node (r.stateAt b) i).depth = some d := by
  classical
  obtain ⟨active,t,hit,done⟩ := finish
  have exactAtB := root_finish_certifies_shortest_hops run live hit active done
  let walks (n : Nat) := HopWalk G root i n
  have reachable : ∃ n, walks n := ⟨d,recorded_depth_has_walk run q i d present⟩
  let shortest := Nat.find reachable
  have min : i ∈ frontier G root shortest :=
    ⟨Nat.find_spec reachable,fun _ less => Nat.find_min reachable less⟩
  have early := (exactAtB i shortest).mpr min
  have eq : shortest = d := Option.some.inj ((depth_persists run later early).symm.trans present)
  exact eq ▸ early

/-- Every parent installed anywhere in the entire actual execution is in
the final tree. Before the root finish this follows from persistence; after
the root finish the vertex's witnessed walk implies that it was already known
at the certified boundary, with the same fixed parent. -/
theorem every_installed_parent_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h q : Nat} {e : Edge} (finish : RootFinishesAt r root b h)
    (held : (node (r.stateAt q) (G.target e)).parent = some e) :
    (node (r.stateAt b) (G.target e)).parent = some e := by
  rcases le_total q b with earlier | later
  · exact parent_persists run earlier held
  · obtain ⟨_,d,_,depth⟩ := actual_parent_depth run q held
    have early := finish_depth_already_known run live finish later depth
    exact (known_parent_constant run later early).symm.trans held

variable [Fintype Node] [Fintype Edge]

def treePorts (G : Wiring Node Edge) (s : Config Node Edge) : Finset Edge :=
  Finset.univ.filter fun e => (node s (G.target e)).parent = some e

/-- The physical port set of installed parents has at most one port per
nonroot node; parallel edge identities do not change the cardinality bound. -/
theorem tree_ports_le_nonroot_count (run : r.IsExecution (network G root)) (q : Nat) :
    (treePorts G (r.stateAt q)).card ≤ Fintype.card Node - 1 := by
  classical
  let edges := treePorts G (r.stateAt q)
  have usePort : ∀ e ∈ edges, (node (r.stateAt q) (G.target e)).parent = some e := by
    intro e mem
    exact (Finset.mem_filter.mp mem).2
  have inj : Set.InjOn G.target (↑edges : Set Edge) := by
    intro e inE d inD same
    have one := usePort e inE
    rw [same] at one
    exact Option.some.inj (one.symm.trans (usePort d inD))
  have rootDepth : (node (r.stateAt q) root).depth = some 0 := by
    have init : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    exact depth_persists run (Nat.zero_le q) (by simp [init,start])
  have inside : edges.image G.target ⊆ (Finset.univ.erase root : Finset Node) := by
    intro i member
    obtain ⟨e,has,eq⟩ := Finset.mem_image.mp member
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ i⟩
    intro atRoot
    have installed := usePort e has
    obtain ⟨_,g,_,depth⟩ := actual_parent_depth run q installed
    rw [eq,atRoot,rootDepth] at depth
    cases depth
  have cardinal := Finset.card_le_card inside
  rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem (Finset.mem_univ root)] at cardinal
  exact cardinal

end DistributedAlgorithms.LayeredBFS
