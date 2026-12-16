import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Finite.Lemmas

namespace DistributedAlgorithms.GHS

open SimpleGraph

variable {V W : Type} [Fintype V]

/-- A tree spanning the vertex set, using only edges of the network. -/
def SpanningTree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree

/-- The undirected edge weight is counted once. -/
noncomputable def weight [AddCommMonoid W] (w : Sym2 V → W) (T : SimpleGraph V) : W := by
  classical
  exact ∑ e ∈ T.edgeFinset, w e

theorem weight_eq_sum [AddCommMonoid W] (w : Sym2 V → W) (T : SimpleGraph V) [Fintype T.edgeSet] :
    weight w T = ∑ e ∈ T.edgeFinset, w e := by
  unfold weight
  exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

def IsMinimumTree [AddCommMonoid W] [LE W] (G : SimpleGraph V) (w : Sym2 V → W) (T : SimpleGraph V) : Prop :=
  SpanningTree G T ∧ ∀ U, SpanningTree G U → weight w T ≤ weight w U

theorem exists_minimum_tree [AddCommMonoid W] [LinearOrder W]
    {G : SimpleGraph V} (connected : G.Connected) (w : Sym2 V → W) :
    ∃ T, IsMinimumTree G w T := by
  classical
  obtain ⟨T, sub, tree⟩ := connected.exists_isTree_le
  let trees : Set (SimpleGraph V) := {U | SpanningTree G U}
  obtain ⟨U, hU, least⟩ :=
    Set.exists_min_image trees (weight w) trees.toFinite ⟨T, sub, tree⟩
  exact ⟨U, hU, least⟩

omit [Fintype V] in
/-- Adding a missing link and deleting any edge of the tree path
between its endpoints preserves connectivity inside the network. -/
theorem connected_path_edge_exchange {G T : SimpleGraph V} (sub : T ≤ G) (tree : T.IsTree)
    {u v : V} (available : G.Adj u v) (missing : ¬ T.Adj u v)
    {p : T.Walk u v} (isPath : p.IsPath) {e : Sym2 V} (used : e ∈ p.edges) :
    ((T ⊔ edge u v).deleteEdges {e}).Connected ∧
      (T ⊔ edge u v).deleteEdges {e} ≤ G := by
  classical
  let H := T ⊔ edge u v
  have inH : T ≤ H := le_sup_left
  have newEdge : edge u v ≤ G := (edge_le_iff (G := G)).mpr (Or.inr available)
  have edgeInH : edge u v ≤ H := le_sup_right
  have edgeH : H.Adj v u := edgeInH ((edge_adj ..).mpr
    ⟨Or.inr ⟨rfl, rfl⟩, available.ne.symm⟩)
  have fresh : s(v, u) ∉ (p.mapLe inH).edges := by
    rw [Walk.edges_mapLe_eq_edges, Sym2.eq_swap]
    intro found
    exact missing (by simpa using p.edges_subset_edgeSet found)
  let cycle : H.Walk v v := .cons edgeH (p.mapLe inH)
  have cycleOK : cycle.IsCycle :=
    (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.isPath_mapLe _).mpr isPath, fresh⟩
  have inCycle : e ∈ cycle.edges := by
    simp [cycle, used]
  have notBridge : ¬ H.IsBridge e := fun bridge =>
    bridge.notMem_edges_of_isCycle cycleOK inCycle
  have connectedH : H.Preconnected := tree.connected.preconnected.mono inH
  have subH : H ≤ G := sup_le sub newEdge
  exact ⟨connectedH.connected_deleteEdges_of_not_isBridge notBridge,
    (deleteEdges_le _).trans subH⟩

omit [Fintype V] in
/-- A path between opposite sides supplies a crossing edge in the tree.
Adding a missing cross-cut edge and deleting that path edge leaves a connected
subgraph of the network. -/
theorem connected_cut_exchange {G T : SimpleGraph V} (sub : T ≤ G) (tree : T.IsTree)
    (cut : Set V) {u v : V} (hu : u ∈ cut) (hv : v ∉ cut)
    (available : G.Adj u v) (missing : ¬ T.Adj u v) :
    ∃ x y, x ∈ cut ∧ y ∉ cut ∧ T.Adj x y ∧
      ((T ⊔ edge u v).deleteEdges {s(x, y)}).Connected ∧
      (T ⊔ edge u v).deleteEdges {s(x, y)} ≤ G := by
  classical
  obtain ⟨p, isPath, _⟩ := tree.existsUnique_path u v
  obtain ⟨d, inPath, inside, outside⟩ := p.exists_boundary_dart cut hu hv
  have used : d.edge ∈ p.edges := by
    rw [Walk.edges_eq_map_darts]
    exact List.mem_map_of_mem inPath
  exact ⟨d.fst,d.snd,inside,outside,d.adj,
    connected_path_edge_exchange sub tree available missing isPath used⟩

/-- A connected one-edge exchange of a minimum tree cannot replace
an old edge by a strictly lighter one. -/
theorem minimum_tree_connected_exchange_weight_le [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G T : SimpleGraph V} {w : Sym2 V → W}
    (optimal : IsMinimumTree G w T) {u v : V} {oldEdge : Sym2 V}
    (available : G.Adj u v) (missing : ¬ T.Adj u v) (old : oldEdge ∈ T.edgeSet)
    (connected : ((T ⊔ edge u v).deleteEdges {oldEdge}).Connected) :
    w oldEdge ≤ w s(u, v) := by
  classical
  let T' := (T ⊔ edge u v).deleteEdges {oldEdge}
  have fresh : s(u, v) ∉ T.edgeFinset := by simpa using missing
  have oldMem : oldEdge ∈ T.edgeFinset := by simpa using old
  have different : s(u, v) ≠ oldEdge := fun same => fresh (same ▸ oldMem)
  have swapped : T'.edgeFinset = insert s(u, v) (T.edgeFinset.erase oldEdge) := by
    ext e
    simp only [T', mem_edgeFinset, edgeSet_deleteEdges, edgeSet_sup,
      edgeSet_edge_of_ne available.ne, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_erase]
    aesop
  have newFresh : s(u, v) ∉ T.edgeFinset.erase oldEdge := fun h =>
    fresh (Finset.mem_of_mem_erase h)
  have cards : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [swapped, Finset.card_insert_of_notMem newFresh, Finset.card_erase_of_mem oldMem]
    have := Finset.card_pos.mpr ⟨_, oldMem⟩
    omega
  have newTree : T'.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨connected, ?_⟩
    rw [Nat.card_eq_fintype_card (α := T'.edgeSet), ← edgeFinset_card, cards,
      Nat.card_eq_fintype_card]
    exact optimal.1.2.card_edgeFinset
  have newEdge : edge u v ≤ G := (edge_le_iff (G := G)).mpr (Or.inr available)
  have sub : T' ≤ G := (deleteEdges_le _).trans (sup_le optimal.1.1 newEdge)
  have costEqual : weight w T' + w oldEdge = weight w T + w s(u, v) := by
    rw [weight_eq_sum, weight_eq_sum w T, swapped, Finset.sum_insert newFresh]
    have erased := Finset.sum_erase_add _ w oldMem
    rw [← erased]
    ac_rfl
  have cannot := optimal.2 T' ⟨sub, newTree⟩
  apply le_of_add_le_add_left (a := weight w T)
  rw [← costEqual]
  exact add_le_add_left cannot _

/-- With distinct edge weights, every edge along the minimum-tree
path is strictly lighter than a missing link between its endpoints. -/
theorem minimum_tree_path_edges_lt_missing [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G T : SimpleGraph V} {w : Sym2 V → W}
    (optimal : IsMinimumTree G w T) (distinct : Set.InjOn w G.edgeSet)
    {u v : V} (available : G.Adj u v) (missing : ¬ T.Adj u v)
    {p : T.Walk u v} (isPath : p.IsPath) {e : Sym2 V} (onPath : e ∈ p.edges) :
    w e < w s(u, v) := by
  have old := p.edges_subset_edgeSet onPath
  have connected := (connected_path_edge_exchange optimal.1.1 optimal.1.2 available
    missing isPath onPath).1
  refine lt_of_le_of_ne (minimum_tree_connected_exchange_weight_le optimal available
    missing old connected) ?_
  intro same
  have equality := distinct (edgeSet_mono optimal.1.1 old) (by simpa using available) same
  exact missing (by simpa [equality] using old)

/-- With distinct weights, the lightest edge crossing a cut belongs to every
minimum spanning tree. -/
theorem lightest_cut_edge_mem [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G T : SimpleGraph V} {w : Sym2 V → W}
    (optimal : IsMinimumTree G w T) (distinct : Set.InjOn w G.edgeSet)
    (cut : Set V) {u v : V} (hu : u ∈ cut) (hv : v ∉ cut) (available : G.Adj u v)
    (lightest : ∀ x y, x ∈ cut → y ∉ cut → G.Adj x y → w s(u, v) ≤ w s(x, y)) :
    T.Adj u v := by
  classical
  by_contra missing
  obtain ⟨x, y, hx, hy, old, connected, sub⟩ :=
    connected_cut_exchange optimal.1.1 optimal.1.2 cut hu hv available missing
  have oldInG : G.Adj x y := optimal.1.1 old
  have oldMem : s(x, y) ∈ T.edgeSet := by simpa using old
  have different : s(u, v) ≠ s(x, y) := fun same =>
    missing (by simpa using (same.symm ▸ oldMem : s(u, v) ∈ T.edgeSet))
  have cheaper : w s(u, v) < w s(x, y) :=
    lt_of_le_of_ne (lightest x y hx hy oldInG) (fun eq =>
      different (distinct (by simpa using available) (by simpa using oldInG) eq))
  exact (not_lt_of_ge (minimum_tree_connected_exchange_weight_le optimal available
    missing (by simpa using old) connected)) cheaper

/-- Each accepted undirected edge has a cut for which it is lightest. The cut
may differ for each edge and records the fragment at the time of selection. -/
def HasLightestCuts [LE W] (G : SimpleGraph V) (w : Sym2 V → W) (accepted : SimpleGraph V) : Prop :=
  ∀ ⦃u v⦄, accepted.Adj u v →
    ∃ cut : Set V, u ∈ cut ∧ v ∉ cut ∧ G.Adj u v ∧
      ∀ x y, x ∈ cut → y ∉ cut → G.Adj x y → w s(u, v) ≤ w s(x, y)

theorem accepted_le_minimum_tree [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G T accepted : SimpleGraph V} {w : Sym2 V → W}
    (optimal : IsMinimumTree G w T) (distinct : Set.InjOn w G.edgeSet)
    (certified : HasLightestCuts G w accepted) : accepted ≤ T := by
  intro u v h
  obtain ⟨cut, hu, hv, inG, lightest⟩ := certified h
  exact lightest_cut_edge_mem optimal distinct cut hu hv inG lightest

/-- Certification at individual joins suffices for the forest invariant and,
once the accepted edges connect the network, for agreement with every MST. -/
theorem accepted_forest_and_agreement [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G accepted : SimpleGraph V} {w : Sym2 V → W}
    (network : G.Connected) (distinct : Set.InjOn w G.edgeSet)
    (certified : HasLightestCuts G w accepted) :
    accepted.IsAcyclic ∧ (accepted.Connected → IsMinimumTree G w accepted ∧
      ∀ T, IsMinimumTree G w T → accepted = T) := by
  obtain ⟨T, minimum⟩ := exists_minimum_tree network w
  have acyclic := minimum.1.2.isAcyclic.anti (accepted_le_minimum_tree minimum distinct certified)
  refine ⟨acyclic, fun connected => ?_⟩
  have maximal := isTree_iff_maximal_isAcyclic.mp (show accepted.IsTree from ⟨connected, acyclic⟩)
  have agrees (U : SimpleGraph V) (optimal : IsMinimumTree G w U) : accepted = U :=
    maximal.2.eq_of_le optimal.1.2.isAcyclic (accepted_le_minimum_tree optimal distinct certified)
  exact ⟨(agrees T minimum).symm ▸ minimum, agrees⟩

omit [Fintype V] in
/-- Every nonempty proper fragment in a connected network has a
minimum-weight outgoing edge. A path to the complement supplies a candidate,
and natural weights give a minimum. -/
theorem exists_lightest_outgoing {G : SimpleGraph V} (network : G.Connected)
    (w : Sym2 V → ℕ) (cut : Set V) {a b : V} (inside : a ∈ cut) (outside : b ∉ cut) :
    ∃ u v, u ∈ cut ∧ v ∉ cut ∧ G.Adj u v ∧
      ∀ x y, x ∈ cut → y ∉ cut → G.Adj x y → w s(u, v) ≤ w s(x, y) := by
  classical
  obtain ⟨p⟩ := network.preconnected a b
  obtain ⟨d, _, hd₁, hd₂⟩ := p.exists_boundary_dart cut inside outside
  let candidate : ℕ → Prop := fun n =>
    ∃ u v, u ∈ cut ∧ v ∉ cut ∧ G.Adj u v ∧ w s(u, v) = n
  have existsWeight : ∃ n, candidate n := ⟨_, d.fst, d.snd, hd₁, hd₂, d.adj, rfl⟩
  obtain ⟨u, v, hu, hv, uv, minimal⟩ := Nat.find_spec existsWeight
  exact ⟨u, v, hu, hv, uv, fun x y hx hy xy =>
    minimal.symm ▸ Nat.find_min' existsWeight ⟨x, y, hx, hy, xy, rfl⟩⟩


end DistributedAlgorithms.GHS

