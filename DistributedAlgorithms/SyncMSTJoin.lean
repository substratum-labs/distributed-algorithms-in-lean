import DistributedAlgorithms.SyncMSTMinimum

namespace DistributedAlgorithms.SyncMSTJoin

open DistributedAlgorithms.SyncMSTMinimum

/-!
# Synchronous MST fragment joins

Keep the old parent edges and add the actual minimum outgoing edges selected by
`SyncMSTMinimum`. A proper fragment joins another whole fragment. In a connected
network this gives the phase growth bound, and the cut certificates give the
minimum spanning tree guarantee once the joined graph is connected.
-/

/-- Undirected graph induced by the parent pointers of a valid rooted forest. -/
def parentGraph {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) : SimpleGraph (Fin n) where
  Adj v u := F.parent v = some u ∨ F.parent u = some v
  symm := by
    try constructor
    intro v u h
    rcases h with hp | hp
    · exact Or.inr hp
    · exact Or.inl hp
  loopless := by
    try constructor
    intro v h
    rcases h with hp | hp
    · have hd := hF.parent_depth hp
      omega
    · have hd := hF.parent_depth hp
      omega

@[simp] theorem parentGraph_adj {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {v u : Fin n} :
    (parentGraph hF).Adj v u ↔ F.parent v = some u ∨ F.parent u = some v :=
  Iff.rfl

theorem parentGraph_le {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) :
    parentGraph hF ≤ G := by
  intro v u h
  rcases h with hp | hp
  · exact hF.parent_adj hp
  · exact G.adj_symm (hF.parent_adj hp)

theorem label_idem {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) (v : Fin n) :
    F.label (F.label v) = F.label v :=
  (descends_label hF (descends_from_label hF v)).symm

theorem parentGraph_adj_label {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {u v : Fin n}
    (h : (parentGraph hF).Adj u v) : F.label u = F.label v := by
  rcases h with hp | hp
  · exact (hF.parent_label hp).symm
  · exact hF.parent_label hp

theorem parentGraph_walk_label {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {u v : Fin n}
    (p : (parentGraph hF).Walk u v) : F.label u = F.label v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (parentGraph_adj_label hF h).trans ih

theorem parentGraph_reachable_of_descends {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {r x : Fin n}
    (h : Descends F.parent r x) : (parentGraph hF).Reachable r x := by
  induction h with
  | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
  | step hpc _ ih =>
    rcases ih with ⟨p⟩
    exact ⟨SimpleGraph.Walk.cons (Or.inr hpc) p⟩

/-- Two vertices are reachable in `parentGraph hF` iff they share the same old fragment label. -/
theorem parentGraph_reachable_iff {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {u v : Fin n} :
    (parentGraph hF).Reachable u v ↔ F.label u = F.label v := by
  constructor
  · rintro ⟨p⟩
    exact parentGraph_walk_label hF p
  · intro hlbl
    have hu : (parentGraph hF).Reachable (F.label u) u :=
      parentGraph_reachable_of_descends hF (descends_from_label hF u)
    have hv : (parentGraph hF).Reachable (F.label v) v :=
      parentGraph_reachable_of_descends hF (descends_from_label hF v)
    rw [hlbl] at hu
    exact hu.symm.trans hv

/-- Vertex set of the old fragment with label `r`. -/
def oldFragment {n : Nat} (F : Forest n) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => F.label x = r)

@[simp] theorem mem_oldFragment {n : Nat} {F : Forest n} {r x : Fin n} :
    x ∈ oldFragment F r ↔ F.label x = r := by
  simp [oldFragment]

theorem mem_oldFragment_self {n : Nat} (F : Forest n) (v : Fin n) :
    v ∈ oldFragment F (F.label v) :=
  mem_oldFragment.mpr rfl

theorem oldFragment_card_pos {n : Nat} (F : Forest n) (v : Fin n) :
    0 < (oldFragment F (F.label v)).card :=
  Finset.card_pos.mpr ⟨v, mem_oldFragment_self F v⟩

/-- Old fragments with distinct labels are disjoint vertex sets. -/
theorem oldFragment_disjoint {n : Nat} {F : Forest n} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Disjoint (oldFragment F r₁) (oldFragment F r₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_oldFragment] at hx1 hx2
  exact hne (hx1.symm.trans hx2)

/-- Connected component of `v` in graph `H` as a finite vertex set. -/
noncomputable def componentFinset {n : Nat} (H : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => H.Reachable v x)

@[simp] theorem mem_componentFinset {n : Nat} {H : SimpleGraph (Fin n)} {v x : Fin n} :
    x ∈ componentFinset H v ↔ H.Reachable v x := by
  unfold componentFinset
  simp

theorem mem_componentFinset_self {n : Nat} (H : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ componentFinset H v :=
  mem_componentFinset.mpr ⟨SimpleGraph.Walk.nil⟩

theorem componentFinset_eq_of_reachable {n : Nat} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (h : H.Reachable u v) : componentFinset H u = componentFinset H v := by
  ext x
  simp only [mem_componentFinset]
  exact ⟨fun hux => h.symm.trans hux, fun hvx => h.trans hvx⟩

theorem componentFinset_eq_oldFragment {n : Nat} {H : SimpleGraph (Fin n)} {F : Forest n}
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v) (v : Fin n) :
    componentFinset H v = oldFragment F (F.label v) := by
  ext x
  simp only [mem_componentFinset, mem_oldFragment, hH]
  exact eq_comm

theorem componentFinset_parentGraph {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) (v : Fin n) :
    componentFinset (parentGraph hF) v = oldFragment F (F.label v) :=
  componentFinset_eq_oldFragment (fun _ _ => parentGraph_reachable_iff hF) v

/-! ## Reachability in the Joined Graph -/

variable {W : Type} [LinearOrder W]

/-- Undirected union of a prior forest graph and all simultaneously selected edges. -/
abbrev joinedGraph {n : Nat} (H G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : SimpleGraph (Fin n) :=
  H ⊔ selectedGraph G D F w

/-- Connected component of `v` after joining prior graph `H` with `selectedGraph G D F w`. -/
noncomputable abbrev joinedComponent {n : Nat} (H G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) : Finset (Fin n) :=
  componentFinset (joinedGraph H G D F w) v

/-- Single step in the join relation: either same old fragment or a selected edge. -/
def JoinStep {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (u v : Fin n) : Prop :=
  F.label u = F.label v ∨ (selectedGraph G D F w).Adj u v

/-- Reflexive and transitive closure of the symmetric join step. -/
abbrev JoinClosure {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (JoinStep G D F w)

/-- Reachability in `H ⊔ selectedGraph G D F w` is exactly the equivalence closure
of old fragment membership and simultaneously selected edges. -/
theorem joined_reachable_iff_joinClosure {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {u v : Fin n} :
    (joinedGraph H G D F w).Reachable u v ↔ JoinClosure G D F w u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih =>
      rcases (SimpleGraph.sup_adj H (selectedGraph G D F w) _ _).mp hadj with hPrior | hSel
      · have hlbl := (hH _ _).mp ⟨SimpleGraph.Walk.cons hPrior SimpleGraph.Walk.nil⟩
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inl hlbl)) ih
      · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inr hSel)) ih
  · intro hc
    induction hc with
    | refl => rfl
    | tail _ h ih =>
      apply ih.trans
      rcases h with hlbl | hsel
      · exact ((hH _ _).mpr hlbl).mono' le_sup_left
      · exact SimpleGraph.Adj.reachable (Or.inr hsel)

/-- Canonical `parentGraph` instantiation of joined-graph reachability. -/
theorem parentGraph_joined_reachable_iff {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {u v : Fin n} :
    (joinedGraph (parentGraph hF) G D F w).Reachable u v ↔ JoinClosure G D F w u v :=
  joined_reachable_iff_joinClosure (fun _ _ => parentGraph_reachable_iff hF)

/-- Every old fragment is preserved inside the joined component of any of its vertices. -/
theorem oldFragment_subset_joinedComponent {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v) (v : Fin n) :
    oldFragment F (F.label v) ⊆ joinedComponent H G D F w v := by
  intro x hx
  rw [mem_oldFragment] at hx
  rw [mem_componentFinset, joined_reachable_iff_joinClosure hH]
  exact Relation.ReflTransGen.single (Or.inl hx.symm)

theorem parentGraph_oldFragment_subset_joinedComponent {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) :
    oldFragment F (F.label v) ⊆ joinedComponent (parentGraph hF) G D F w v :=
  oldFragment_subset_joinedComponent (fun _ _ => parentGraph_reachable_iff hF) v

/-- If a selected edge connects a vertex in `v`'s old fragment to `b`, then the entire
old fragment of `b` lies inside `v`'s joined component. -/
theorem selected_other_oldFragment_subset_joinedComponent {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {v a b : Fin n} (ha : F.label a = F.label v)
    (hsel : (selectedGraph G D F w).Adj a b) :
    oldFragment F (F.label b) ⊆ joinedComponent H G D F w v := by
  intro y hy
  rw [mem_oldFragment] at hy
  rw [mem_componentFinset, joined_reachable_iff_joinClosure hH]
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inl ha.symm))
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inr hsel))
      (Relation.ReflTransGen.single (Or.inl hy.symm)))

/-! ## Proper Fragments and Component Growth -/

/-- If the old forest does not already form a single spanning fragment, then every vertex
has some vertex outside its old fragment. -/
theorem exists_ne_label_of_not_single_fragment {n : Nat} {F : Forest n}
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y) (v : Fin n) :
    ∃ z : Fin n, F.label z ≠ F.label v := by
  rcases hnotSingle with ⟨x, y, hxy⟩
  by_cases hxv : F.label x = F.label v
  · exact ⟨y, fun hyv => hxy (hxv.trans hyv.symm)⟩
  · exact ⟨x, hxv⟩

/-- In a connected network, every proper old fragment has an actual simultaneously selected
edge connecting one of its vertices to a vertex in a different old fragment. -/
theorem proper_fragment_has_selected_edge {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {v : Fin n} (hproper : ∃ z : Fin n, F.label z ≠ F.label v) :
    ∃ c : Candidate n W,
      selected G D F w (F.label v) = some c ∧
      F.label c.src = F.label v ∧
      F.label c.dst ≠ F.label v ∧
      (selectedGraph G D F w).Adj c.src c.dst := by
  have hr : F.label (F.label v) = F.label v := label_idem hF v
  cases hc : selected G D F w (F.label v) with
  | none =>
    exfalso
    rcases hproper with ⟨z, hz⟩
    exact hz ((selected_none_iff_spanning hF w connected hr).mp hc z)
  | some c =>
    obtain ⟨hsrc, hdst, _, _, _⟩ := selected_sound hF w hr hc
    have hadj : (selectedGraph G D F w).Adj c.src c.dst :=
      (selectedGraph_adj hF w).mpr ⟨F.label v, c, hr, hc, rfl⟩
    exact ⟨c, rfl, hsrc, hdst, hadj⟩

/-- Every proper old fragment merges with at least one disjoint entire old fragment,
so its joined component has cardinality at least the sum of both old fragment sizes. -/
theorem joinedComponent_card_ge_add_other {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {v : Fin n} (hproper : ∃ z : Fin n, F.label z ≠ F.label v) :
    ∃ u : Fin n, F.label u ≠ F.label v ∧
      (oldFragment F (F.label v)).card + (oldFragment F (F.label u)).card ≤
        (joinedComponent H G D F w v).card := by
  obtain ⟨c, _, hsrc, hdst, hadj⟩ := proper_fragment_has_selected_edge hF w connected hproper
  refine ⟨c.dst, hdst, ?_⟩
  have hsub1 : oldFragment F (F.label v) ⊆ joinedComponent H G D F w v :=
    oldFragment_subset_joinedComponent hH v
  have hsub2 : oldFragment F (F.label c.dst) ⊆ joinedComponent H G D F w v :=
    selected_other_oldFragment_subset_joinedComponent hH hsrc hadj
  have hdisj : Disjoint (oldFragment F (F.label v)) (oldFragment F (F.label c.dst)) :=
    oldFragment_disjoint hdst.symm
  have hunion :
      oldFragment F (F.label v) ∪ oldFragment F (F.label c.dst) ⊆ joinedComponent H G D F w v :=
    Finset.union_subset hsub1 hsub2
  calc
    (oldFragment F (F.label v)).card + (oldFragment F (F.label c.dst)).card
        = (oldFragment F (F.label v) ∪ oldFragment F (F.label c.dst)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (joinedComponent H G D F w v).card :=
          Finset.card_le_card hunion

/-- Every proper old fragment strictly grows in cardinality during a phase. -/
theorem joinedComponent_card_gt_oldFragment {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {v : Fin n} (hproper : ∃ z : Fin n, F.label z ≠ F.label v) :
    (oldFragment F (F.label v)).card < (joinedComponent H G D F w v).card := by
  obtain ⟨u, _, hcard⟩ := joinedComponent_card_ge_add_other (w := w) connected hF hH hproper
  have hpos : 0 < (oldFragment F (F.label u)).card := oldFragment_card_pos F u
  omega

/-- If every old fragment has size at least `m` and `v`'s old fragment is proper,
then `v`'s joined component has size at least `2 * m`. -/
theorem joinedComponent_card_ge_twice {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {m : Nat} (hmin : ∀ u : Fin n, m ≤ (oldFragment F (F.label u)).card)
    {v : Fin n} (hproper : ∃ z : Fin n, F.label z ≠ F.label v) :
    2 * m ≤ (joinedComponent H G D F w v).card := by
  obtain ⟨u, _, hcard⟩ := joinedComponent_card_ge_add_other (w := w) connected hF hH hproper
  have hv : m ≤ (oldFragment F (F.label v)).card := hmin v
  have hu : m ≤ (oldFragment F (F.label u)).card := hmin u
  omega

/-- Whenever the old forest is not already a single spanning fragment, every joined component
has size at least twice any lower bound `m` on old fragment sizes. -/
theorem all_joinedComponents_card_ge_twice {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {m : Nat} (hmin : ∀ u : Fin n, m ≤ (oldFragment F (F.label u)).card)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y) (v : Fin n) :
    2 * m ≤ (joinedComponent H G D F w v).card :=
  joinedComponent_card_ge_twice connected hF hH hmin
    (exists_ne_label_of_not_single_fragment hnotSingle v)

/-- Canonical `parentGraph` instantiation of component doubling. -/
theorem parentGraph_joinedComponent_card_ge_twice {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    {m : Nat} (hmin : ∀ u : Fin n, m ≤ (oldFragment F (F.label u)).card)
    {v : Fin n} (hproper : ∃ z : Fin n, F.label z ≠ F.label v) :
    2 * m ≤ (joinedComponent (parentGraph hF) G D F w v).card :=
  joinedComponent_card_ge_twice connected hF (fun _ _ => parentGraph_reachable_iff hF) hmin hproper

/-! ## Connectivity, Cut-Preservation, and MST Safety Bridge -/

theorem connected_of_componentFinset_spanning {n : Nat} {H : SimpleGraph (Fin n)}
    {v : Fin n} (hspan : ∀ x : Fin n, x ∈ componentFinset H v) :
    H.Connected := by
  have : Nonempty (Fin n) := ⟨v⟩
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  have hx : H.Reachable v x := mem_componentFinset.mp (hspan x)
  have hy : H.Reachable v y := mem_componentFinset.mp (hspan y)
  exact hx.symm.trans hy

/-- One-phase cut-certification preservation, forest acyclicity, and MST optimality
once connected, usable directly across phase iterations. -/
theorem joined_forest_and_minimum [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w H) :
    GHS.HasLightestCuts G w (joinedGraph H G D F w) ∧
      (joinedGraph H G D F w).IsAcyclic ∧
      ((joinedGraph H G D F w).Connected →
        GHS.IsMinimumTree G w (joinedGraph H G D F w)) := by
  have hcuts := phase_preserves_cuts hF priorCertified
  have hmst := phase_preserves_mst network distinct hF priorCertified
  exact ⟨hcuts, hmst.1, hmst.2⟩

/-- Canonical `parentGraph` instantiation of `joined_forest_and_minimum`. -/
theorem parentGraph_joined_forest_and_minimum [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF)) :
    GHS.HasLightestCuts G w (joinedGraph (parentGraph hF) G D F w) ∧
      (joinedGraph (parentGraph hF) G D F w).IsAcyclic ∧
      ((joinedGraph (parentGraph hF) G D F w).Connected →
        GHS.IsMinimumTree G w (joinedGraph (parentGraph hF) G D F w)) :=
  joined_forest_and_minimum network distinct hF priorCertified

/-- Once a joined component spans all vertices, the joined graph is a minimum spanning tree. -/
theorem joined_isMinimumTree_of_spanning_component [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w H)
    {v : Fin n} (hspan : ∀ x : Fin n, x ∈ joinedComponent H G D F w v) :
    GHS.IsMinimumTree G w (joinedGraph H G D F w) :=
  (joined_forest_and_minimum network distinct hF priorCertified).2.2
    (connected_of_componentFinset_spanning hspan)

/-- Phase-iteration summary: from a certified prior forest `H` whose components match `F.label`
with minimum size at least `m`, one synchronous phase preserves cut certification and acyclicity,
and either already yields an MST (when the input is a single spanning fragment) or doubles the
minimum component size to at least `2 * m`. -/
theorem phase_iteration_step [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    (priorCertified : GHS.HasLightestCuts G w H)
    {m : Nat} (hmin : ∀ u : Fin n, m ≤ (oldFragment F (F.label u)).card) :
    GHS.HasLightestCuts G w (joinedGraph H G D F w) ∧
      (joinedGraph H G D F w).IsAcyclic ∧
      (GHS.IsMinimumTree G w (joinedGraph H G D F w) ∨
        ∀ v : Fin n, 2 * m ≤ (joinedComponent H G D F w v).card) := by
  obtain ⟨hcuts, hacyc, hmst⟩ := joined_forest_and_minimum network distinct hF priorCertified
  refine ⟨hcuts, hacyc, ?_⟩
  by_cases hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y
  · exact Or.inr (all_joinedComponents_card_ge_twice network hF hH hmin hnotSingle)
  · left
    apply hmst
    have : Nonempty (Fin n) := network.nonempty
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    have hlbl : F.label x = F.label y := by
      by_contra hne
      exact hnotSingle ⟨x, y, hne⟩
    rw [joined_reachable_iff_joinClosure hH]
    exact Relation.ReflTransGen.single (Or.inl hlbl)

end DistributedAlgorithms.SyncMSTJoin
