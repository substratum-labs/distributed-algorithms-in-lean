import DistributedAlgorithms.SyncMSTReroot

/-!
# Synchronous MST Iteration

This module composes repeated certified `minimum`, `notify`, and `reroot` stages
of the synchronous minimum spanning tree algorithm on a connected reliable
undirected finite network `G : SimpleGraph (Fin n)` with distinct edge weights.

## Design and Scope Boundaries

- **Executable stage composition**: Starting from `singletonForest n`, each active
  stage advances by calling `SyncMSTReroot.joinedForest` directly with the fixed
  depth budget `stageDepth n = n - 1`.
- **Schedule/analysis-boundary freeze**: `IsTerminal F` (decided globally by
  `allLabelsEqual F`) states that all vertices already share the same fragment
  label. When `IsTerminal F` holds, the iteration freezes (`stepForest`,
  `stepRounds`, and `stepMessages` incur zero further active cost). Note that
  equality of all labels is a **global observation** at the schedule/analysis
  boundary, a condition on the full forest rather than a vertex-local stopping test.
- **Cost accounting**: Active stage durations are the actual selected sub-phase
  durations `D + 1` (minimum), `D + 1` (notify), and `n - 1` (reroot) with
  `D = n - 1`, and message complexity is measured directly via the actual
  `Synchronous.messages` occupied-slot counts of those three protocols. An
  optional terminal-detection minimum phase is stated and charged separately.
- **Future obligations**: Local termination (broadcasting/deciding halting at
  each vertex without a global schedule observer) and optimized rejection
  traffic (avoiding re-probing internal edges across stages) remain outside the
  scope of this module.
-/

namespace DistributedAlgorithms.SyncMSTIteration

open SyncMSTMinimum
open SyncMSTJoin
open SyncMSTReroot

variable {W : Type} [LinearOrder W]

/-! ## Initial Forest, Fixed Depth Budget, and Global Terminal Predicate -/

/-- Initial singleton forest where every vertex is its own root at depth `0`. -/
def singletonForest (n : Nat) : Forest n where
  parent := fun _ => none
  label := fun v => v
  depth := fun _ => 0

/-- Fixed depth bound `D = n - 1` used by every stage of the iteration. -/
def stageDepth (n : Nat) : Nat :=
  n - 1

/-- Global observation that all vertices belong to a single fragment.
This predicate is a schedule/analysis-boundary condition rather than an
executable local stopping test at individual vertices. -/
def IsTerminal {n : Nat} (F : Forest n) : Prop :=
  ∀ x y : Fin n, F.label x = F.label y

/-- Executable global boolean check for `IsTerminal F` at the schedule boundary. -/
def allLabelsEqual {n : Nat} (F : Forest n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y => decide (F.label x = F.label y)

theorem allLabelsEqual_eq_true_iff {n : Nat} (F : Forest n) :
    allLabelsEqual F = true ↔ IsTerminal F := by
  constructor
  · intro h x y
    have hx := (List.all_eq_true.mp h) x (List.mem_finRange x)
    have hy := (List.all_eq_true.mp hx) y (List.mem_finRange y)
    exact of_decide_eq_true hy
  · intro h
    rw [allLabelsEqual, List.all_eq_true]
    intro x _
    rw [List.all_eq_true]
    intro y _
    exact decide_eq_true (h x y)

theorem allLabelsEqual_eq_false_iff {n : Nat} (F : Forest n) :
    allLabelsEqual F = false ↔ ∃ x y : Fin n, F.label x ≠ F.label y := by
  constructor
  · intro h
    by_contra hnot
    have hterm : IsTerminal F := by
      intro x y
      by_contra hne
      exact hnot ⟨x, y, hne⟩
    have htrue : allLabelsEqual F = true := (allLabelsEqual_eq_true_iff F).mpr hterm
    rw [htrue] at h
    cases h
  · rintro ⟨x, y, hxy⟩
    cases h : allLabelsEqual F with
    | false => rfl
    | true =>
      exact False.elim (hxy ((allLabelsEqual_eq_true_iff F).mp h x y))

theorem terminal_or_exists_ne_label {n : Nat} (F : Forest n) :
    IsTerminal F ∨ ∃ x y : Fin n, F.label x ≠ F.label y := by
  cases h : allLabelsEqual F with
  | true => exact Or.inl ((allLabelsEqual_eq_true_iff F).mp h)
  | false => exact Or.inr ((allLabelsEqual_eq_false_iff F).mp h)

/-! ## Executable Stage Composition and Actual Protocol Cost Accounting -/

/-- One stage of the synchronous MST iteration.
Freezes the forest when the global schedule observation `allLabelsEqual F` holds;
otherwise executes the certified `minimum → notify → reroot` stage via
`SyncMSTReroot.joinedForest`. -/
def stepForest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Forest n :=
  if allLabelsEqual F then
    F
  else
    joinedForest G (stageDepth n) F w

/-- Execute `k` stages starting from `singletonForest n`. -/
def iterForest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → Forest n
  | 0 => singletonForest n
  | k + 1 => stepForest G w (iterForest G w k)

/-- Occupied message slots of the `minimum` sub-phase (duration `D + 1`). -/
def minimumStageMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  Synchronous.messages
    (SyncMSTMinimum.protocol (edgeMask G) (stageDepth n))
    (forestInput F w)
    (stageDepth n + 1)

/-- Occupied message slots of the `notify` sub-phase (duration `D + 1`). -/
def notifyStageMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  Synchronous.messages
    (SyncMSTNotify.protocol (edgeMask G) (stageDepth n))
    (SyncMSTNotify.notifyInput G (stageDepth n) F w)
    (stageDepth n + 1)

/-- Occupied message slots of the `reroot` sub-phase (duration `n - 1`). -/
def rerootStageMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  Synchronous.messages
    (SyncMSTReroot.protocol (joinedMask G (stageDepth n) F w))
    (joinedInput G (stageDepth n) F w)
    (n - 1)

/-- Round duration of one active stage: `(D + 1) + (D + 1) + (n - 1)`. -/
def activeStageRounds (n : Nat) : Nat :=
  (stageDepth n + 1) + (stageDepth n + 1) + (n - 1)

/-- Total actual occupied message slots of one active stage. -/
def activeStageMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  minimumStageMessages G w F + notifyStageMessages G w F + rerootStageMessages G w F

/-- Active rounds charged for a single step (`0` when frozen at a terminal forest). -/
def stepRounds {n : Nat} (F : Forest n) : Nat :=
  if allLabelsEqual F then 0 else activeStageRounds n

/-- Active occupied message slots charged for a single step (`0` when frozen). -/
def stepMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  if allLabelsEqual F then 0 else activeStageMessages G w F

/-- Cumulative active rounds over `k` stages. -/
def iterRounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → Nat
  | 0 => 0
  | k + 1 => iterRounds G w k + stepRounds (iterForest G w k)

/-- Cumulative actual occupied message slots over `k` active stages. -/
def iterMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → Nat
  | 0 => 0
  | k + 1 => iterMessages G w k + stepMessages G w (iterForest G w k)

/-- Separate duration of an optional terminal-detection minimum phase (`D + 1`). -/
def detectionRounds (n : Nat) : Nat :=
  stageDepth n + 1

/-- Separate occupied message slots of an optional terminal-detection minimum
phase executed on `iterForest G w k`. -/
def detectionMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (k : Nat) : Nat :=
  minimumStageMessages G w (iterForest G w k)

theorem stepForest_of_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {F : Forest n} (hterm : IsTerminal F) :
    stepForest G w F = F := by
  unfold stepForest
  rw [ite_eq_left ((allLabelsEqual_eq_true_iff F).mpr hterm)]

theorem stepForest_of_not_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {F : Forest n}
    (hnot : ∃ x y : Fin n, F.label x ≠ F.label y) :
    stepForest G w F = joinedForest G (stageDepth n) F w := by
  unfold stepForest
  have hf : allLabelsEqual F = false := (allLabelsEqual_eq_false_iff F).mpr hnot
  have hne : ¬ allLabelsEqual F = true := by
    rw [hf]
    intro h
    cases h
  rw [ite_eq_right hne]

theorem stepRounds_of_terminal {n : Nat} {F : Forest n} (hterm : IsTerminal F) :
    stepRounds F = 0 := by
  unfold stepRounds
  rw [ite_eq_left ((allLabelsEqual_eq_true_iff F).mpr hterm)]

theorem stepRounds_of_not_terminal {n : Nat} {F : Forest n}
    (hnot : ∃ x y : Fin n, F.label x ≠ F.label y) :
    stepRounds F = activeStageRounds n := by
  unfold stepRounds
  have hf : allLabelsEqual F = false := (allLabelsEqual_eq_false_iff F).mpr hnot
  have hne : ¬ allLabelsEqual F = true := by
    rw [hf]
    intro h
    cases h
  rw [ite_eq_right hne]

theorem stepMessages_of_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {F : Forest n} (hterm : IsTerminal F) :
    stepMessages G w F = 0 := by
  unfold stepMessages
  rw [ite_eq_left ((allLabelsEqual_eq_true_iff F).mpr hterm)]

theorem stepMessages_of_not_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {F : Forest n}
    (hnot : ∃ x y : Fin n, F.label x ≠ F.label y) :
    stepMessages G w F = activeStageMessages G w F := by
  unfold stepMessages
  have hf : allLabelsEqual F = false := (allLabelsEqual_eq_false_iff F).mpr hnot
  have hne : ¬ allLabelsEqual F = true := by
    rw [hf]
    intro h
    cases h
  rw [ite_eq_right hne]

/-! ## Structural Lemmas for Forests, Graph Certificates, and Proof-Irrelevance -/

theorem singletonForest_valid {n : Nat} (G : SimpleGraph (Fin n)) (D : Nat) :
    ValidForest G D (singletonForest n) where
  depth_le := fun _ => Nat.zero_le D
  root_iff := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  parent_adj := fun h => by cases h
  parent_label := fun h => by cases h
  parent_depth := fun h => by cases h

theorem validForest_mono {n : Nat} {H G : SimpleGraph (Fin n)} {D : Nat} {F : Forest n}
    (hHG : H ≤ G) (hF : ValidForest H D F) :
    ValidForest G D F where
  depth_le := hF.depth_le
  root_iff := hF.root_iff
  parent_adj := fun h => hHG (hF.parent_adj h)
  parent_label := hF.parent_label
  parent_depth := hF.parent_depth

/-- `parentGraph` depends only on the forest's parent pointers, not on the ambient
graph, depth bound, or `ValidForest` certificate proof. -/
theorem parentGraph_congr {n : Nat} {G₁ G₂ : SimpleGraph (Fin n)} {D₁ D₂ : Nat}
    {F₁ F₂ : Forest n} (hEq : F₁ = F₂)
    (hF₁ : ValidForest G₁ D₁ F₁) (hF₂ : ValidForest G₂ D₂ F₂) :
    parentGraph hF₁ = parentGraph hF₂ := by
  subst hEq
  ext u v
  rfl

theorem parentGraph_proof_irrel {n : Nat} {G₁ G₂ : SimpleGraph (Fin n)} {D₁ D₂ : Nat}
    {F : Forest n} (hF₁ : ValidForest G₁ D₁ F) (hF₂ : ValidForest G₂ D₂ F) :
    parentGraph hF₁ = parentGraph hF₂ :=
  parentGraph_congr rfl hF₁ hF₂

theorem hasLightestCuts_le {V : Type} {G H : SimpleGraph V} {w : Sym2 V → W}
    (h : GHS.HasLightestCuts G w H) : H ≤ G := by
  intro u v huv
  obtain ⟨_, _, _, hG, _⟩ := h huv
  exact hG

theorem singletonForest_hasLightestCuts {n : Nat} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → W) (D : Nat) (hF : ValidForest G D (singletonForest n)) :
    GHS.HasLightestCuts G w (parentGraph hF) := by
  intro u v huv
  rcases huv with h | h <;> cases h

theorem nonrootCount_le {n : Nat} (F : Forest n) : nonrootCount F ≤ n := by
  unfold nonrootCount
  calc
    Synchronous.occupied (List.finRange n) (fun u => (F.parent u).isSome)
        ≤ (List.finRange n).length := Synchronous.occupied_le _ _
    _ = n := by simp

theorem connected_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) (connected : G.Connected)
    (hterm : IsTerminal F) :
    (parentGraph hF).Connected := by
  obtain ⟨v⟩ := connected.nonempty
  apply connected_of_componentFinset_spanning (v := v)
  intro x
  rw [componentFinset_parentGraph hF v]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hterm x v⟩

theorem terminal_selected_none {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (hterm : IsTerminal F) {r : Fin n} (hr : F.label r = r) :
    selected G D F w r = none :=
  (selected_none_iff hF w hr).mpr (fun x y hx _ => (hterm y x).trans hx)

/-! ## Inductive Stage Invariant -/

/-- Inductive invariant preserved across repeated stages `0, 1, ..., k`.
It maintains validity in `G` at depth `n - 1`, cut certification, and
exponential fragment-size growth `IsTerminal F ∨ ∀ v, 2^k ≤ |fragment(v)|`. -/
structure StageInvariant [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (k : Nat) : Prop where
  valid : ValidForest G (stageDepth n) (iterForest G w k)
  certified : GHS.HasLightestCuts G w (parentGraph valid)
  fragmentBound :
    IsTerminal (iterForest G w k) ∨
      ∀ v : Fin n,
        2 ^ k ≤ (oldFragment (iterForest G w k) ((iterForest G w k).label v)).card

theorem stageInvariant [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    ∀ k : Nat, StageInvariant G w k
  | 0 => by
    let hValid : ValidForest G (stageDepth n) (iterForest G w 0) :=
      singletonForest_valid G (stageDepth n)
    have hCert : GHS.HasLightestCuts G w (parentGraph hValid) :=
      singletonForest_hasLightestCuts G w (stageDepth n) hValid
    exact ⟨hValid, hCert, Or.inr fun v => Nat.succ_le_of_lt (oldFragment_card_pos _ v)⟩
  | k + 1 => by
    have ih := stageInvariant connected distinct k
    rcases terminal_or_exists_ne_label (iterForest G w k) with hterm | hnotSingle
    · have hstep : iterForest G w (k + 1) = iterForest G w k :=
        stepForest_of_terminal G w hterm
      have hValid : ValidForest G (stageDepth n) (iterForest G w (k + 1)) := by
        rw [hstep]
        exact ih.valid
      have hPg : parentGraph hValid = parentGraph ih.valid :=
        parentGraph_congr hstep hValid ih.valid
      refine
        { valid := hValid
          certified := by
            rw [hPg]
            exact ih.certified
          fragmentBound := Or.inl (by
            intro x y
            rw [hstep]
            exact hterm x y) }
    · have hstep :
          iterForest G w (k + 1) =
            joinedForest G (stageDepth n) (iterForest G w k) w :=
        stepForest_of_not_terminal G w hnotSingle
      let hF := ih.valid
      let hJoined := joined_validForest hF w connected hnotSingle distinct
      have hCertJoined :=
        (joined_rerooted_forest_and_minimum hF w connected hnotSingle distinct ih.certified).1
      have hPgEq :
          parentGraph hJoined =
            joinedGraph (parentGraph hF) G (stageDepth n) (iterForest G w k) w :=
        joined_parentGraph_eq hF w connected hnotSingle distinct ih.certified
      have hSubG :
          joinedGraph (parentGraph hF) G (stageDepth n) (iterForest G w k) w ≤ G := by
        rw [← hPgEq]
        exact hasLightestCuts_le hCertJoined
      have hValidJoinedG :
          ValidForest G (stageDepth n)
            (joinedForest G (stageDepth n) (iterForest G w k) w) :=
        validForest_mono hSubG hJoined
      have hValid : ValidForest G (stageDepth n) (iterForest G w (k + 1)) := by
        rw [hstep]
        exact hValidJoinedG
      have hPg : parentGraph hValid = parentGraph hJoined :=
        parentGraph_congr hstep hValid hJoined
      have hmin :
          ∀ u : Fin n,
            2 ^ k ≤ (oldFragment (iterForest G w k) ((iterForest G w k).label u)).card := by
        rcases ih.fragmentBound with hterm | hsz
        · rcases hnotSingle with ⟨x, y, hxy⟩
          exact False.elim (hxy (hterm x y))
        · exact hsz
      refine
        { valid := hValid
          certified := by
            rw [hPg]
            exact hCertJoined
          fragmentBound := Or.inr ?_ }
      intro v
      have hproper :
          ∃ z : Fin n, (iterForest G w k).label z ≠ (iterForest G w k).label v := by
        rcases hnotSingle with ⟨x, y, hxy⟩
        by_cases hxv : (iterForest G w k).label x = (iterForest G w k).label v
        · exact ⟨y, fun hyv => hxy (hxv.trans hyv.symm)⟩
        · exact ⟨x, hxv⟩
      have htwice :
          2 * 2 ^ k ≤
            (joinedComponent (parentGraph hF) G (stageDepth n) (iterForest G w k) w v).card :=
        parentGraph_joinedComponent_card_ge_twice hF w connected hmin hproper
      have hcompEq :
          joinedComponent (parentGraph hF) G (stageDepth n) (iterForest G w k) w v =
            oldFragment (joinedForest G (stageDepth n) (iterForest G w k) w)
              ((joinedForest G (stageDepth n) (iterForest G w k) w).label v) :=
        componentFinset_eq_oldFragment
          (fun u₁ u₂ => (joined_label_eq_iff hF w connected hnotSingle distinct u₁ u₂).symm) v
      rw [hstep]
      rw [← hcompEq]
      calc
        2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (joinedComponent (parentGraph hF) G (stageDepth n) (iterForest G w k) w v).card :=
          htwice

/-- Validity certificate for the forest after `k` stages. -/
theorem iterForest_valid [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    ValidForest G (stageDepth n) (iterForest G w k) :=
  (stageInvariant connected distinct k).valid

/-- Every fragment after `k` stages has cardinality at least `min n (2 ^ k)`. -/
theorem iterForest_fragment_card_ge_min [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) (v : Fin n) :
    min n (2 ^ k) ≤ (oldFragment (iterForest G w k) ((iterForest G w k).label v)).card := by
  rcases (stageInvariant connected distinct k).fragmentBound with hterm | hsize
  · have hEq : oldFragment (iterForest G w k) ((iterForest G w k).label v) = Finset.univ := by
      ext x
      simp [oldFragment, hterm x v]
    rw [hEq, Finset.card_fin]
    exact min_le_left n (2 ^ k)
  · exact Nat.le_trans (min_le_right n (2 ^ k)) (hsize v)

/-! ## Finite Termination Budget and `Nat.log2` Bound -/

private theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst n
    decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

/-- Whenever `n < 2 ^ (k + 1)`, at most one fragment of size `≥ 2 ^ k` can fit in
`Fin n`, so `iterForest G w k` must already be terminal. -/
theorem iterForest_terminal_of_lt_two_pow_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {k : Nat} (hbudget : n < 2 ^ (k + 1)) :
    IsTerminal (iterForest G w k) := by
  rcases (stageInvariant connected distinct k).fragmentBound with hterm | hsize
  · exact hterm
  · by_contra hnotTerm
    have hex : ∃ x y : Fin n, (iterForest G w k).label x ≠ (iterForest G w k).label y := by
      rcases terminal_or_exists_ne_label (iterForest G w k) with ht | hne
      · exact False.elim (hnotTerm ht)
      · exact hne
    rcases hex with ⟨x, y, hxy⟩
    let F := iterForest G w k
    let A := oldFragment F (F.label x)
    let B := oldFragment F (F.label y)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      have h1 : F.label z = F.label x := (Finset.mem_filter.mp hzx).2
      have h2 : F.label z = F.label y := (Finset.mem_filter.mp hzy).2
      exact hxy (h1.symm.trans h2)
    have hunion_le : (A ∪ B).card ≤ n := by
      calc
        (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_fin n
    have hcard_union : (A ∪ B).card = A.card + B.card :=
      Finset.card_union_of_disjoint hdisj
    have hA : 2 ^ k ≤ A.card := hsize x
    have hB : 2 ^ k ≤ B.card := hsize y
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

/-- `Nat.log2 n` stages always suffice to reach a terminal forest. -/
theorem iterForest_terminal_log2 [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    IsTerminal (iterForest G w (Nat.log2 n)) :=
  iterForest_terminal_of_lt_two_pow_succ connected distinct (lt_two_pow_log2_succ n)

/-! ## Active Round and Occupied-Slot Complexity Bounds -/

/-- Each step uses at most `3 * n` active rounds (including `n = 0`, where the
forest is vacuously terminal and `0 ≤ 0`). -/
theorem stepRounds_le {n : Nat} (F : Forest n) :
    stepRounds F ≤ 3 * n := by
  rcases terminal_or_exists_ne_label F with hterm | hnotSingle
  · rw [stepRounds_of_terminal hterm]
    exact Nat.zero_le _
  · rw [stepRounds_of_not_terminal hnotSingle]
    rcases hnotSingle with ⟨x, _, _⟩
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
    unfold activeStageRounds stageDepth
    omega

/-- Cumulative active rounds over `k` stages are bounded by `k * (3 * n)`. -/
theorem iterRounds_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (k : Nat) :
    iterRounds G w k ≤ k * (3 * n) := by
  induction k with
  | zero =>
    simp [iterRounds]
  | succ k ih =>
    have hstep : stepRounds (iterForest G w k) ≤ 3 * n :=
      stepRounds_le (iterForest G w k)
    calc
      iterRounds G w (k + 1)
          = iterRounds G w k + stepRounds (iterForest G w k) := rfl
      _ ≤ k * (3 * n) + 3 * n := Nat.add_le_add ih hstep
      _ = (k + 1) * (3 * n) := by rw [Nat.add_mul, Nat.one_mul]

/-- Each certified step uses at most `directedEdgeCount G + 3 * n` actual
occupied message slots across its minimum, notify, and reroot sub-phases. -/
theorem stepMessages_le [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G (stageDepth n) F)
    (hCert : GHS.HasLightestCuts G w (parentGraph hF)) :
    stepMessages G w F ≤ directedEdgeCount G + 3 * n := by
  rcases terminal_or_exists_ne_label F with hterm | hnotSingle
  · rw [stepMessages_of_terminal G w hterm]
    exact Nat.zero_le _
  · rw [stepMessages_of_not_terminal G w hnotSingle]
    unfold activeStageMessages
    have hmin : minimumStageMessages G w F ≤ directedEdgeCount G + n := by
      unfold minimumStageMessages
      rw [messages_phase hF w]
      exact Nat.add_le_add_left (nonrootCount_le F) (directedEdgeCount G)
    have hnot : notifyStageMessages G w F ≤ n :=
      SyncMSTNotify.messages_notify_le hF w
    have hrer : rerootStageMessages G w F ≤ n :=
      joined_messages_le_n hF w connected hnotSingle distinct hCert (n - 1)
    omega

/-- Cumulative actual occupied message slots over `k` active stages are bounded
by `k * (directedEdgeCount G + 3 * n)`. -/
theorem iterMessages_le [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) := by
  induction k with
  | zero =>
    simp [iterMessages]
  | succ k ih =>
    have hInv := stageInvariant connected distinct k
    have hstep :
        stepMessages G w (iterForest G w k) ≤ directedEdgeCount G + 3 * n :=
      stepMessages_le connected distinct hInv.valid hInv.certified
    calc
      iterMessages G w (k + 1)
          = iterMessages G w k + stepMessages G w (iterForest G w k) := rfl
      _ ≤ k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 3 * n) :=
        Nat.add_le_add ih hstep
      _ = (k + 1) * (directedEdgeCount G + 3 * n) := by rw [Nat.add_mul, Nat.one_mul]

/-! ## Freezing Behavior After Reaching a Terminal Forest -/

theorem iterForest_add_eq_of_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat} (hterm : IsTerminal (iterForest G w k)) (d : Nat) :
    iterForest G w (k + d) = iterForest G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    calc
      iterForest G w (k + (d + 1))
          = stepForest G w (iterForest G w (k + d)) := rfl
      _ = stepForest G w (iterForest G w k) := by rw [ih]
      _ = iterForest G w k := stepForest_of_terminal G w hterm

theorem iterRounds_add_eq_of_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat} (hterm : IsTerminal (iterForest G w k)) (d : Nat) :
    iterRounds G w (k + d) = iterRounds G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    calc
      iterRounds G w (k + (d + 1))
          = iterRounds G w (k + d) + stepRounds (iterForest G w (k + d)) := rfl
      _ = iterRounds G w k + stepRounds (iterForest G w k) := by
        rw [ih, iterForest_add_eq_of_terminal G w hterm d]
      _ = iterRounds G w k + 0 := by rw [stepRounds_of_terminal hterm]
      _ = iterRounds G w k := Nat.add_zero _

theorem iterMessages_add_eq_of_terminal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat} (hterm : IsTerminal (iterForest G w k)) (d : Nat) :
    iterMessages G w (k + d) = iterMessages G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    calc
      iterMessages G w (k + (d + 1))
          = iterMessages G w (k + d) + stepMessages G w (iterForest G w (k + d)) := rfl
      _ = iterMessages G w k + stepMessages G w (iterForest G w k) := by
        rw [ih, iterForest_add_eq_of_terminal G w hterm d]
      _ = iterMessages G w k + 0 := by rw [stepMessages_of_terminal G w hterm]
      _ = iterMessages G w k := Nat.add_zero _

theorem iterForest_eq_of_terminal_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hterm : IsTerminal (iterForest G w k)) :
    iterForest G w m = iterForest G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact iterForest_add_eq_of_terminal G w hterm (m - k)

theorem iterRounds_eq_of_terminal_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hterm : IsTerminal (iterForest G w k)) :
    iterRounds G w m = iterRounds G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact iterRounds_add_eq_of_terminal G w hterm (m - k)

theorem iterMessages_eq_of_terminal_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hterm : IsTerminal (iterForest G w k)) :
    iterMessages G w m = iterMessages G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact iterMessages_add_eq_of_terminal G w hterm (m - k)

/-! ## Separate Accounting for an Optional Terminal-Detection Minimum Phase -/

theorem detectionRounds_eq_of_connected {n : Nat} {G : SimpleGraph (Fin n)}
    (connected : G.Connected) :
    detectionRounds n = n := by
  obtain ⟨v⟩ := connected.nonempty
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  unfold detectionRounds stageDepth
  omega

theorem detectionMessages_eq [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    detectionMessages G w k =
      directedEdgeCount G + nonrootCount (iterForest G w k) := by
  unfold detectionMessages minimumStageMessages
  exact messages_phase (iterForest_valid connected distinct k) w

theorem detectionMessages_le [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    detectionMessages G w k ≤ directedEdgeCount G + n := by
  rw [detectionMessages_eq connected distinct k]
  exact Nat.add_le_add_left (nonrootCount_le (iterForest G w k)) (directedEdgeCount G)

/-! ## End-to-End Correctness and Complexity Theorems -/

/-- General finite-budget end-to-end correctness and active-stage complexity theorem:
for any stage budget `k` satisfying `n < 2 ^ (k + 1)`, the executable iteration
`iterForest G w k` yields a terminal valid forest whose parent graph is a
cut-certified minimum spanning tree of `G`, using at most `k * (3 * n)` active
rounds and at most `k * (directedEdgeCount G + 3 * n)` actual occupied slots. -/
theorem syncMST_of_lt_two_pow_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {k : Nat} (hbudget : n < 2 ^ (k + 1)) :
    let F := iterForest G w k
    let hF := iterForest_valid connected distinct k
    IsTerminal F ∧
      GHS.HasLightestCuts G w (parentGraph hF) ∧
      (parentGraph hF).IsAcyclic ∧
      (parentGraph hF).Connected ∧
      GHS.IsMinimumTree G w (parentGraph hF) ∧
      iterRounds G w k ≤ k * (3 * n) ∧
      iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) := by
  have hInv := stageInvariant connected distinct k
  have hTerm : IsTerminal (iterForest G w k) :=
    iterForest_terminal_of_lt_two_pow_succ connected distinct hbudget
  have hConn : (parentGraph hInv.valid).Connected :=
    connected_of_terminal hInv.valid connected hTerm
  obtain ⟨hAcyclic, hMinimum⟩ :=
    GHS.accepted_forest_and_agreement connected distinct hInv.certified
  have hPg : parentGraph (iterForest_valid connected distinct k) = parentGraph hInv.valid :=
    parentGraph_proof_irrel (iterForest_valid connected distinct k) hInv.valid
  refine ⟨hTerm, ?_, ?_, ?_, ?_, iterRounds_le G w k, iterMessages_le connected distinct k⟩
  · rw [hPg]
    exact hInv.certified
  · rw [hPg]
    exact hAcyclic
  · rw [hPg]
    exact hConn
  · rw [hPg]
    exact (hMinimum hConn).1

/-- Main logarithmic-stage end-to-end theorem at `k = Nat.log2 n`.
Running `Nat.log2 n` stages of `iterForest G w` starting from `singletonForest n`
produces a terminal valid forest whose parent graph is a cut-certified minimum
spanning tree of `G`, charging only active stages:
- active rounds `≤ Nat.log2 n * (3 * n)`,
- actual occupied message slots `≤ Nat.log2 n * (directedEdgeCount G + 3 * n)`. -/
theorem syncMST_log2 [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n
    let F := iterForest G w k
    let hF := iterForest_valid connected distinct k
    IsTerminal F ∧
      GHS.HasLightestCuts G w (parentGraph hF) ∧
      (parentGraph hF).IsAcyclic ∧
      (parentGraph hF).Connected ∧
      GHS.IsMinimumTree G w (parentGraph hF) ∧
      iterRounds G w k ≤ k * (3 * n) ∧
      iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) :=
  syncMST_of_lt_two_pow_succ connected distinct (lt_two_pow_log2_succ n)

/-- Running beyond `Nat.log2 n` stages leaves the forest frozen and incurs no
additional active rounds or occupied message slots. -/
theorem syncMST_after_log2 [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {m : Nat} (hm : Nat.log2 n ≤ m) :
    iterForest G w m = iterForest G w (Nat.log2 n) ∧
      iterRounds G w m ≤ Nat.log2 n * (3 * n) ∧
      iterMessages G w m ≤ Nat.log2 n * (directedEdgeCount G + 3 * n) := by
  have hTerm := iterForest_terminal_log2 connected distinct
  refine ⟨iterForest_eq_of_terminal_ge G w hm hTerm, ?_, ?_⟩
  · rw [iterRounds_eq_of_terminal_ge G w hm hTerm]
    exact iterRounds_le G w (Nat.log2 n)
  · rw [iterMessages_eq_of_terminal_ge G w hm hTerm]
    exact iterMessages_le connected distinct (Nat.log2 n)

/-- Separate accounting for charging one additional terminal-detection minimum
phase after `Nat.log2 n` stages. In that phase, every root observes
`selected ... r = none` (confirming no outgoing edge exists from its fragment),
adding `n` rounds and at most `directedEdgeCount G + n` occupied slots.
Local halting/broadcast across all vertices remains future work. -/
theorem syncMST_log2_with_detection [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n
    let F := iterForest G w k
    (∀ r : Fin n, F.label r = r → selected G (stageDepth n) F w r = none) ∧
      iterRounds G w k + detectionRounds n ≤ k * (3 * n) + n ∧
      iterMessages G w k + detectionMessages G w k ≤
        k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + n) := by
  have hTerm := iterForest_terminal_log2 connected distinct
  have hValid := iterForest_valid connected distinct (Nat.log2 n)
  have hDetR : detectionRounds n = n := detectionRounds_eq_of_connected connected
  have hDetM : detectionMessages G w (Nat.log2 n) ≤ directedEdgeCount G + n :=
    detectionMessages_le connected distinct (Nat.log2 n)
  have hIterR := iterRounds_le G w (Nat.log2 n)
  have hIterM := iterMessages_le connected distinct (Nat.log2 n)
  refine ⟨fun r hr => terminal_selected_none hValid w hTerm hr, ?_, ?_⟩
  · omega
  · omega

end DistributedAlgorithms.SyncMSTIteration
