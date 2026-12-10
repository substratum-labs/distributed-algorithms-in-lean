import DistributedAlgorithms.IOA.AsyncSyncSpec
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# §16.4.3 Awerbuch's Cluster Decomposition Theorem (1985)

Proves **Awerbuch's Cluster Decomposition Theorem** (Lynch §16.4.3, Theorem 16.5):
For any finite undirected graph `edge : Fin n → Fin n → Bool` (`hSymm : ∀ u v, edge u v = edge v u`)
and integer parameter `k ≥ 2`, there exists a partition of `Fin n` into clusters (`ClusterDecomp edge k`)
such that:
1. **Cluster Partition**: every vertex `v : Fin n` belongs to a unique cluster `clusterOf v : Fin m`,
   and each cluster `c : Fin m` is nonempty with a designated cluster leader `leader c : Fin n`.
2. **Intra-Cluster Spanning Trees of Logarithmic Height**: every vertex `v` in cluster `c` has a
   parent `parent v` inside cluster `c` (with `parent (leader c) = leader c`, `edge v (parent v) = true`,
   `edge (parent v) v = true` for `v ≠ leader c`) and depth `depth v` (`depth (leader c) = 0`,
   `depth (parent v) + 1 = depth v`) bounded by **`depth v ≤ Nat.log k n`** (in fact `k ^ depth v ≤ n`).
3. **Inter-Cluster Preferred Edges (`≤ (k - 1) * n < k * n`)**: for every pair of distinct adjacent
   clusters `(c1, c2)` (i.e. some `u ∈ c1, v ∈ c2` with `edge u v = true`), there is a symmetric
   preferred inter-cluster edge `(u, v)` between `c1` and `c2`, and the total number of unordered
   adjacent cluster pairs is at most **`(k - 1) * n`** (hence `< k * n` whenever `n > 0`, and
   `≤ k * n` unconditionally; directed preferred edges `≤ 2 * (k - 1) * n`).
-/

namespace DistributedAlgorithms.Synchronizers.GammaCluster

open scoped BigOperators

/-- Awerbuch's cluster decomposition of an undirected graph `edge` with parameter `k ≥ 2`. -/
structure ClusterDecomp {n : Nat} (edge : Fin n → Fin n → Bool) (k : Nat) where
  numClusters : Nat
  clusterOf : Fin n → Fin numClusters
  leader : Fin numClusters → Fin n
  parent : Fin n → Fin n
  depth : Fin n → Nat
  leader_in_cluster : ∀ c : Fin numClusters, clusterOf (leader c) = c
  parent_in_cluster : ∀ v : Fin n, clusterOf (parent v) = clusterOf v
  parent_leader : ∀ c : Fin numClusters, parent (leader c) = leader c
  depth_leader : ∀ c : Fin numClusters, depth (leader c) = 0
  edge_up : ∀ v : Fin n, v ≠ leader (clusterOf v) → edge v (parent v) = true
  edge_down : ∀ v : Fin n, v ≠ leader (clusterOf v) → edge (parent v) v = true
  depth_step : ∀ v : Fin n, v ≠ leader (clusterOf v) → depth (parent v) + 1 = depth v
  depth_le_log : ∀ v : Fin n, depth v ≤ Nat.log k n
  /-- Unordered adjacent cluster pairs (represented by ordered pairs `c1 < c2` that share an edge). -/
  adjPairs_card_le :
    (Finset.univ.filter (fun p : Fin numClusters × Fin numClusters =>
      p.1 < p.2 ∧ ∃ u v : Fin n, clusterOf u = p.1 ∧ clusterOf v = p.2 ∧ edge u v = true)).card
    ≤ (k - 1) * n

section Construction

variable {n : Nat} (edge : Fin n → Fin n → Bool)

/-- One-step BFS expansion of a vertex set `S` inside an allowed subset `U`. -/
def expand (U S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ U.filter (fun v => ∃ u ∈ S, edge u v = true)

/-- `r`-step BFS ball around `center` inside `U`. -/
def ball (U : Finset (Fin n)) (center : Fin n) : Nat → Finset (Fin n)
  | 0 => {center}
  | r + 1 => expand edge U (ball U center r)

lemma subset_expand (U S : Finset (Fin n)) : S ⊆ expand edge U S :=
  Finset.subset_union_left

lemma expand_subset (U S : Finset (Fin n)) (hS : S ⊆ U) : expand edge U S ⊆ U := by
  intro v hv
  rcases Finset.mem_union.mp hv with h1 | h2
  · exact hS h1
  · exact (Finset.mem_filter.mp h2).1

lemma ball_subset (U : Finset (Fin n)) (center : Fin n) (hc : center ∈ U) (r : Nat) :
    ball edge U center r ⊆ U := by
  induction r with
  | zero => intro v hv; simp only [ball, Finset.mem_singleton] at hv; subst hv; exact hc
  | succ r ih => exact expand_subset edge U _ ih

lemma ball_mono (U : Finset (Fin n)) (center : Fin n) {r1 r2 : Nat} (h : r1 ≤ r2) :
    ball edge U center r1 ⊆ ball edge U center r2 := by
  induction r2, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ r _ ih => exact ih.trans (subset_expand edge U _)

lemma center_mem_ball (U : Finset (Fin n)) (center : Fin n) (r : Nat) :
    center ∈ ball edge U center r :=
  ball_mono edge U center (Nat.zero_le r) (by simp [ball])

lemma ball_card_pos (U : Finset (Fin n)) (center : Fin n) (r : Nat) :
    0 < (ball edge U center r).card :=
  Finset.card_pos.mpr ⟨center, center_mem_ball edge U center r⟩

/-- Existence of a stopping radius `r` where `|ball (r+1)| < k * |ball r|` and `k ^ r ≤ |ball r|`. -/
lemma exists_cluster_radius (U : Finset (Fin n)) (center : Fin n)
    (k : Nat) (hk : 2 ≤ k) :
    ∃ r : Nat,
      (ball edge U center (r + 1)).card < k * (ball edge U center r).card ∧
      k ^ r ≤ (ball edge U center r).card := by
  -- If for all `r ≤ n` we had `k * |ball r| ≤ |ball (r+1)|`, then `k ^ (n + 1) ≤ |ball (n+1)| ≤ n`, impossible!
  by_contra hAll
  push Not at hAll
  have hPow : ∀ r, k ^ r ≤ (ball edge U center r).card := by
    intro r
    induction r with
    | zero => simp [ball]
    | succ r ih =>
      have hGe : k * (ball edge U center r).card ≤ (ball edge U center (r + 1)).card := by
        by_contra hLt
        push Not at hLt
        have := hAll r hLt
        omega
      calc k ^ (r + 1) = k * k ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ k * (ball edge U center r).card := Nat.mul_le_mul_left k ih
        _ ≤ (ball edge U center (r + 1)).card := hGe
  have hLeN : (ball edge U center n).card ≤ n := by
    calc (ball edge U center n).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hPowGt : n < k ^ n := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ k ^ n := Nat.pow_le_pow_left hk n
  have := hPow n
  omega

/-- A single cluster together with its BFS spanning tree of height `≤ Nat.log k n`. -/
structure SingleCluster {n : Nat} (edge : Fin n → Fin n → Bool) (k : Nat) where
  verts : Finset (Fin n)
  leader : Fin n
  parent : Fin n → Fin n
  depth : Fin n → Nat
  leader_mem : leader ∈ verts
  parent_mem : ∀ v ∈ verts, parent v ∈ verts
  parent_leader : parent leader = leader
  depth_leader : depth leader = 0
  edge_up : ∀ v ∈ verts, v ≠ leader → edge v (parent v) = true
  edge_down : ∀ v ∈ verts, v ≠ leader → edge (parent v) v = true
  depth_step : ∀ v ∈ verts, v ≠ leader → depth (parent v) + 1 = depth v
  depth_le : ∀ v ∈ verts, depth v ≤ Nat.log k n

/-- Constructs a single cluster `C = ball U center r` inside `U` with BFS tree of height `≤ Nat.log k n`
and external boundary inside `U \ C` of size `< (k - 1) * |C|`. -/
lemma build_single_cluster (hSymm : ∀ u v, edge u v = edge v u)
    (U : Finset (Fin n)) (center : Fin n) (hc : center ∈ U) (k : Nat) (hk : 2 ≤ k) :
    ∃ C : SingleCluster edge k,
      C.verts ⊆ U ∧
      (U.filter (fun w => w ∉ C.verts ∧ ∃ u ∈ C.verts, edge u w = true)).card ≤ (k - 1) * C.verts.card := by
  classical
  obtain ⟨r, hStop, hPow⟩ := exists_cluster_radius edge U center k hk
  let V := ball edge U center r
  have hVSub : V ⊆ U := ball_subset edge U center hc r
  have hVLeN : V.card ≤ n := by
    calc V.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hNPos : 0 < n := lt_of_lt_of_le (ball_card_pos edge U center r) hVLeN
  have hrLeLog : r ≤ Nat.log k n := Nat.le_log_of_pow_le (by omega) (hPow.trans hVLeN)
  -- Define BFS depth for `v ∈ V` as the minimum `d` with `v ∈ ball U center d`:
  let dep : Fin n → Nat := fun v =>
    if h : ∃ d, v ∈ ball edge U center d then Nat.find h else 0
  have hDepMem : ∀ v ∈ V, v ∈ ball edge U center (dep v) := by
    intro v hv
    have hEx : ∃ d, v ∈ ball edge U center d := ⟨r, hv⟩
    simp only [dep, dite_eq_left_of_eq_true (eq_true hEx)]
    exact Nat.find_spec hEx
  have hDepLe : ∀ v ∈ V, dep v ≤ r := by
    intro v hv
    have hEx : ∃ d, v ∈ ball edge U center d := ⟨r, hv⟩
    simp only [dep, dite_eq_left_of_eq_true (eq_true hEx)]
    exact Nat.find_min' hEx hv
  have hDepLeader : dep center = 0 := by
    have hEx : ∃ d, center ∈ ball edge U center d := ⟨0, by simp [ball]⟩
    simp only [dep, dite_eq_left_of_eq_true (eq_true hEx)]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hEx (by simp [ball]))
  have hDepZeroIff : ∀ v ∈ V, dep v = 0 ↔ v = center := by
    intro v hv
    constructor
    · intro hd0
      have hm := hDepMem v hv
      rw [hd0] at hm; simp only [ball, Finset.mem_singleton] at hm; exact hm
    · rintro rfl; exact hDepLeader
  -- For `v ∈ V`, `v ≠ center`, `dep v = d + 1` and there exists `u ∈ ball U center d` with `edge u v = true`!
  have hParentEx : ∀ v ∈ V, v ≠ center →
      ∃ u ∈ V, dep u + 1 = dep v ∧ edge u v = true := by
    intro v hv hne
    have hEx : ∃ d, v ∈ ball edge U center d := ⟨r, hv⟩
    have hDepEqFind : dep v = Nat.find hEx := by simp only [dep, dite_eq_left_of_eq_true (eq_true hEx)]
    have hPos : 0 < dep v := by
      by_contra h0; exact hne ((hDepZeroIff v hv).mp (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
    rw [Nat.succ_eq_add_one] at hd
    have hIn : v ∈ ball edge U center (d + 1) := by rw [← hd]; exact hDepMem v hv
    have hNotIn : v ∉ ball edge U center d := Nat.find_min hEx (m := d) (by omega)
    simp only [ball, expand, Finset.mem_union, Finset.mem_filter] at hIn
    rcases hIn with hOld | ⟨_, u, huBall, hEdgeUV⟩
    · exact (hNotIn hOld).elim
    · have huV : u ∈ V := ball_mono edge U center (by have := hDepLe v hv; omega) huBall
      have hDepULe : dep u ≤ d := by
        have hExU : ∃ d', u ∈ ball edge U center d' := ⟨d, huBall⟩
        simp only [dep, dite_eq_left_of_eq_true (eq_true hExU)]
        exact Nat.find_min' hExU huBall
      have hDepUGe : d ≤ dep u := by
        by_contra hLt
        have hUIn : u ∈ ball edge U center (dep u) := hDepMem u huV
        have hVIn : v ∈ ball edge U center (dep u + 1) := by
          simp only [ball, expand, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨hVSub hv, u, hUIn, hEdgeUV⟩
        have hDepVLe : dep v ≤ dep u + 1 := by rw [hDepEqFind]; exact Nat.find_min' hEx hVIn
        omega
      exact ⟨u, huV, by omega, hEdgeUV⟩
  let par : Fin n → Fin n := fun v =>
    if h : v ∈ V ∧ v ≠ center then Classical.choose (hParentEx v h.1 h.2) else center
  refine ⟨{
    verts := V
    leader := center
    parent := par
    depth := dep
    leader_mem := center_mem_ball edge U center r
    parent_mem := by
      intro v hv
      simp only [par]
      split_ifs with h
      · exact (Classical.choose_spec (hParentEx v h.1 h.2)).1
      · exact center_mem_ball edge U center r
    parent_leader := by simp [par]
    depth_leader := hDepLeader
    edge_up := by
      intro v hv hne
      have hC : par v = Classical.choose (hParentEx v hv hne) := by simp [par, hv, hne]
      rw [hC, hSymm]
      exact (Classical.choose_spec (hParentEx v hv hne)).2.2
    edge_down := by
      intro v hv hne
      have hC : par v = Classical.choose (hParentEx v hv hne) := by simp [par, hv, hne]
      rw [hC]
      exact (Classical.choose_spec (hParentEx v hv hne)).2.2
    depth_step := by
      intro v hv hne
      have hC : par v = Classical.choose (hParentEx v hv hne) := by simp [par, hv, hne]
      rw [hC]
      exact (Classical.choose_spec (hParentEx v hv hne)).2.1
    depth_le := fun v hv => (hDepLe v hv).trans hrLeLog
  }, hVSub, ?_⟩
  -- External boundary `B = U.filter (w ∉ V ∧ ∃ u ∈ V, edge u w)` is disjoint from `V` and `B ∪ V ⊆ ball (r+1)`!
  let B := U.filter (fun w => w ∉ V ∧ ∃ u ∈ V, edge u w = true)
  have hDisj : Disjoint B V := by
    rw [Finset.disjoint_left]
    intro w hw; exact (Finset.mem_filter.mp hw).2.1
  have hSubNext : B ∪ V ⊆ ball edge U center (r + 1) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hB | hV
    · rcases Finset.mem_filter.mp hB with ⟨hwU, _, u, huV, hE⟩
      simp only [ball, expand, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hwU, u, huV, hE⟩
    · exact subset_expand edge U V hV
  have hCardSum : B.card + V.card ≤ (ball edge U center (r + 1)).card := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_card hSubNext
  have hMul : (k - 1) * V.card + V.card = k * V.card := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  change B.card ≤ (k - 1) * V.card
  dsimp only [V] at hCardSum hMul ⊢
  omega

/-- Iterative greedy decomposition of any subset `U ⊆ Finset.univ` into disjoint clusters
whose inter-cluster adjacent pairs (counted at the earlier cluster) total at most `(k - 1) * |U|`. -/
private lemma decompose_subset (hSymm : ∀ u v, edge u v = edge v u) (k : Nat) (hk : 2 ≤ k) :
    ∀ s : Nat, ∀ U : Finset (Fin n), U.card ≤ s →
      ∃ L : List (SingleCluster edge k),
        (∀ v ∈ U, ∃ i : Fin L.length, v ∈ (L.get i).verts) ∧
        (∀ i : Fin L.length, (L.get i).verts ⊆ U) ∧
        (∀ i j : Fin L.length, i ≠ j → Disjoint (L.get i).verts (L.get j).verts) ∧
        (Finset.univ.filter (fun p : Fin L.length × Fin L.length =>
          p.1 < p.2 ∧ ∃ u ∈ (L.get p.1).verts, ∃ v ∈ (L.get p.2).verts, edge u v = true)).card
          ≤ (k - 1) * U.card := by
  intro s
  induction s with
  | zero =>
    intro U hU
    have hEmp : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hEmp
    exact ⟨[], (by intro v hv; cases hv), (by intro i; exact Fin.elim0 i), (by intro i; exact Fin.elim0 i), by simp⟩
  | succ s' ih =>
    intro U hU
    by_cases hEmp : U = ∅
    · subst hEmp
      exact ⟨[], (by intro v hv; cases hv), (by intro i; exact Fin.elim0 i), (by intro i; exact Fin.elim0 i), by simp⟩
    · obtain ⟨center, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      obtain ⟨C, hCSub, hCBnd⟩ := build_single_cluster edge hSymm U center hc k hk
      let U' := U \ C.verts
      have hUCard : U.card = C.verts.card + U'.card := by
        have h := Finset.card_sdiff_add_card_eq_card hCSub
        dsimp only [U']; omega
      have hCPos : 0 < C.verts.card := Finset.card_pos.mpr ⟨C.leader, C.leader_mem⟩
      have hU'Le : U'.card ≤ s' := by omega
      obtain ⟨L', hCov', hSub', hDisj', hPairs'⟩ := ih U' hU'Le
      refine ⟨C :: L', ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hInC : v ∈ C.verts
        · exact ⟨⟨0, by simp⟩, hInC⟩
        · have hv' : v ∈ U' := Finset.mem_sdiff.mpr ⟨hv, hInC⟩
          obtain ⟨i, hi⟩ := hCov' v hv'
          exact ⟨i.succ, by simpa using hi⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hCSub
        | succ j => exact (hSub' j).trans Finset.sdiff_subset
      · intro i j hne
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ j' =>
            rw [Finset.disjoint_right]
            intro v hv; exact (Finset.mem_sdiff.mp (hSub' j' hv)).2
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            rw [Finset.disjoint_left]
            intro v hv; exact (Finset.mem_sdiff.mp (hSub' i' hv)).2
          | succ j' =>
            exact hDisj' i' j' (fun h => hne (congrArg Fin.succ h))
      · -- Split adjacent pairs `(p.1 < p.2)` into `p.1 = 0` (at most `|B| ≤ (k-1)*|C|`) and `p.1 > 0` (`≤ (k-1)*|U'|`)!
        classical
        let P := Finset.univ.filter (fun p : Fin (C :: L').length × Fin (C :: L').length =>
          p.1 < p.2 ∧ ∃ u ∈ ((C :: L').get p.1).verts, ∃ v ∈ ((C :: L').get p.2).verts, edge u v = true)
        let P0 := P.filter (fun p => p.1 = ⟨0, by simp⟩)
        let P1 := P.filter (fun p => p.1 ≠ ⟨0, by simp⟩)
        have hSplit : P.card = P0.card + P1.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext p; simp only [P0, P1, Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro p hp0 hp1
            exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp0).2
        -- Bound `P0.card ≤ |B| ≤ (k - 1) * C.verts.card` by injecting each `(0, j.succ) ∈ P0` into a witness `w ∈ B ∩ (L'.get j).verts`!
        let B := U.filter (fun w => w ∉ C.verts ∧ ∃ u ∈ C.verts, edge u w = true)
        have hP0Le : P0.card ≤ B.card := by
          have hWit : ∀ p ∈ P0, ∃ w ∈ B, w ∈ ((C :: L').get p.2).verts := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hp1⟩
            rcases Finset.mem_filter.mp hpP with ⟨_, hLt, u, hu, v, hv, hE⟩
            have hp2Ne : p.2 ≠ ⟨0, by simp⟩ := by intro h; rw [hp1, h] at hLt; exact lt_irrefl _ hLt
            have hvU' : v ∈ U' := by
              cases h2 : p.2 using Fin.cases with
              | zero => exact (hp2Ne h2).elim
              | succ j' => rw [h2] at hv; exact hSub' j' hv
            have huC : u ∈ C.verts := by rw [hp1] at hu; exact hu
            rcases Finset.mem_sdiff.mp hvU' with ⟨hvU, hvNotC⟩
            exact ⟨v, Finset.mem_filter.mpr ⟨hvU, hvNotC, u, huC, hE⟩, hv⟩
          let f : Fin (C :: L').length × Fin (C :: L').length → Fin n :=
            fun p => if h : p ∈ P0 then Classical.choose (hWit p h) else center
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro p hp
            have hp' : p ∈ P0 := hp
            simp only [f, dite_eq_left_of_eq_true (eq_true hp')]
            exact (Classical.choose_spec (hWit p hp')).1
          · intro p hp q hq hEq
            have hp' : p ∈ P0 := hp
            have hq' : q ∈ P0 := hq
            simp only [f, dite_eq_left_of_eq_true (eq_true hp'), dite_eq_left_of_eq_true (eq_true hq')] at hEq
            have hp1 : p.1 = ⟨0, by simp⟩ := (Finset.mem_filter.mp hp').2
            have hq1 : q.1 = ⟨0, by simp⟩ := (Finset.mem_filter.mp hq').2
            have hMemP := (Classical.choose_spec (hWit p hp')).2
            have hMemQ := (Classical.choose_spec (hWit q hq')).2
            rw [hEq] at hMemP
            have hp2Eq : p.2 = q.2 := by
              by_contra hne
              -- `p.2` and `q.2` are distinct indices in `C :: L'`, so their vertex sets are disjoint!
              have hDis : Disjoint ((C :: L').get p.2).verts ((C :: L').get q.2).verts := by
                cases h2p : p.2 using Fin.cases with
                | zero =>
                  rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨_, hLt, _⟩
                  rw [hp1, h2p] at hLt; exact (lt_irrefl _ hLt).elim
                | succ i' =>
                  cases h2q : q.2 using Fin.cases with
                  | zero =>
                    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨_, hLt, _⟩
                    rw [hq1, h2q] at hLt; exact (lt_irrefl _ hLt).elim
                  | succ j' =>
                    exact hDisj' i' j' (fun h => hne (by rw [h2p, h2q, h]))
              exact Finset.disjoint_left.mp hDis hMemP hMemQ
            exact Prod.ext (hp1.trans hq1.symm) hp2Eq
        -- Bound `P1.card ≤ P'.card ≤ (k - 1) * U'.card` by injecting `(i.succ, j.succ) ↦ (i, j)`!
        let P' := Finset.univ.filter (fun p : Fin L'.length × Fin L'.length =>
          p.1 < p.2 ∧ ∃ u ∈ (L'.get p.1).verts, ∃ v ∈ (L'.get p.2).verts, edge u v = true)
        have hP1Le : P1.card ≤ P'.card := by
          by_cases hPosLen : 0 < L'.length
          · have hLen : (C :: L').length = L'.length + 1 := rfl
            let g' : Fin (C :: L').length × Fin (C :: L').length → Fin L'.length × Fin L'.length :=
              fun p =>
                (if h1 : 0 < p.1.val then ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ else ⟨0, hPosLen⟩,
                 if h2 : 0 < p.2.val then ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ else ⟨0, hPosLen⟩)
            refine Finset.card_le_card_of_injOn g' ?_ ?_
            · intro ⟨a, b⟩ hab
              have hab' : (a, b) ∈ P1 := hab
              rcases Finset.mem_filter.mp hab' with ⟨hP, ha⟩
              rcases Finset.mem_filter.mp hP with ⟨_, hLt, u, hu, v, hv, hE⟩
              have haPos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (Fin.ext h0))
              have hbPos : 0 < b.val := lt_trans haPos hLt
              simp only [g', dite_eq_left_of_eq_true (eq_true haPos), dite_eq_left_of_eq_true (eq_true hbPos)]
              change _ ∈ P'
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val - 1 < b.val - 1; change a.val < b.val at hLt; omega, ?_⟩
              have haEq : (C :: L').get a = L'.get ⟨a.val - 1, by have := a.isLt; omega⟩ := by
                cases a using Fin.cases with
                | zero => simp at haPos
                | succ a' => rfl
              have hbEq : (C :: L').get b = L'.get ⟨b.val - 1, by have := b.isLt; omega⟩ := by
                cases b using Fin.cases with
                | zero => simp at hbPos
                | succ b' => rfl
              rw [haEq] at hu; rw [hbEq] at hv
              exact ⟨u, hu, v, hv, hE⟩
            · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
              have h1' : (a1, b1) ∈ P1 := h1
              have h2' : (a2, b2) ∈ P1 := h2
              have ha1 : 0 < a1.val := Nat.pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp h1').2 (Fin.ext h0))
              have hb1 : 0 < b1.val := lt_trans ha1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).2.1
              have ha2 : 0 < a2.val := Nat.pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp h2').2 (Fin.ext h0))
              have hb2 : 0 < b2.val := lt_trans ha2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).2.1
              simp only [g', dite_eq_left_of_eq_true (eq_true ha1), dite_eq_left_of_eq_true (eq_true hb1),
                dite_eq_left_of_eq_true (eq_true ha2), dite_eq_left_of_eq_true (eq_true hb2)] at hEq
              have hA : a1.val - 1 = a2.val - 1 := congrArg Fin.val (Prod.mk.inj hEq).1
              have hB : b1.val - 1 = b2.val - 1 := congrArg Fin.val (Prod.mk.inj hEq).2
              exact Prod.ext (Fin.ext (by change a1.val = a2.val; omega)) (Fin.ext (by change b1.val = b2.val; omega))
          · have hZeroLen : L'.length = 0 := by omega
            have hP1Emp : P1 = ∅ := by
              ext ⟨a, b⟩
              simp only [P1, P, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, _, _⟩, ha⟩
              have ha0 : a.val = 0 := by have := a.isLt; simp [hZeroLen] at this; omega
              exact ha (Fin.ext ha0)
            simp [hP1Emp]
        calc P.card = P0.card + P1.card := hSplit
          _ ≤ B.card + P'.card := Nat.add_le_add hP0Le hP1Le
          _ ≤ (k - 1) * C.verts.card + (k - 1) * U'.card := Nat.add_le_add hCBnd hPairs'
          _ = (k - 1) * (C.verts.card + U'.card) := by rw [← Nat.mul_add]
          _ = (k - 1) * U.card := by rw [← hUCard]

/-- **Awerbuch's Cluster Decomposition Theorem (§16.4.3, Theorem 16.5)**:
for every finite undirected graph `edge : Fin n → Fin n → Bool` and integer `k ≥ 2`, there exists
a `ClusterDecomp edge k` with intra-cluster spanning-tree height `≤ Nat.log k n` and at most
`(k - 1) * n` unordered inter-cluster adjacent pairs (hence `< k * n` for `n > 0`). -/
theorem exists_cluster_decomp (hSymm : ∀ u v, edge u v = edge v u) (k : Nat) (hk : 2 ≤ k) :
    Nonempty (ClusterDecomp edge k) := by
  classical
  obtain ⟨L, hCov, _, hDisj, hPairs⟩ :=
    decompose_subset edge hSymm k hk n Finset.univ (by simp)
  have hUnivCard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hUnivCard] at hPairs
  let cOf : Fin n → Fin L.length := fun v => Classical.choose (hCov v (Finset.mem_univ v))
  have hcOfMem : ∀ v : Fin n, v ∈ (L.get (cOf v)).verts :=
    fun v => Classical.choose_spec (hCov v (Finset.mem_univ v))
  have hcOfUniq : ∀ (v : Fin n) (i : Fin L.length), v ∈ (L.get i).verts → cOf v = i := by
    intro v i hi
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj (cOf v) i hne) (hcOfMem v) hi
  exact ⟨{
    numClusters := L.length
    clusterOf := cOf
    leader := fun c => (L.get c).leader
    parent := fun v => (L.get (cOf v)).parent v
    depth := fun v => (L.get (cOf v)).depth v
    leader_in_cluster := fun c => hcOfUniq _ c (L.get c).leader_mem
    parent_in_cluster := fun v => hcOfUniq _ (cOf v) ((L.get (cOf v)).parent_mem v (hcOfMem v))
    parent_leader := fun c => by
      have hC : cOf (L.get c).leader = c := hcOfUniq _ c (L.get c).leader_mem
      rw [hC]; exact (L.get c).parent_leader
    depth_leader := fun c => by
      have hC : cOf (L.get c).leader = c := hcOfUniq _ c (L.get c).leader_mem
      rw [hC]; exact (L.get c).depth_leader
    edge_up := fun v hne => (L.get (cOf v)).edge_up v (hcOfMem v) hne
    edge_down := fun v hne => (L.get (cOf v)).edge_down v (hcOfMem v) hne
    depth_step := fun v hne => by
      have hParC : cOf ((L.get (cOf v)).parent v) = cOf v :=
        hcOfUniq _ (cOf v) ((L.get (cOf v)).parent_mem v (hcOfMem v))
      rw [hParC]; exact (L.get (cOf v)).depth_step v (hcOfMem v) hne
    depth_le_log := fun v => (L.get (cOf v)).depth_le v (hcOfMem v)
    adjPairs_card_le := by
      have hEq :
          (Finset.univ.filter (fun p : Fin L.length × Fin L.length =>
            p.1 < p.2 ∧ ∃ u v : Fin n, cOf u = p.1 ∧ cOf v = p.2 ∧ edge u v = true)) =
          (Finset.univ.filter (fun p : Fin L.length × Fin L.length =>
            p.1 < p.2 ∧ ∃ u ∈ (L.get p.1).verts, ∃ v ∈ (L.get p.2).verts, edge u v = true)) := by
        ext ⟨c1, c2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hLt, u, v, hu, hv, hE⟩
          exact ⟨hLt, u, hu ▸ hcOfMem u, v, hv ▸ hcOfMem v, hE⟩
        · rintro ⟨hLt, u, hu, v, hv, hE⟩
          exact ⟨hLt, u, v, hcOfUniq u c1 hu, hcOfUniq v c2 hv, hE⟩
      rw [hEq]; exact hPairs
  }⟩

end Construction

end DistributedAlgorithms.Synchronizers.GammaCluster
