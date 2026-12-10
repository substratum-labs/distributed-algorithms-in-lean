import DistributedAlgorithms.IOA.AsyncSyncGammaCluster

/-!
# §16.4.3 Synchronizer Gamma ($\gamma$)

Implements Awerbuch's Synchronizer $\gamma$ as a real `PointToPoint.network` IOA over any
Awerbuch cluster decomposition `D : ClusterDecomp edge k` (`k ≥ 2`, `H = Nat.log k n`):
- **Preferred inter-cluster edges (`prefEdge`)**: for every pair of distinct adjacent clusters
  `(c1, c2)`, selects one preferred edge `(u, v)` with `D.clusterOf u = c1`, `D.clusterOf v = c2`,
  `edge u v = true` (symmetrically for `(c2, c1)`), totaling at most `2 * (k - 1) * n` directed edges.
- **4-Phase Protocol per Round `r`**:
  1. Intra-cluster convergecast of `.subtreeSafe r` up each cluster's spanning tree to `D.leader c`.
  2. Intra-cluster broadcast of `.clusterSafe r` down each cluster's tree, followed by `.nbClusterSafe r`
     across every preferred inter-cluster edge `(u, v)` to adjacent clusters.
  3. Intra-cluster convergecast of `.subtreeReady r` up each cluster's tree once every node in the
     cluster has `clusterSafe` and has received `.nbClusterSafe r` on all incoming preferred edges.
  4. Intra-cluster broadcast of `.pulse r` down each cluster's tree; every node emits `respond v r`
     (`go(v, r)`) upon becoming `pulseReady`.

Proves:
1. **Unconditional Controller Soundness** (`gamma_sound`, no fairness, no `NoStops`):
   whenever `respond v r` occurs at step `k`, every in-neighbor `w` of `v` (`edge w v = true`)
   already has `selfSafe r = true` at step `k`.
2. **Exact `O(k * n)` Sync Message Bound** (`gamma_sends_le_rounds_mul_kn`):
   total Gamma sync messages across rounds `< R` are at most `R * ((2 * k + 2) * n)`.
3. **Weak-Fairness Liveness** (`gamma_live`): whenever all nodes have `selfSafe r = true` at step `k`,
   every node `v` eventually emits `respond v r`.
4. **Parallel `O(log_k n * (ell + wireD))` Controller Latency** (`gamma_timed`):
   whenever all nodes have `selfSafe r = true` at step `k`, every node `v` emits `respond v r` by
   `time k + (4 * Nat.log k n + 2) * ell + (4 * Nat.log k n + 1) * wireD`.
-/

namespace DistributedAlgorithms.Synchronizers.Gamma

open IOA
open DistributedAlgorithms.Synchronizers.GammaCluster
open scoped BigOperators NNReal

/-- Symmetric selector of one preferred directed edge per ordered pair of adjacent clusters. -/
noncomputable def prefEdgeOf {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (hSymm : ∀ u v, edge u v = edge v u)
    (c1 c2 : Fin D.numClusters) : Option (SyncEdge edge) :=
  by
    classical
    exact if hLt : c1 < c2 then
      if hEx : ∃ u v : Fin n, D.clusterOf u = c1 ∧ D.clusterOf v = c2 ∧ edge u v = true then
        let u := Classical.choose hEx
        let v := Classical.choose (Classical.choose_spec hEx)
        let hv := Classical.choose_spec (Classical.choose_spec hEx)
        some ⟨(u, v), hv.2.2⟩
      else none
    else if hGt : c2 < c1 then
      if hEx : ∃ u v : Fin n, D.clusterOf u = c2 ∧ D.clusterOf v = c1 ∧ edge u v = true then
        let u := Classical.choose hEx
        let v := Classical.choose (Classical.choose_spec hEx)
        let hv := Classical.choose_spec (Classical.choose_spec hEx)
        some ⟨(v, u), by rw [hSymm]; exact hv.2.2⟩
      else none
    else none

/-- Predicate marking preferred inter-cluster edges `e` in `D`. -/
noncomputable def isPrefEdge {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (hSymm : ∀ u v, edge u v = edge v u)
    (e : SyncEdge edge) : Bool :=
  by
    classical
    exact decide (prefEdgeOf D hSymm (D.clusterOf e.1.1) (D.clusterOf e.1.2) = some e)

lemma prefEdgeOf_spec {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (hSymm : ∀ u v, edge u v = edge v u)
    {c1 c2 : Fin D.numClusters} {e : SyncEdge edge}
    (h : prefEdgeOf D hSymm c1 c2 = some e) :
    c1 ≠ c2 ∧ D.clusterOf e.1.1 = c1 ∧ D.clusterOf e.1.2 = c2 := by
  classical
  unfold prefEdgeOf at h
  split_ifs at h with hLt hEx hGt hEx'
  · cases Option.some.inj h
    have hv := Classical.choose_spec (Classical.choose_spec hEx)
    exact ⟨ne_of_lt hLt, hv.1, hv.2.1⟩
  · cases Option.some.inj h
    have hv := Classical.choose_spec (Classical.choose_spec hEx')
    exact ⟨ne_of_gt hGt, hv.2.1, hv.1⟩

lemma exists_prefEdge_of_adj {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (hSymm : ∀ u v, edge u v = edge v u)
    {c1 c2 : Fin D.numClusters} (hne : c1 ≠ c2)
    (hAdj : ∃ u v : Fin n, D.clusterOf u = c1 ∧ D.clusterOf v = c2 ∧ edge u v = true) :
    ∃ e : SyncEdge edge, prefEdgeOf D hSymm c1 c2 = some e ∧
      isPrefEdge D hSymm e = true ∧ D.clusterOf e.1.1 = c1 ∧ D.clusterOf e.1.2 = c2 := by
  classical
  rcases lt_or_gt_of_ne hne with hLt | hGt
  · let e : SyncEdge edge := ⟨(Classical.choose hAdj, Classical.choose (Classical.choose_spec hAdj)),
        (Classical.choose_spec (Classical.choose_spec hAdj)).2.2⟩
    have hEq : prefEdgeOf D hSymm c1 c2 = some e := by
      unfold prefEdgeOf
      rw [dite_eq_left_of_eq_true (eq_true hLt), dite_eq_left_of_eq_true (eq_true hAdj)]
    have hv := Classical.choose_spec (Classical.choose_spec hAdj)
    refine ⟨e, hEq, ?_, hv.1, hv.2.1⟩
    unfold isPrefEdge; rw [decide_eq_true_iff]
    have h1 : D.clusterOf e.1.1 = c1 := hv.1
    have h2 : D.clusterOf e.1.2 = c2 := hv.2.1
    rw [h1, h2]; exact hEq
  · have hAdj' : ∃ u v : Fin n, D.clusterOf u = c2 ∧ D.clusterOf v = c1 ∧ edge u v = true := by
      rcases hAdj with ⟨u, v, hu, hv, hE⟩
      exact ⟨v, u, hv, hu, by rw [hSymm]; exact hE⟩
    have hNotLt : ¬ c1 < c2 := not_lt_of_gt hGt
    let e : SyncEdge edge := ⟨(Classical.choose (Classical.choose_spec hAdj'), Classical.choose hAdj'),
        by rw [hSymm]; exact (Classical.choose_spec (Classical.choose_spec hAdj')).2.2⟩
    have hEq : prefEdgeOf D hSymm c1 c2 = some e := by
      unfold prefEdgeOf
      rw [dite_eq_right_of_eq_false (eq_false hNotLt), dite_eq_left_of_eq_true (eq_true hGt),
          dite_eq_left_of_eq_true (eq_true hAdj')]
    have hv := Classical.choose_spec (Classical.choose_spec hAdj')
    refine ⟨e, hEq, ?_, hv.2.1, hv.1⟩
    unfold isPrefEdge; rw [decide_eq_true_iff]
    have h1 : D.clusterOf e.1.1 = c1 := hv.2.1
    have h2 : D.clusterOf e.1.2 = c2 := hv.1
    rw [h1, h2]; exact hEq

/-- Total directed preferred edges are at most `2 * (k - 1) * n`. -/
lemma prefEdges_card_le {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (hSymm : ∀ u v, edge u v = edge v u) :
    (Finset.univ.filter (fun e : SyncEdge edge => isPrefEdge D hSymm e = true)).card
      ≤ 2 * (k - 1) * n := by
  classical
  let E := Finset.univ.filter (fun e : SyncEdge edge => isPrefEdge D hSymm e = true)
  let E1 := E.filter (fun e => D.clusterOf e.1.1 < D.clusterOf e.1.2)
  let E2 := E.filter (fun e => D.clusterOf e.1.2 < D.clusterOf e.1.1)
  have hSplit : E.card = E1.card + E2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        have hP : prefEdgeOf D hSymm (D.clusterOf e.1.1) (D.clusterOf e.1.2) = some e := by
          have hT := (Finset.mem_filter.mp he).2
          unfold isPrefEdge at hT; exact of_decide_eq_true hT
        rcases lt_or_gt_of_ne (prefEdgeOf_spec D hSymm hP).1 with h1 | h2
        · exact Or.inl ⟨he, h1⟩
        · exact Or.inr ⟨he, h2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  let Pairs := Finset.univ.filter (fun p : Fin D.numClusters × Fin D.numClusters =>
    p.1 < p.2 ∧ ∃ u v : Fin n, D.clusterOf u = p.1 ∧ D.clusterOf v = p.2 ∧ edge u v = true)
  have hE1Le : E1.card ≤ Pairs.card := by
    refine Finset.card_le_card_of_injOn (fun e => (D.clusterOf e.1.1, D.clusterOf e.1.2)) ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hLt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt, e.1.1, e.1.2, rfl, rfl, e.2⟩
    · intro e1 he1 e2 he2 hEq
      have h1 : prefEdgeOf D hSymm (D.clusterOf e1.1.1) (D.clusterOf e1.1.2) = some e1 :=
        of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
      have h2 : prefEdgeOf D hSymm (D.clusterOf e2.1.1) (D.clusterOf e2.1.2) = some e2 :=
        of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
      have hc1 : D.clusterOf e1.1.1 = D.clusterOf e2.1.1 := (Prod.mk.inj hEq).1
      have hc2 : D.clusterOf e1.1.2 = D.clusterOf e2.1.2 := (Prod.mk.inj hEq).2
      rw [hc1, hc2] at h1
      exact Option.some.inj (h1.symm.trans h2)
  have hE2Le : E2.card ≤ Pairs.card := by
    refine Finset.card_le_card_of_injOn (fun e => (D.clusterOf e.1.2, D.clusterOf e.1.1)) ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hLt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt, e.1.2, e.1.1, rfl, rfl, by rw [hSymm]; exact e.2⟩
    · intro e1 he1 e2 he2 hEq
      have h1 : prefEdgeOf D hSymm (D.clusterOf e1.1.1) (D.clusterOf e1.1.2) = some e1 :=
        of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
      have h2 : prefEdgeOf D hSymm (D.clusterOf e2.1.1) (D.clusterOf e2.1.2) = some e2 :=
        of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
      have hc2 : D.clusterOf e1.1.2 = D.clusterOf e2.1.2 := (Prod.mk.inj hEq).1
      have hc1 : D.clusterOf e1.1.1 = D.clusterOf e2.1.1 := (Prod.mk.inj hEq).2
      rw [hc1, hc2] at h1
      exact Option.some.inj (h1.symm.trans h2)
  have hPLe := D.adjPairs_card_le
  have hMul : 2 * (k - 1) * n = (k - 1) * n + (k - 1) * n := by ring
  change E.card ≤ 2 * (k - 1) * n
  dsimp only [Pairs] at hE1Le hE2Le
  omega

/-- Descendant relation inside a cluster's spanning tree in `D`. -/
inductive InClusterDesc {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k) :
    Fin n → Fin n → Prop where
  | refl (v : Fin n) : InClusterDesc D v v
  | step {v c w : Fin n} (hc : c ≠ D.leader (D.clusterOf c)) (hp : D.parent c = v)
      (h : InClusterDesc D c w) : InClusterDesc D v w

lemma inClusterDesc_leader {n k : Nat} {edge : Fin n → Fin n → Bool}
    (D : ClusterDecomp edge k) (w : Fin n) :
    InClusterDesc D (D.leader (D.clusterOf w)) w := by
  have hAux : ∀ d, ∀ u : Fin n, D.depth u = d → InClusterDesc D (D.leader (D.clusterOf u)) u := by
    intro d
    induction d with
    | zero =>
      intro u hu
      by_cases hL : u = D.leader (D.clusterOf u)
      · rw [← hL]; exact .refl u
      · have := D.depth_step u hL; omega
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by
        intro h; rw [h, D.depth_leader] at hu; omega
      have hParD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      have hDescP := ih (D.parent u) hParD
      rw [D.parent_in_cluster u] at hDescP
      have hLift : ∀ a b, InClusterDesc D a b → ∀ c, c ≠ D.leader (D.clusterOf c) → D.parent c = b → InClusterDesc D a c := by
        intro a b hab
        induction hab with
        | refl v => intro c hc hp; exact .step hc hp (.refl c)
        | step hc' hp' _ ihd => intro c hc hp; exact .step hc' hp' (ihd c hc hp)
      exact hLift _ _ hDescP u hNe rfl
  exact hAux (D.depth w) w rfl

/-- Packets of Synchronizer Gamma (4 intra-cluster tree sweeps + 1 inter-cluster preferred hop). -/
inductive GammaPacket : Type where
  | subtreeSafe (round : Nat)
  | clusterSafe (round : Nat)
  | nbClusterSafe (round : Nat)
  | subtreeReady (round : Nat)
  | pulse (round : Nat)
  deriving DecidableEq

instance : Nonempty GammaPacket := ⟨.pulse 0⟩

abbrev Act {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  PointToPoint.Action (Fin n) (SyncEdge edge) GammaPacket Nat Nat Empty

/-- Local state of node `v` in Synchronizer Gamma. -/
structure Local (n : Nat) where
  selfSafe : Nat → Bool
  childSafe : Nat → Fin n → Bool
  sentSubSafe : Nat → Bool
  csRecv : Nat → Bool
  sentCSDown : Nat → Fin n → Bool
  sentPref : Nat → Fin n → Bool
  prefRecv : Nat → Fin n → Bool
  childReady : Nat → Fin n → Bool
  sentSubReady : Nat → Bool
  pulseRecv : Nat → Bool
  sentPulseDown : Nat → Fin n → Bool
  goEmitted : Nat → Bool
  stopped : Bool

def initialLocal (n : Nat) : Local n where
  selfSafe := fun _ => false
  childSafe := fun _ _ => false
  sentSubSafe := fun _ => false
  csRecv := fun _ => false
  sentCSDown := fun _ _ => false
  sentPref := fun _ _ => false
  prefRecv := fun _ _ => false
  childReady := fun _ _ => false
  sentSubReady := fun _ => false
  pulseRecv := fun _ => false
  sentPulseDown := fun _ _ => false
  goEmitted := fun _ => false
  stopped := false

def isLeader {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k) (v : Fin n) : Prop :=
  v = D.leader (D.clusterOf v)

def subSafeReady {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  st.selfSafe r = true ∧
  ∀ c : Fin n, c ≠ D.leader (D.clusterOf c) → D.parent c = v → st.childSafe r c = true

def csReady {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  if v = D.leader (D.clusterOf v) then subSafeReady D v st r else st.csRecv r = true

def subReadyReady {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  csReady D v st r ∧
  (∀ e : SyncEdge edge, e.1.2 = v → isPrefEdge D hSymm e = true → st.prefRecv r e.1.1 = true) ∧
  (∀ c : Fin n, c ≠ D.leader (D.clusterOf c) → D.parent c = v → st.childReady r c = true)

def pulseReady {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  if v = D.leader (D.clusterOf v) then subReadyReady D hSymm v st r else st.pulseRecv r = true

/-- Local transition relation of node `v` in Synchronizer Gamma. -/
def localStep {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) (v : Fin n)
    (st : Local n) (a : Act edge) (st' : Local n) : Prop :=
  match a with
  | .invoke j r =>
      j = v ∧ st' = { st with selfSafe := Function.update st.selfSafe r true }
  | .stop j =>
      j = v ∧ st' = { st with stopped := true }
  | .send e (.subtreeSafe r) =>
      e.1.1 = v ∧ v ≠ D.leader (D.clusterOf v) ∧ e.1.2 = D.parent v ∧ st.stopped = false ∧
      st.sentSubSafe r = false ∧ subSafeReady D v st r ∧
      st' = { st with sentSubSafe := Function.update st.sentSubSafe r true }
  | .send e (.clusterSafe r) =>
      e.1.1 = v ∧ e.1.2 ≠ D.leader (D.clusterOf e.1.2) ∧ D.parent e.1.2 = v ∧ st.stopped = false ∧
      st.sentCSDown r e.1.2 = false ∧ csReady D v st r ∧
      st' = { st with sentCSDown := fun r' c => if r' = r ∧ c = e.1.2 then true else st.sentCSDown r' c }
  | .send e (.nbClusterSafe r) =>
      e.1.1 = v ∧ isPrefEdge D hSymm e = true ∧ st.stopped = false ∧
      st.sentPref r e.1.2 = false ∧ csReady D v st r ∧
      st' = { st with sentPref := fun r' w => if r' = r ∧ w = e.1.2 then true else st.sentPref r' w }
  | .send e (.subtreeReady r) =>
      e.1.1 = v ∧ v ≠ D.leader (D.clusterOf v) ∧ e.1.2 = D.parent v ∧ st.stopped = false ∧
      st.sentSubReady r = false ∧ subReadyReady D hSymm v st r ∧
      st' = { st with sentSubReady := Function.update st.sentSubReady r true }
  | .send e (.pulse r) =>
      e.1.1 = v ∧ e.1.2 ≠ D.leader (D.clusterOf e.1.2) ∧ D.parent e.1.2 = v ∧ st.stopped = false ∧
      st.sentPulseDown r e.1.2 = false ∧ pulseReady D hSymm v st r ∧
      st' = { st with sentPulseDown := fun r' c => if r' = r ∧ c = e.1.2 then true else st.sentPulseDown r' c }
  | .receive e (.subtreeSafe r) =>
      e.1.2 = v ∧ st' = { st with childSafe := fun r' c => if r' = r ∧ c = e.1.1 then true else st.childSafe r' c }
  | .receive e (.clusterSafe r) =>
      e.1.2 = v ∧ st' = { st with csRecv := if e.1.1 = D.parent v then Function.update st.csRecv r true else st.csRecv }
  | .receive e (.nbClusterSafe r) =>
      e.1.2 = v ∧ st' = { st with prefRecv := fun r' u => if r' = r ∧ u = e.1.1 then true else st.prefRecv r' u }
  | .receive e (.subtreeReady r) =>
      e.1.2 = v ∧ st' = { st with childReady := fun r' c => if r' = r ∧ c = e.1.1 then true else st.childReady r' c }
  | .receive e (.pulse r) =>
      e.1.2 = v ∧ st' = { st with pulseRecv := if e.1.1 = D.parent v then Function.update st.pulseRecv r true else st.pulseRecv }
  | .respond j r =>
      j = v ∧ st.stopped = false ∧ st.goEmitted r = false ∧ pulseReady D hSymm v st r ∧
      st' = { st with goEmitted := Function.update st.goEmitted r true }
  | .internal _ x => x.elim

def process {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) (v : Fin n) : Automaton (Local n) (Act edge) where
  role a := PointToPoint.role (syncTopology edge) (.inl v) a
  initial s := s = initialLocal n
  step := localStep D hSymm v
  initialized := ⟨initialLocal n, rfl⟩
  step_labeled := by
    intro s a t h
    cases a with
    | invoke j r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | stop j => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e pkt => cases pkt <;> (rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, syncTopology])
    | receive e pkt => cases pkt <;> (rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
    | respond j r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control]
    | internal _ x => exact x.elim
  input_enabled := by
    intro s a hRole
    cases a with
    | invoke j r =>
      have hEq : j = v := by by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq; exact ⟨_, rfl, rfl⟩
    | stop j =>
      have hEq : j = v := by by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq; exact ⟨_, rfl, rfl⟩
    | receive e pkt =>
      have hEq : e.1.2 = v := by by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hRole
      subst hEq; cases pkt <;> exact ⟨_, rfl, rfl⟩
    | send _ _ => simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hRole; split_ifs at hRole
    | respond _ _ => simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hRole; split_ifs at hRole
    | internal _ x => exact x.elim

def endpoints {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) :
    PointToPoint.Endpoints (syncTopology edge) (fun _ => Local n) GammaPacket Nat Nat Empty where
  process := process D hSymm
  interface _ _ := rfl

abbrev Config {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  (c : PointToPoint.Component (Fin n) (SyncEdge edge)) →
    PointToPoint.LocalState (fun _ : Fin n => Local n) GammaPacket c

noncomputable def network {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) : Automaton (Config edge) (Act edge) :=
  PointToPoint.network (endpoints D hSymm)

def node {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (v : Fin n) : Local n :=
  s (.inl v)

def transit {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (e : SyncEdge edge) : List GammaPacket :=
  s (.inr e)

/-- Per-node locally controlled task index:
- `.inl (e, pkt)`: send packet `pkt` on outgoing edge `e`
- `.inr r`: emit `respond v r` (`go(v, r)`) -/
abbrev NodeTask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) : Type :=
  ({ e : SyncEdge edge // e.1.1 = v } × Fin 5 × Nat) ⊕ Nat

def pktTag : GammaPacket → Fin 5 × Nat
  | .subtreeSafe r => (0, r)
  | .clusterSafe r => (1, r)
  | .nbClusterSafe r => (2, r)
  | .subtreeReady r => (3, r)
  | .pulse r => (4, r)

def tagPkt : Fin 5 × Nat → GammaPacket
  | (⟨0, _⟩, r) => .subtreeSafe r
  | (⟨1, _⟩, r) => .clusterSafe r
  | (⟨2, _⟩, r) => .nbClusterSafe r
  | (⟨3, _⟩, r) => .subtreeReady r
  | (⟨4, _⟩, r) => .pulse r

lemma pktTag_tagPkt (x : Fin 5 × Nat) : pktTag (tagPkt x) = x := by
  rcases x with ⟨⟨i, hi⟩, r⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

def taskOf {n : Nat} {edge : Fin n → Fin n → Bool} (v : Fin n) :
    Act edge → Option (NodeTask edge v)
  | .send e pkt => if h : e.1.1 = v then some (.inl (⟨e, h⟩, pktTag pkt)) else none
  | .respond j r => if j = v then some (.inr r) else none
  | _ => none

def processTasks {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) (v : Fin n) :
    TaskPartition (process D hSymm v) where
  Task := NodeTask edge v
  member t a := taskOf v a = some t
  nonempty t := by
    rcases t with ⟨e, tag⟩ | r
    · exact ⟨.send e.1 (tagPkt tag), by simp [taskOf, e.2, pktTag_tagPkt]⟩
    · exact ⟨.respond v r, by simp [taskOf]⟩
  covers a := by
    constructor
    · intro hLoc
      cases a with
      | invoke _ _ | stop _ =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | receive _ _ =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | send e pkt =>
        have hSrc : e.1.1 = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hLoc
        exact ⟨.inl (⟨e, hSrc⟩, pktTag pkt), by simp [taskOf, hSrc]⟩
      | respond j r =>
        have hEq : j = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hLoc
        exact ⟨.inr r, by simp [taskOf, hEq]⟩
      | internal _ x => exact x.elim
    · rintro ⟨t, ht⟩
      cases a with
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at ht
      | send e pkt =>
        simp only [taskOf] at ht; split_ifs at ht with hSrc
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, syncTopology, hSrc]
      | respond j r =>
        simp only [taskOf] at ht; split_ifs at ht with hEq
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, hEq]
      | internal _ x => exact x.elim
  disjoint h1 h2 := Option.some.inj (h1.symm.trans h2)

noncomputable def tasks {n k : Nat} {edge : Fin n → Fin n → Bool} (D : ClusterDecomp edge k)
    (hSymm : ∀ u v, edge u v = edge v u) : TaskPartition (network D hSymm) :=
  PointToPoint.tasks (endpoints D hSymm) (processTasks D hSymm)

def NoStops {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Prop :=
  ∀ k j u, r.events.get? k ≠ some (.stop j, u)

def syncSends {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    syncSends r k + match r.events.get? k with
      | some (.send _ _, _) => 1
      | _ => 0

section Proofs

variable {n k : Nat} {edge : Fin n → Fin n → Bool} {D : ClusterDecomp edge k}
variable {hSymm : ∀ u v, edge u v = edge v u} {r : Path (Config edge) (Act edge)}

private lemma step_node_other {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) {v : Fin n}
    (hNot : PointToPoint.role (syncTopology edge) (.inl v) a = .absent) :
    node t v = node s v := by
  have hPart := hStep.2 (.inl v); unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints D hSymm) (.inl v)).role a = .absent := by
    rw [PointToPoint.family_role]; exact hNot
  simp only [hRole, ↓reduceIte] at hPart; exact hPart

private lemma step_node_local {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) {v : Fin n}
    (hAct : PointToPoint.role (syncTopology edge) (.inl v) a ≠ .absent) :
    localStep D hSymm v (node s v) a (node t v) := by
  have hPart := hStep.2 (.inl v); unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints D hSymm) (.inl v)).role a ≠ .absent := by
    rw [PointToPoint.family_role]; exact hAct
  simp only [hRole, ↓reduceIte] at hPart; exact hPart

private lemma step_transit_send_self {s t : Config edge} {e : SyncEdge edge} {pkt : GammaPacket}
    (hStep : (network D hSymm).step s (.send e pkt) t) :
    transit t e = transit s e ++ [pkt] := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_receive_self {s t : Config edge} {e : SyncEdge edge} {pkt : GammaPacket}
    (hStep : (network D hSymm).step s (.receive e pkt) t) :
    transit s e = pkt :: transit t e := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_other {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) {e : SyncEdge edge}
    (hNe : ∀ pkt, a ≠ .send e pkt ∧ a ≠ .receive e pkt) :
    transit t e = transit s e := by
  have hPart := hStep.2 (.inr e)
  have hNone : PointToPoint.port e a = none := by
    cases a with
    | invoke _ _ | respond _ _ | stop _ => rfl
    | internal _ x => exact x.elim
    | send e' pkt => have hne : e' ≠ e := fun h => (hNe pkt).1 (by rw [h]); simp [PointToPoint.port, hne]
    | receive e' pkt => have hne : e' ≠ e := fun h => (hNe pkt).2 (by rw [h]); simp [PointToPoint.port, hne]
  have hAbs : (PointToPoint.fifo e : Automaton (List GammaPacket) (Act edge)).role a = .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, hNone]
  unfold Participates at hPart; simp only [PointToPoint.family, hAbs, ↓reduceIte] at hPart; exact hPart

private lemma selfSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (u : Fin n) (r' : Nat)
    (h : (node s u).selfSafe r' = true) : (node t u).selfSafe r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h)
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | invoke _ r0 =>
      rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

/-- Helper: cluster-level safe predicate: every vertex `w` in cluster `c` has `selfSafe r' = true`. -/
def ClusterAllSafe (D : ClusterDecomp edge k) (s : Config edge) (c : Fin D.numClusters) (r' : Nat) : Prop :=
  ∀ w : Fin n, D.clusterOf w = c → (node s w).selfSafe r' = true

/-- Helper: cluster `c` and all clusters adjacent to `c` have `ClusterAllSafe`. -/
def ClusterAndAdjSafe (D : ClusterDecomp edge k) (s : Config edge) (c : Fin D.numClusters) (r' : Nat) : Prop :=
  ClusterAllSafe D s c r' ∧
  ∀ c' : Fin D.numClusters, (∃ u v : Fin n, D.clusterOf u = c' ∧ D.clusterOf v = c ∧ edge u v = true) →
    ClusterAllSafe D s c' r'

private lemma gamma_safety_inv (run : r.IsExecution (network D hSymm)) (stepIdx : Nat) :
    -- 1. subtreeSafe in transit → all descendants in cluster are selfSafe
    (∀ (e : SyncEdge edge) (r' : Nat), GammaPacket.subtreeSafe r' ∈ transit (r.stateAt stepIdx) e →
      ∀ w, InClusterDesc D e.1.1 w → (node (r.stateAt stepIdx) w).selfSafe r' = true) ∧
    -- 2. childSafe → all descendants of child are selfSafe
    (∀ (v c : Fin n) (r' : Nat), c ≠ D.leader (D.clusterOf c) → D.parent c = v →
      (node (r.stateAt stepIdx) v).childSafe r' c = true →
      ∀ w, InClusterDesc D c w → (node (r.stateAt stepIdx) w).selfSafe r' = true) ∧
    -- 3. clusterSafe in transit on e=(p,c) → ClusterAllSafe for clusterOf p (= clusterOf c)
    (∀ (e : SyncEdge edge) (r' : Nat), GammaPacket.clusterSafe r' ∈ transit (r.stateAt stepIdx) e →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf e.1.1) r') ∧
    -- 4. csRecv at v → ClusterAllSafe for clusterOf v
    (∀ (v : Fin n) (r' : Nat), (node (r.stateAt stepIdx) v).csRecv r' = true →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf v) r') ∧
    -- 5. nbClusterSafe in transit on e → ClusterAllSafe for clusterOf e.1.1
    (∀ (e : SyncEdge edge) (r' : Nat), GammaPacket.nbClusterSafe r' ∈ transit (r.stateAt stepIdx) e →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf e.1.1) r') ∧
    -- 6. prefRecv r' u at v → ClusterAllSafe for clusterOf u
    (∀ (v u : Fin n) (r' : Nat), (node (r.stateAt stepIdx) v).prefRecv r' u = true →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf u) r') ∧
    -- 7. subtreeReady in transit on e → for every descendant w of e.1.1, ClusterAllSafe (clusterOf w) and all incoming prefEdges to w have source cluster safe
    (∀ (e : SyncEdge edge) (r' : Nat), GammaPacket.subtreeReady r' ∈ transit (r.stateAt stepIdx) e →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf e.1.1) r' ∧
      ∀ w, InClusterDesc D e.1.1 w → ∀ e' : SyncEdge edge, e'.1.2 = w → isPrefEdge D hSymm e' = true →
        ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf e'.1.1) r') ∧
    -- 8. childReady r' c at v → same for descendants of c
    (∀ (v c : Fin n) (r' : Nat), c ≠ D.leader (D.clusterOf c) → D.parent c = v →
      (node (r.stateAt stepIdx) v).childReady r' c = true →
      ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf c) r' ∧
      ∀ w, InClusterDesc D c w → ∀ e' : SyncEdge edge, e'.1.2 = w → isPrefEdge D hSymm e' = true →
        ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf e'.1.1) r') ∧
    -- 9. pulse in transit on e → ClusterAndAdjSafe for clusterOf e.1.1
    (∀ (e : SyncEdge edge) (r' : Nat), GammaPacket.pulse r' ∈ transit (r.stateAt stepIdx) e →
      ClusterAndAdjSafe D (r.stateAt stepIdx) (D.clusterOf e.1.1) r') ∧
    -- 10. pulseRecv at v → ClusterAndAdjSafe for clusterOf v
    (∀ (v : Fin n) (r' : Nat), (node (r.stateAt stepIdx) v).pulseRecv r' = true →
      ClusterAndAdjSafe D (r.stateAt stepIdx) (D.clusterOf v) r') := by
  induction stepIdx with
  | zero =>
    have hTr0 : ∀ e, transit (r.stateAt 0) e = [] := fun e => run.1 (.inr e)
    have hN0 : ∀ v, node (r.stateAt 0) v = initialLocal n := fun v => run.1 (.inl v)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e _ hm; rw [hTr0] at hm; cases hm
    · intro v _ _ _ _ h; rw [hN0] at h; cases h
    · intro e _ hm; rw [hTr0] at hm; cases hm
    · intro v _ h; rw [hN0] at h; cases h
    · intro e _ hm; rw [hTr0] at hm; cases hm
    · intro v _ _ h; rw [hN0] at h; cases h
    · intro e _ hm; rw [hTr0] at hm; cases hm
    · intro v _ _ _ _ h; rw [hN0] at h; cases h
    · intro e _ hm; rw [hTr0] at hm; cases hm
    · intro v _ h; rw [hN0] at h; cases h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv
      rw [hPost]
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hCAS : ∀ c r', ClusterAllSafe D (r.stateAt t) c r' → ClusterAllSafe D u c r' :=
        fun c r' h w hw => selfSafe_preserved hStep w r' (h w hw)
      have hCAA : ∀ c r', ClusterAndAdjSafe D (r.stateAt t) c r' → ClusterAndAdjSafe D u c r' :=
        fun c r' h => ⟨hCAS c r' h.1, fun c' hc' => hCAS c' r' (h.2 c' hc')⟩
      have hSubSafeOf : ∀ v r', subSafeReady D v (node (r.stateAt t) v) r' →
          ∀ w, InClusterDesc D v w → (node (r.stateAt t) w).selfSafe r' = true := by
        intro v r' hR w hw
        cases hw with
        | refl => exact hR.1
        | step hc hp hd => exact h2 v _ r' hc hp (hR.2 _ hc hp) w hd
      have hCSOf : ∀ v r', csReady D v (node (r.stateAt t) v) r' →
          ClusterAllSafe D (r.stateAt t) (D.clusterOf v) r' := by
        intro v r' hR
        unfold csReady at hR
        split_ifs at hR with hL
        · intro w hw
          have hDesc : InClusterDesc D v w := by rw [hL, ← hw]; exact inClusterDesc_leader D w
          exact hSubSafeOf v r' hR w hDesc
        · exact h4 v r' hR
      have hSubReadyOf : ∀ v r', subReadyReady D hSymm v (node (r.stateAt t) v) r' →
          ClusterAllSafe D (r.stateAt t) (D.clusterOf v) r' ∧
          ∀ w, InClusterDesc D v w → ∀ e' : SyncEdge edge, e'.1.2 = w → isPrefEdge D hSymm e' = true →
            ClusterAllSafe D (r.stateAt t) (D.clusterOf e'.1.1) r' := by
        intro v r' hR
        refine ⟨hCSOf v r' hR.1, fun w hw e' hTgt hPref => ?_⟩
        cases hw with
        | refl => exact h6 v e'.1.1 r' (hR.2.1 e' hTgt hPref)
        | step hc hp hd => exact (h8 v _ r' hc hp (hR.2.2 _ hc hp)).2 w hd e' hTgt hPref
      have hPulseOf : ∀ v r', pulseReady D hSymm v (node (r.stateAt t) v) r' →
          ClusterAndAdjSafe D (r.stateAt t) (D.clusterOf v) r' := by
        intro v r' hR
        unfold pulseReady at hR
        split_ifs at hR with hL
        · have hSR := hSubReadyOf v r' hR
          refine ⟨hSR.1, fun c' hAdj => ?_⟩
          by_cases hEqC : c' = D.clusterOf v
          · subst hEqC; exact hSR.1
          · obtain ⟨e', _, hPref, hSrcC, hTgtC⟩ := exists_prefEdge_of_adj D hSymm hEqC hAdj
            have hDesc : InClusterDesc D v e'.1.2 := by rw [hL, ← hTgtC]; exact inClusterDesc_leader D e'.1.2
            rw [← hSrcC]; exact hSR.2 e'.1.2 hDesc e' rfl hPref
        · exact h10 v r' hR
      -- Now preserve all 10 components cleanly!
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. subtreeSafe in transit
        intro e r' hm w hw
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm
          exact selfSafe_preserved hStep w r' (h1 e r' hm w hw)
        | receive e' _ =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact selfSafe_preserved hStep w r' (h1 e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm) w hw)
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
            exact selfSafe_preserved hStep w r' (h1 e r' hm w hw)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact selfSafe_preserved hStep w r' (h1 e r' hO w hw)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hR, _⟩
              exact selfSafe_preserved hStep w r' (hSubSafeOf e.1.1 r' hR w hw)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
            exact selfSafe_preserved hStep w r' (h1 e r' hm w hw)
      · -- 2. childSafe
        intro v c r' hc hp hcs w hw
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
            | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
            | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
            | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
          | receive e' pkt =>
            cases pkt with
            | subtreeSafe r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; dsimp only at hcs
              split_ifs at hcs with hM
              · rcases hM with ⟨rfl, rfl⟩
                have hPop := step_transit_receive_self hStep
                exact selfSafe_preserved hStep w r' (h1 e' r' (by rw [hPop]; exact List.mem_cons_self ..) w hw)
              · exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
            | clusterSafe _ | nbClusterSafe _ | subtreeReady _ | pulse _ =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (h2 v c r' hc hp hcs w hw)
      · -- 3. clusterSafe in transit
        intro e r' hm
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm; exact hCAS _ _ (h3 e r' hm)
        | receive e' _ =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact hCAS _ _ (h3 e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm; exact hCAS _ _ (h3 e r' hm)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact hCAS _ _ (h3 e r' hO)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hR, _⟩
              exact hCAS _ _ (hCSOf e.1.1 r' hR)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm; exact hCAS _ _ (h3 e r' hm)
      · -- 4. csRecv
        intro v r' hcs
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hcs; exact hCAS _ _ (h4 v r' hcs)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
            | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
            | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
            | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
          | receive e' pkt =>
            cases pkt with
            | clusterSafe r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; dsimp only at hcs
              split_ifs at hcs with hP
              · by_cases hr : r' = r0
                · subst hr
                  have hPop := step_transit_receive_self hStep
                  have hC := h3 e' r' (by rw [hPop]; exact List.mem_cons_self ..)
                  rw [hP, D.parent_in_cluster v] at hC
                  exact hCAS _ _ hC
                · simp [Function.update_of_ne hr] at hcs; exact hCAS _ _ (h4 v r' hcs)
              · exact hCAS _ _ (h4 v r' hcs)
            | subtreeSafe _ | nbClusterSafe _ | subtreeReady _ | pulse _ =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact hCAS _ _ (h4 v r' hcs)
      · -- 5. nbClusterSafe in transit
        intro e r' hm
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm; exact hCAS _ _ (h5 e r' hm)
        | receive e' _ =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact hCAS _ _ (h5 e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm; exact hCAS _ _ (h5 e r' hm)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact hCAS _ _ (h5 e r' hO)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, hR, _⟩
              exact hCAS _ _ (hCSOf e.1.1 r' hR)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm; exact hCAS _ _ (h5 e r' hm)
      · -- 6. prefRecv
        intro v w r' hpr
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hpr; exact hCAS _ _ (h6 v w r' hpr)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
            | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
            | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
            | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
          | receive e' pkt =>
            cases pkt with
            | nbClusterSafe r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hpr; dsimp only at hpr
              split_ifs at hpr with hM
              · rcases hM with ⟨rfl, rfl⟩
                have hPop := step_transit_receive_self hStep
                exact hCAS _ _ (h5 e' r' (by rw [hPop]; exact List.mem_cons_self ..))
              · exact hCAS _ _ (h6 v w r' hpr)
            | subtreeSafe _ | clusterSafe _ | subtreeReady _ | pulse _ =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hpr; exact hCAS _ _ (h6 v w r' hpr)
      · -- 7. subtreeReady in transit
        intro e r' hm
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm
          exact ⟨hCAS _ _ (h7 e r' hm).1, fun w hw e' ht hp => hCAS _ _ ((h7 e r' hm).2 w hw e' ht hp)⟩
        | receive e' _ =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            have hO := h7 e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm)
            exact ⟨hCAS _ _ hO.1, fun w hw e'' ht hp => hCAS _ _ (hO.2 w hw e'' ht hp)⟩
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
            exact ⟨hCAS _ _ (h7 e r' hm).1, fun w hw e'' ht hp => hCAS _ _ ((h7 e r' hm).2 w hw e'' ht hp)⟩
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact ⟨hCAS _ _ (h7 e r' hO).1, fun w hw e'' ht hp => hCAS _ _ ((h7 e r' hO).2 w hw e'' ht hp)⟩
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hR, _⟩
              have hSR := hSubReadyOf e.1.1 r' hR
              exact ⟨hCAS _ _ hSR.1, fun w hw e'' ht hp => hCAS _ _ (hSR.2 w hw e'' ht hp)⟩
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
            exact ⟨hCAS _ _ (h7 e r' hm).1, fun w hw e'' ht hp => hCAS _ _ ((h7 e r' hm).2 w hw e'' ht hp)⟩
      · -- 8. childReady
        intro v c r' hc hp hcr
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hcr
          exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
            | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
            | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
            | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
          | receive e' pkt =>
            cases pkt with
            | subtreeReady r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcr; dsimp only at hcr
              split_ifs at hcr with hM
              · rcases hM with ⟨rfl, rfl⟩
                have hPop := step_transit_receive_self hStep
                have hO := h7 e' r' (by rw [hPop]; exact List.mem_cons_self ..)
                exact ⟨hCAS _ _ hO.1, fun w hw e'' ht hpr => hCAS _ _ (hO.2 w hw e'' ht hpr)⟩
              · exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e'' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e'' ht hpr)⟩
            | subtreeSafe _ | clusterSafe _ | nbClusterSafe _ | pulse _ =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcr; exact ⟨hCAS _ _ (h8 v c r' hc hp hcr).1, fun w hw e' ht hpr => hCAS _ _ ((h8 v c r' hc hp hcr).2 w hw e' ht hpr)⟩
      · -- 9. pulse in transit
        intro e r' hm
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm; exact hCAA _ _ (h9 e r' hm)
        | receive e' _ =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact hCAA _ _ (h9 e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm; exact hCAA _ _ (h9 e r' hm)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact hCAA _ _ (h9 e r' hO)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hR, _⟩
              exact hCAA _ _ (hPulseOf e.1.1 r' hR)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm; exact hCAA _ _ (h9 e r' hm)
      · -- 10. pulseRecv
        intro v r' hp
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hp; exact hCAA _ _ (h10 v r' hp)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
            | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
            | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
            | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)
          | receive e' pkt =>
            cases pkt with
            | pulse r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; dsimp only at hp
              split_ifs at hp with hP
              · by_cases hr : r' = r0
                · subst hr
                  have hPop := step_transit_receive_self hStep
                  have hC := h9 e' r' (by rw [hPop]; exact List.mem_cons_self ..)
                  rw [hP, D.parent_in_cluster v] at hC
                  exact hCAA _ _ hC
                · simp [Function.update_of_ne hr] at hp; exact hCAA _ _ (h10 v r' hp)
              · exact hCAA _ _ (h10 v r' hp)
            | subtreeSafe _ | clusterSafe _ | nbClusterSafe _ | subtreeReady _ =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact hCAA _ _ (h10 v r' hp)

/-- **§16.4.3 Gamma Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Gamma emits `go(v, r')` (`respond v r'`) at step `stepIdx`, BOTH `v` itself AND every
in-neighbor `w` of `v` (`edge w v = true`) already have `selfSafe r' = true` at step `stepIdx`. -/
theorem gamma_sound (run : r.IsExecution (network D hSymm)) (stepIdx : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? stepIdx = some (.respond v r', u)) :
    (node (r.stateAt stepIdx) v).selfSafe r' = true ∧
    ∀ w : Fin n, edge w v = true → (node (r.stateAt stepIdx) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 stepIdx (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hPR, _⟩
  have hInv := gamma_safety_inv run stepIdx
  have hCAA : ClusterAndAdjSafe D (r.stateAt stepIdx) (D.clusterOf v) r' := by
    unfold pulseReady at hPR
    split_ifs at hPR with hL
    · have hCS : ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf v) r' := by
        have hCR := hPR.1
        unfold csReady at hCR; split_ifs at hCR
        intro x hx
        have hDesc : InClusterDesc D v x := by rw [hL, ← hx]; exact inClusterDesc_leader D x
        cases hDesc with
        | refl => exact hCR.1
        | step hc hp hd => exact hInv.2.1 v _ r' hc hp (hCR.2 _ hc hp) x hd
      refine ⟨hCS, fun c' hAdj => ?_⟩
      by_cases hEqC : c' = D.clusterOf v
      · rw [hEqC]; exact hCS
      · obtain ⟨e', _, hPref, hSrcC, hTgtC⟩ := exists_prefEdge_of_adj D hSymm hEqC hAdj
        have hDesc : InClusterDesc D v e'.1.2 := by rw [hL, ← hTgtC]; exact inClusterDesc_leader D e'.1.2
        rw [← hSrcC]
        cases hDesc with
        | refl => exact hInv.2.2.2.2.2.1 e'.1.2 e'.1.1 r' (hPR.2.1 e' rfl hPref)
        | step hc hp hd => exact (hInv.2.2.2.2.2.2.2.1 v _ r' hc hp (hPR.2.2 _ hc hp)).2 e'.1.2 hd e' rfl hPref
    · exact hInv.2.2.2.2.2.2.2.2.2 v r' hPR
  exact ⟨hCAA.1 v rfl, fun w hE => hCAA.2 (D.clusterOf w) ⟨w, v, rfl, rfl, hE⟩ w rfl⟩

/-- **§16.4.3 Gamma Exact `O(k * n)` Sync Message Bound (`≤ R * ((2 * k + 2) * n)`)**:
across rounds `< R`, Gamma sends at most `4` intra-cluster tree messages per node plus
`1` inter-cluster message per directed preferred edge (`≤ 2 * (k - 1) * n`), totaling at most
`R * ((2 * k + 2) * n)`. -/
theorem gamma_sends_le_rounds_mul_kn (hk : 2 ≤ k) (run : r.IsExecution (network D hSymm))
    (stepIdx R : Nat)
    (hMaxR : ∀ t < stepIdx, ∀ e pkt u, r.events.get? t = some (.send e pkt, u) →
      match pkt with
      | .subtreeSafe r' | .clusterSafe r' | .nbClusterSafe r' | .subtreeReady r' | .pulse r' => r' < R) :
    syncSends r stepIdx ≤ R * ((2 * k + 2) * n) := by
  classical
  let nonL := Finset.univ.filter (fun v : Fin n => v ≠ D.leader (D.clusterOf v))
  let prefE := Finset.univ.filter (fun e : SyncEdge edge => isPrefEdge D hSymm e = true)
  let pot (s : Config edge) : Nat :=
    (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node s v).sentSubSafe r' then 1 else 0) +
    (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node s (D.parent c)).sentCSDown r' c then 1 else 0) +
    (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node s e.1.1).sentPref r' e.1.2 then 1 else 0) +
    (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node s v).sentSubReady r' then 1 else 0) +
    (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node s (D.parent c)).sentPulseDown r' c then 1 else 0)
  have hEq : ∀ t ≤ stepIdx, syncSends r t = pot (r.stateAt t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends, pot]
      have hN0 : ∀ v, node (r.stateAt 0) v = initialLocal n := fun v => run.1 (.inl v)
      simp [hN0, initialLocal]
    | succ t' ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      simp only [syncSends]
      cases hEv : r.events.get? t' with
      | none =>
        have hEqS : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
        rw [hEqS]; simp [ih']
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t' a u hEv; rw [hPost]
        -- Helper: any action that preserves all 5 send flags preserves `pot`:
        have hPres : (∀ v, (node u v).sentSubSafe = (node (r.stateAt t') v).sentSubSafe ∧
            (node u v).sentCSDown = (node (r.stateAt t') v).sentCSDown ∧
            (node u v).sentPref = (node (r.stateAt t') v).sentPref ∧
            (node u v).sentSubReady = (node (r.stateAt t') v).sentSubReady ∧
            (node u v).sentPulseDown = (node (r.stateAt t') v).sentPulseDown) →
            pot u = pot (r.stateAt t') := by
          intro hAll
          have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v r' => congrFun (hAll v).1 r'
          have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v r' c => congrFun (congrFun (hAll v).2.1 r') c
          have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v r' w => congrFun (congrFun (hAll v).2.2.1 r') w
          have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v r' => congrFun (hAll v).2.2.2.1 r'
          have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v r' c => congrFun (congrFun (hAll v).2.2.2.2 r') c
          simp [pot, h1, h2, h3, h4, h5]
        cases a with
        | internal _ x => exact x.elim
        | invoke j r0 =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | stop j =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | respond j r0 =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | receive e' pkt' =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
          simp [ih', hP]
        | send e0 pkt =>
          have hLoc0 := step_node_local hStep (v := e0.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          have hOther : ∀ v, v ≠ e0.1.1 → node u v = node (r.stateAt t') v := fun v hne =>
            step_node_other hStep (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hne])
          cases pkt with
          | subtreeSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeSafe r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, _, _, hF, _, hEq0⟩
            have hMemV : e0.1.1 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node u v).sentSubSafe r' then 1 else 0) =
                (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubSafe r' then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSubSafe r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSubSafe r' then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentSubSafe r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubSafe r0 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentSubSafe r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubSafe r' then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRV : ∀ v ∈ nonL.erase e0.1.1, (∑ r' ∈ Finset.range R, if (node u v).sentSubSafe r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubSafe r' then 1 else 0) := by
                intro v hv; simp [hOther v (Finset.mem_erase.mp hv).1]
              rw [hAtV, Finset.sum_congr rfl hRV]; ring
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, hInc, h2, h3, h4, h5]; ring
          | clusterSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.clusterSafe r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, hParEq, _, hF, _, hEq0⟩
            have hMemC : e0.1.2 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentCSDown r' c then 1 else 0) =
                (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentCSDown r' c then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u (D.parent e0.1.2)).sentCSDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r0 e0.1.2 then 1 else 0) + 1 := by rw [hParEq, hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hParEq, hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRC : ∀ c ∈ nonL.erase e0.1.2, (∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentCSDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentCSDown r' c then 1 else 0) := by
                intro c hc; apply Finset.sum_congr rfl; intro r' _
                by_cases hP : D.parent c = e0.1.1
                · rw [hP, hEq0]; simp [(Finset.mem_erase.mp hc).1]
                · rw [hOther _ hP]
              rw [hAtC, Finset.sum_congr rfl hRC]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, hInc, h3, h4, h5]; ring
          | nbClusterSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.nbClusterSafe r0) u hEv
            rcases hLoc0 with ⟨_, hPref0, _, hF, _, hEq0⟩
            have hMemE : e0 ∈ prefE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPref0⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node u e.1.1).sentPref r' e.1.2 then 1 else 0) =
                (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentPref r' e.1.2 then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemE, ← Finset.add_sum_erase _ _ hMemE]
              have hAtE : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentPref r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentPref r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentPref r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentPref r0 e0.1.2 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentPref r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentPref r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRE : ∀ e ∈ prefE.erase e0, (∑ r' ∈ Finset.range R, if (node u e.1.1).sentPref r' e.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentPref r' e.1.2 then 1 else 0) := by
                intro e he; have hne := (Finset.mem_erase.mp he).1
                apply Finset.sum_congr rfl; intro r' _
                by_cases hS : e.1.1 = e0.1.1
                · have hT : e.1.2 ≠ e0.1.2 := fun h => hne (Subtype.ext (Prod.ext hS h))
                  rw [hS, hEq0]; simp [hT]
                · rw [hOther _ hS]
              rw [hAtE, Finset.sum_congr rfl hRE]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, hInc, h4, h5]; ring
          | subtreeReady r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeReady r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, _, _, hF, _, hEq0⟩
            have hMemV : e0.1.1 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node u v).sentSubReady r' then 1 else 0) =
                (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubReady r' then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSubReady r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSubReady r' then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentSubReady r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubReady r0 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentSubReady r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubReady r' then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRV : ∀ v ∈ nonL.erase e0.1.1, (∑ r' ∈ Finset.range R, if (node u v).sentSubReady r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubReady r' then 1 else 0) := by
                intro v hv; simp [hOther v (Finset.mem_erase.mp hv).1]
              rw [hAtV, Finset.sum_congr rfl hRV]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, h3, hInc, h5]; ring
          | pulse r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.pulse r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, hParEq, _, hF, _, hEq0⟩
            have hMemC : e0.1.2 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentPulseDown r' c then 1 else 0) =
                (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentPulseDown r' c then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u (D.parent e0.1.2)).sentPulseDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r0 e0.1.2 then 1 else 0) + 1 := by rw [hParEq, hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hParEq, hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRC : ∀ c ∈ nonL.erase e0.1.2, (∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentPulseDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentPulseDown r' c then 1 else 0) := by
                intro c hc; apply Finset.sum_congr rfl; intro r' _
                by_cases hP : D.parent c = e0.1.1
                · rw [hP, hEq0]; simp [(Finset.mem_erase.mp hc).1]
                · rw [hOther _ hP]
              rw [hAtC, Finset.sum_congr rfl hRC]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, h3, h4, hInc]; ring
  rw [hEq stepIdx le_rfl]
  have hSumLe : ∀ {α : Type} (S : Finset α) (f : α → Nat → Bool),
      (∑ x ∈ S, ∑ r' ∈ Finset.range R, if f x r' then 1 else 0) ≤ S.card * R := by
    intro α S f
    calc _ ≤ ∑ _x ∈ S, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = S.card * R := by simp
  have hNonLLe : nonL.card ≤ n := by
    calc nonL.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hPrefLe : prefE.card ≤ 2 * (k - 1) * n := prefEdges_card_le D hSymm
  have h1 := hSumLe nonL (fun v r' => (node (r.stateAt stepIdx) v).sentSubSafe r')
  have h2 := hSumLe nonL (fun c r' => (node (r.stateAt stepIdx) (D.parent c)).sentCSDown r' c)
  have h3 := hSumLe prefE (fun e r' => (node (r.stateAt stepIdx) e.1.1).sentPref r' e.1.2)
  have h4 := hSumLe nonL (fun v r' => (node (r.stateAt stepIdx) v).sentSubReady r')
  have h5 := hSumLe nonL (fun c r' => (node (r.stateAt stepIdx) (D.parent c)).sentPulseDown r' c)
  have hK : 4 * nonL.card + prefE.card ≤ (2 * k + 2) * n := by
    have hA : 4 * nonL.card ≤ 4 * n := Nat.mul_le_mul_left 4 hNonLLe
    have hB : 4 * n + 2 * (k - 1) * n = (2 * k + 2) * n := by
      cases k with
      | zero => omega
      | succ k' => simp; ring
    omega
  calc pot (r.stateAt stepIdx)
      ≤ nonL.card * R + nonL.card * R + prefE.card * R + nonL.card * R + nonL.card * R := by dsimp only [pot]; omega
    _ = (4 * nonL.card + prefE.card) * R := by ring
    _ ≤ ((2 * k + 2) * n) * R := Nat.mul_le_mul_right R hK
    _ = R * ((2 * k + 2) * n) := Nat.mul_comm _ _

/-- Wire delivery cap for Synchronizer Gamma. -/
def WireDeliveryCap (r : Path (Config edge) (Act edge)) (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ (e : SyncEdge edge) (j : Nat) (pkt : GammaPacket) (u : Config edge),
    r.events.get? j = some (.send e pkt, u) →
    ∃ j' > j, ∃ v, r.events.get? j' = some (.receive e pkt, v) ∧
      time (j' + 1) ≤ time (j + 1) + wireD

private lemma gamma_running (run : r.IsExecution (network D hSymm)) (noStops : NoStops r)
    (stepIdx : Nat) (v : Fin n) : (node (r.stateAt stepIdx) v).stopped = false := by
  induction stepIdx with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]; have hStep := run.2 t a u hEv
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | stop j => exact (noStops t j u hEv).elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact ih
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih)
        | send _ pkt =>
          cases pkt with
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact ih
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih

private lemma childSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v c : Fin n) (r' : Nat)
    (h : (node s v).childSafe r' c = true) : (node t v).childSafe r' c = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only; split_ifs <;> first | rfl | exact h
      | clusterSafe _ | nbClusterSafe _ | subtreeReady _ | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h

private lemma csRecv_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v : Fin n) (r' : Nat)
    (h : (node s v).csRecv r' = true) : (node t v).csRecv r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | clusterSafe r0 =>
        rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
        split_ifs
        · by_cases hr : r' = r0
          · subst hr; simp
          · simp [Function.update_of_ne hr, h]
        · exact h
      | subtreeSafe _ | nbClusterSafe _ | subtreeReady _ | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h

private lemma prefRecv_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v u : Fin n) (r' : Nat)
    (h : (node s v).prefRecv r' u = true) : (node t v).prefRecv r' u = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | nbClusterSafe _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only; split_ifs <;> first | rfl | exact h
      | subtreeSafe _ | clusterSafe _ | subtreeReady _ | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h

private lemma childReady_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v c : Fin n) (r' : Nat)
    (h : (node s v).childReady r' c = true) : (node t v).childReady r' c = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | subtreeReady _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only; split_ifs <;> first | rfl | exact h
      | subtreeSafe _ | clusterSafe _ | nbClusterSafe _ | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h

private lemma pulseRecv_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v : Fin n) (r' : Nat)
    (h : (node s v).pulseRecv r' = true) : (node t v).pulseRecv r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | pulse r0 =>
        rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
        split_ifs
        · by_cases hr : r' = r0
          · subst hr; simp
          · simp [Function.update_of_ne hr, h]
        · exact h
      | subtreeSafe _ | clusterSafe _ | nbClusterSafe _ | subtreeReady _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h

/-- Generic send-task wait helper for Gamma: if a specific packet `pkt` on `e` is enabled whenever
its sent-flag is `false`, and `flag = true` implies `send e pkt` already occurred, then under
`Admissible` clock with cap `≤ ell`, `send e pkt` occurs by `time k0 + ell`. -/
private lemma wait_send_timed {bound : (tasks D hSymm).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell : ℝ≥0}
    (clock : r.Admissible (tasks D hSymm) bound time)
    (e : SyncEdge edge) (pkt : GammaPacket) (k0 : Nat)
    (flag : Local n → Bool)
    (hWit : ∀ t, flag (node (r.stateAt t) e.1.1) = true → ∃ j < t, ∃ u, r.events.get? j = some (.send e pkt, u))
    (hEn : ∀ t ≥ k0, flag (node (r.stateAt t) e.1.1) = false →
      (tasks D hSymm).Enabled ⟨.inl e.1.1, .inl (⟨e, rfl⟩, pktTag pkt)⟩ (r.stateAt t))
    (hCap : ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, pktTag pkt)⟩ = some b ∧ b.val ≤ ell) :
    ∃ j, ∃ u, r.events.get? j = some (.send e pkt, u) ∧ time (j + 1) ≤ time k0 + ell := by
  cases hF : flag (node (r.stateAt k0) e.1.1) with
  | true =>
    obtain ⟨j, hjLt, u, hEv⟩ := hWit k0 hF
    exact ⟨j, u, hEv, (clock.mono hjLt).trans (le_add_of_nonneg_right zero_le)⟩
  | false =>
    obtain ⟨b, hbEq, hbLe⟩ := hCap
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl e.1.1, .inl (⟨e, rfl⟩, pktTag pkt)⟩ k0 b hbEq (hEn k0 le_rfl hF)
    have hT : time (j + 1) ≤ time k0 + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
    rcases hOr with hMem | hDis
    · change taskOf e.1.1 a = some (.inl (⟨e, rfl⟩, pktTag pkt)) at hMem
      cases a with
      | send eS pktS =>
        simp only [taskOf] at hMem; split_ifs at hMem with hSS
        have hP := Sum.inl.inj (Option.some.inj hMem)
        have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
        have hEqTag : pktTag pktS = pktTag pkt := (Prod.mk.inj hP).2
        have hEqPkt : pktS = pkt := by
          cases pktS <;> cases pkt <;> simp [pktTag] at hEqTag <;> subst hEqTag <;> rfl
        subst hEqE; subst hEqPkt; exact ⟨j, u, hEvJ, hT⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hF1 : flag (node (r.stateAt (j + 1)) e.1.1) with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := hWit (j + 1) hF1
        exact ⟨j0, u0, hEv0, (clock.mono hj0Lt).trans hT⟩
      | false => exact (hDis (hPost ▸ hEn (j + 1) (Nat.le_succ_of_le hge) hF1)).elim

/-- Generic send-task fairness helper for Gamma. -/
private lemma wait_send_fair (fair : r.IsFairExecution (tasks D hSymm))
    (e : SyncEdge edge) (pkt : GammaPacket) (k0 : Nat)
    (flag : Local n → Bool)
    (hWit : ∀ t, flag (node (r.stateAt t) e.1.1) = true → ∃ j < t, ∃ u, r.events.get? j = some (.send e pkt, u))
    (hEn : ∀ t ≥ k0, flag (node (r.stateAt t) e.1.1) = false →
      (tasks D hSymm).Enabled ⟨.inl e.1.1, .inl (⟨e, rfl⟩, pktTag pkt)⟩ (r.stateAt t)) :
    ∃ j, ∃ u, r.events.get? j = some (.send e pkt, u) := by
  rcases fair.2 ⟨.inl e.1.1, .inl (⟨e, rfl⟩, pktTag pkt)⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMem⟩ := hOcc k0
    change taskOf e.1.1 a = some (.inl (⟨e, rfl⟩, pktTag pkt)) at hMem
    cases a with
    | send eS pktS =>
      simp only [taskOf] at hMem; split_ifs at hMem with hSS
      have hP := Sum.inl.inj (Option.some.inj hMem)
      have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
      have hEqTag : pktTag pktS = pktTag pkt := (Prod.mk.inj hP).2
      have hEqPkt : pktS = pkt := by
        cases pktS <;> cases pkt <;> simp [pktTag] at hEqTag <;> subst hEqTag <;> rfl
      subst hEqE; subst hEqPkt; exact ⟨j, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
    | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis k0
    cases hF : flag (node (r.stateAt jD) e.1.1) with
    | true => obtain ⟨j0, _, u0, hEv0⟩ := hWit jD hF; exact ⟨j0, u0, hEv0⟩
    | false => exact (hNotEnD (hEn jD hgeD hF)).elim

private lemma sentSubSafe_wit (run : r.IsExecution (network D hSymm)) (v : Fin n) (hv : v ≠ D.leader (D.clusterOf v))
    (r' t : Nat) (h : (node (r.stateAt t) v).sentSubSafe r' = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.send ⟨(v, D.parent v), D.edge_up v hv⟩ (.subtreeSafe r'), u) := by
  induction t with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | subtreeSafe r0 =>
            rcases hLoc with ⟨hSrc, _, hTgt, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
            by_cases hr : r' = r0
            · subst hr; have hEqE : e' = ⟨(v, D.parent v), D.edge_up v hv⟩ := Subtype.ext (Prod.ext hSrc hTgt)
              rw [hEqE] at hEv; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
            · simp [Function.update_of_ne hr] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma sentCSDown_wit (run : r.IsExecution (network D hSymm)) (c : Fin n) (hc : c ≠ D.leader (D.clusterOf c))
    (r' t : Nat) (h : (node (r.stateAt t) (D.parent c)).sentCSDown r' c = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.send ⟨(D.parent c, c), D.edge_down c hc⟩ (.clusterSafe r'), u) := by
  induction t with
  | zero => have h0 := run.1 (.inl (D.parent c)); change node (r.stateAt 0) (D.parent c) = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl (D.parent c)) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | clusterSafe r0 =>
            rcases hLoc with ⟨hSrc, _, _, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
            split_ifs at h with hM
            · rcases hM with ⟨rfl, hEqC⟩
              have hEqE : e' = ⟨(D.parent c, c), D.edge_down c hc⟩ := Subtype.ext (Prod.ext hSrc hEqC.symm)
              rw [hEqE] at hEv; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
            · obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma sentPref_wit (run : r.IsExecution (network D hSymm)) (e : SyncEdge edge)
    (r' t : Nat) (h : (node (r.stateAt t) e.1.1).sentPref r' e.1.2 = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.send e (.nbClusterSafe r'), u) := by
  induction t with
  | zero => have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl e.1.1) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | nbClusterSafe r0 =>
            rcases hLoc with ⟨hSrc, _, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
            split_ifs at h with hM
            · rcases hM with ⟨rfl, hTgt⟩
              have hEqE : e' = e := Subtype.ext (Prod.ext hSrc hTgt.symm)
              rw [hEqE] at hEv; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
            · obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma sentSubReady_wit (run : r.IsExecution (network D hSymm)) (v : Fin n) (hv : v ≠ D.leader (D.clusterOf v))
    (r' t : Nat) (h : (node (r.stateAt t) v).sentSubReady r' = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.send ⟨(v, D.parent v), D.edge_up v hv⟩ (.subtreeReady r'), u) := by
  induction t with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | subtreeReady r0 =>
            rcases hLoc with ⟨hSrc, _, hTgt, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
            by_cases hr : r' = r0
            · subst hr; have hEqE : e' = ⟨(v, D.parent v), D.edge_up v hv⟩ := Subtype.ext (Prod.ext hSrc hTgt)
              rw [hEqE] at hEv; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
            · simp [Function.update_of_ne hr] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma sentPulseDown_wit (run : r.IsExecution (network D hSymm)) (c : Fin n) (hc : c ≠ D.leader (D.clusterOf c))
    (r' t : Nat) (h : (node (r.stateAt t) (D.parent c)).sentPulseDown r' c = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.send ⟨(D.parent c, c), D.edge_down c hc⟩ (.pulse r'), u) := by
  induction t with
  | zero => have h0 := run.1 (.inl (D.parent c)); change node (r.stateAt 0) (D.parent c) = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl (D.parent c)) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | pulse r0 =>
            rcases hLoc with ⟨hSrc, _, _, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
            split_ifs at h with hM
            · rcases hM with ⟨rfl, hEqC⟩
              have hEqE : e' = ⟨(D.parent c, c), D.edge_down c hc⟩ := Subtype.ext (Prod.ext hSrc hEqC.symm)
              rw [hEqE] at hEv; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
            · obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma goEmitted_wit (run : r.IsExecution (network D hSymm)) (v : Fin n) (r' t : Nat)
    (h : (node (r.stateAt t) v).goEmitted r' = true) :
    ∃ j < t, ∃ u, r.events.get? j = some (.respond v r', u) := by
  induction t with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at h
  | succ t ih =>
    cases hEv : r.events.get? t with
    | none => rw [show r.stateAt (t + 1) = r.stateAt t by simp [Path.stateAt, hEv]] at h; obtain ⟨j, hj, u, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv; rw [hP] at h
      by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hA] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hA
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send _ pkt =>
          cases pkt with
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond j' r0 =>
          rcases hLoc with ⟨hJV, _, _, _, hE⟩; rw [hE] at h; dsimp only at h
          by_cases hr : r' = r0
          · subst hr; subst hJV; exact ⟨t, Nat.lt_succ_self t, u, hEv⟩
          · simp [Function.update_of_ne hr] at h; obtain ⟨j, hj, w, hJ⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma subSafeReady_mono (run : r.IsExecution (network D hSymm)) {k1 k2 : Nat} (h12 : k1 ≤ k2)
    (v : Fin n) (r' : Nat) (h : subSafeReady D v (node (r.stateAt k1) v) r') :
    subSafeReady D v (node (r.stateAt k2) v) r' := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ t _ iht =>
    cases hEv : r.events.get? t with
    | none => simpa [Path.stateAt, hEv] using iht
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      rw [hP]; have hStep := run.2 t a u hEv
      exact ⟨selfSafe_preserved hStep v r' iht.1, fun c hc hp => childSafe_preserved hStep v c r' (iht.2 c hc hp)⟩

private lemma csReady_mono (run : r.IsExecution (network D hSymm)) {k1 k2 : Nat} (h12 : k1 ≤ k2)
    (v : Fin n) (r' : Nat) (h : csReady D v (node (r.stateAt k1) v) r') :
    csReady D v (node (r.stateAt k2) v) r' := by
  unfold csReady at h ⊢; split_ifs at h ⊢
  · exact subSafeReady_mono run h12 v r' h
  · induction k2, h12 using Nat.le_induction with
    | base => exact h
    | succ t _ iht =>
      cases hEv : r.events.get? t with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact csRecv_preserved (run.2 t a u hEv) v r' iht

private lemma subReadyReady_mono (run : r.IsExecution (network D hSymm)) {k1 k2 : Nat} (h12 : k1 ≤ k2)
    (v : Fin n) (r' : Nat) (h : subReadyReady D hSymm v (node (r.stateAt k1) v) r') :
    subReadyReady D hSymm v (node (r.stateAt k2) v) r' := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ t _ iht =>
    cases hEv : r.events.get? t with
    | none => simpa [Path.stateAt, hEv] using iht
    | some ev =>
      rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 t a u hEv
      refine ⟨csReady_mono run (Nat.le_succ t) v r' iht.1, ?_, ?_⟩
      · intro e ht hp; rw [hP]; exact prefRecv_preserved hStep v e.1.1 r' (iht.2.1 e ht hp)
      · intro c hc hp; rw [hP]; exact childReady_preserved hStep v c r' (iht.2.2 c hc hp)

private lemma pulseReady_mono (run : r.IsExecution (network D hSymm)) {k1 k2 : Nat} (h12 : k1 ≤ k2)
    (v : Fin n) (r' : Nat) (h : pulseReady D hSymm v (node (r.stateAt k1) v) r') :
    pulseReady D hSymm v (node (r.stateAt k2) v) r' := by
  unfold pulseReady at h ⊢; split_ifs at h ⊢
  · exact subReadyReady_mono run h12 v r' h
  · induction k2, h12 using Nat.le_induction with
    | base => exact h
    | succ t _ iht =>
      cases hEv : r.events.get? t with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; have hP : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact pulseRecv_preserved (run.2 t a u hEv) v r' iht

private lemma goEmitted_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network D hSymm).step s a t) (v : Fin n) (r' : Nat)
    (h : (node s v).goEmitted r' = true) : (node t v).goEmitted r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h)
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | clusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | nbClusterSafe _ => rcases hLoc with ⟨_, _, _, _, _, hE⟩; rw [hE]; exact h
      | subtreeReady _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | respond _ r0 =>
      rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

private lemma respond_ge_of_not_goEmitted (run : r.IsExecution (network D hSymm))
    {k0 j : Nat} {v : Fin n} {r' : Nat} {u : Config edge}
    (hNot : (node (r.stateAt k0) v).goEmitted r' = false)
    (hEv : r.events.get? j = some (.respond v r', u)) : k0 ≤ j := by
  by_contra hLt
  push Not at hLt
  have hLoc := step_node_local (run.2 j (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, _, hE⟩
  have hAt : (node (r.stateAt (j + 1)) v).goEmitted r' = true := by
    rw [show r.stateAt (j + 1) = u by simp [Path.stateAt, hEv], hE]; simp
  have hMono : ∀ t, j + 1 ≤ t → (node (r.stateAt t) v).goEmitted r' = true := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => exact hAt
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact goEmitted_preserved (run.2 t' aT uT hEvT) v r' iht
  have hT := hMono k0 hLt
  rw [hNot] at hT; cases hT

/-- **§16.4.3 Gamma Weak-Fairness Liveness**: whenever all nodes have `selfSafe r' = true` at step `k0`
and `v` has not yet emitted `go(v, r')`, `v` emits `respond v r'` at some step `j ≥ k0`. -/
theorem gamma_live (fair : r.IsFairExecution (tasks D hSymm)) (noStops : NoStops r)
    (k0 : Nat) (v : Fin n) (r' : Nat)
    (hNotYet : (node (r.stateAt k0) v).goEmitted r' = false)
    (hAll : ∀ w : Fin n, (node (r.stateAt k0) w).selfSafe r' = true) :
    ∃ j ≥ k0, ∃ u, r.events.get? j = some (.respond v r', u) := by
  let H := Nat.log k n
  have hSelfAt : ∀ w t, k0 ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; rw [show r.stateAt (t' + 1) = u by simp [Path.stateAt, hEv]]
        exact selfSafe_preserved (fair.1.2 t' a u hEv) w r' iht
  -- Phase 1: intra-cluster convergecast of `subtreeSafe` up to each cluster leader!
  have hP1 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d → ∃ ku ≥ k0, subSafeReady D u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu; refine ⟨k0, le_rfl, hAll u, fun c hc hp => ?_⟩
      have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc ≥ k0, (node (r.stateAt kc) u).childSafe r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, _, hRC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.subtreeSafe r') kc0 (fun st => st.sentSubSafe r')
          (sentSubSafe_wit fair.1 c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeSafe r')))).mpr ?_
            exact ⟨.send e (.subtreeSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running fair.1 noStops t c, hF, subSafeReady_mono fair.1 ht c r' hRC, rfl⟩⟩)
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by
          rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]
        refine ⟨max k0 (jR + 1), le_max_left _ _, ?_⟩
        have hM : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hM _ (le_max_right _ _)
      classical
      choose kC hkC using hCh
      let kU := max k0 (Finset.univ.sup kC)
      refine ⟨kU, le_max_left _ _, hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
      exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 2a: intra-cluster broadcast of `clusterSafe` down to every node!
  have hP2a : ∀ d, ∀ u : Fin n, D.depth u = d → ∃ ku, csReady D u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, _, hR⟩ := hP1 H u (by omega)
      exact ⟨ku, by unfold csReady; split_ifs; exact hR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.clusterSafe r') kP (fun st => st.sentCSDown r' u)
        (sentCSDown_wit fair.1 u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.clusterSafe r')))).mpr ?_
          exact ⟨.send e (.clusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running fair.1 noStops t (D.parent u), hF, csReady_mono fair.1 ht (D.parent u) r' hRP, rfl⟩⟩)
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.clusterSafe r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      exact ⟨jR + 1, by simp [csReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e]⟩
  -- Phase 2b: every preferred edge delivers `nbClusterSafe`!
  have hP2b : ∀ e : SyncEdge edge, isPrefEdge D hSymm e = true → ∃ ke, (node (r.stateAt ke) e.1.2).prefRecv r' e.1.1 = true := by
    intro e hPref
    obtain ⟨kSrc, hRSrc⟩ := hP2a (D.depth e.1.1) e.1.1 rfl
    obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.nbClusterSafe r') kSrc (fun st => st.sentPref r' e.1.2)
      (sentPref_wit fair.1 e r') (fun t ht hF => by
        let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
        refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt t) (.inl e.1.1) (.inl (⟨e, rfl⟩, pktTag (.nbClusterSafe r')))).mpr ?_
        exact ⟨.send e (.nbClusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, hPref, gamma_running fair.1 noStops t e.1.1, hF, csReady_mono fair.1 ht e.1.1 r' hRSrc, rfl⟩⟩)
    obtain ⟨jR, _, uR, hEvR, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
    have hLocR := step_node_local (fair.1.2 jR (.receive e (.nbClusterSafe r')) uR hEvR)
      (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
    rcases hLocR with ⟨_, hEqR⟩
    exact ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp⟩
  -- Phase 3: intra-cluster convergecast of `subtreeReady` up to each cluster leader!
  have hP3 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d → ∃ ku, subReadyReady D hSymm u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS⟩ := hP2a (D.depth u) u rfl
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke⟩
      choose kIn hkIn using hIn
      let kU := max kCS (Finset.univ.sup kIn)
      refine ⟨kU, csReady_mono fair.1 (le_max_left _ _) u r' hRCS, ?_, fun c hc hp => ?_⟩
      · intro e ht hp
        let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkIn ie
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (fair.1.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans (le_max_right _ _))
      · have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS⟩ := hP2a (D.depth u) u rfl
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke⟩
      choose kIn hkIn using hIn
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc, (node (r.stateAt kc) u).childReady r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, hRC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.subtreeReady r') kc0 (fun st => st.sentSubReady r')
          (sentSubReady_wit fair.1 c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeReady r')))).mpr ?_
            exact ⟨.send e (.subtreeReady r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running fair.1 noStops t c, hF, subReadyReady_mono fair.1 ht c r' hRC, rfl⟩⟩)
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeReady r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        exact ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]⟩
      choose kC hkC using hCh
      let kU := max (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC)
      refine ⟨kU, csReady_mono fair.1 ((le_max_left _ _).trans (le_max_left _ _)) u r' hRCS, ?_, ?_⟩
      · intro e ht hp
        let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkIn ie
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (fair.1.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · intro c hc hp
        let ch : Child := ⟨c, hc, hp⟩
        have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childReady r' c = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkC ch
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childReady_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 4: intra-cluster broadcast of `pulse` + emit `respond v r'`!
  have hP4 : ∀ d, ∀ u : Fin n, D.depth u = d → ∃ ku, pulseReady D hSymm u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, hR⟩ := hP3 H u (by omega)
      exact ⟨ku, by unfold pulseReady; split_ifs; exact hR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.pulse r') kP (fun st => st.sentPulseDown r' u)
        (sentPulseDown_wit fair.1 u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.pulse r')))).mpr ?_
          exact ⟨.send e (.pulse r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running fair.1 noStops t (D.parent u), hF, pulseReady_mono fair.1 ht (D.parent u) r' hRP, rfl⟩⟩)
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      exact ⟨jR + 1, by simp [pulseReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e]⟩
  obtain ⟨kV, hRV⟩ := hP4 (D.depth v) v rfl
  rcases fair.2 ⟨.inl v, .inr r'⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kV
    change taskOf v a = some (.inr r') at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'; have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMemJ); subst hEqR
      exact ⟨j, respond_ge_of_not_goEmitted fair.1 hNotYet hEvJ, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ _ => simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kV
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true =>
      obtain ⟨j, _, u, hEvJ⟩ := goEmitted_wit fair.1 v r' jD hG
      exact ⟨j, respond_ge_of_not_goEmitted fair.1 hNotYet hEvJ, u, hEvJ⟩
    | false =>
      let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
      have hEn : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt jD) :=
        (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt jD) (.inl v) (.inr r')).mpr
          ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
            ⟨rfl, gamma_running fair.1 noStops jD v, hG, pulseReady_mono fair.1 hgeD v r' hRV, rfl⟩⟩
      exact (hNotEnD hEn).elim

/-- **§16.4.3 Gamma Parallel `O(log_k n * (ell + wireD))` Controller Latency**:
whenever all nodes have `selfSafe r' = true` at step `k0` and `v` has not yet emitted `go(v, r')`,
`v` emits `respond v r'` at some step `j ≥ k0` with
`time (j + 1) ≤ time k0 + (4 * Nat.log k n + 2) * ell + (4 * Nat.log k n + 1) * wireD`. -/
theorem gamma_timed {bound : (tasks D hSymm).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network D hSymm)) (noStops : NoStops r)
    (clock : r.Admissible (tasks D hSymm) bound time)
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ (e : SyncEdge edge) (tag : Fin 5 × Nat),
      ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, tag)⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat), ∃ b, bound ⟨.inl v, .inr r'⟩ = some b ∧ b.val ≤ ell)
    (k0 : Nat) (v : Fin n) (r' : Nat)
    (hNotYet : (node (r.stateAt k0) v).goEmitted r' = false)
    (hAll : ∀ w : Fin n, (node (r.stateAt k0) w).selfSafe r' = true) :
    ∃ j ≥ k0, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell +
        ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
  let H := Nat.log k n
  have hSelfAt : ∀ w t, k0 ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; rw [show r.stateAt (t' + 1) = u by simp [Path.stateAt, hEv]]
        exact selfSafe_preserved (run.2 t' a u hEv) w r' iht
  -- Phase 1: `subSafeReady` at `u` by `time k0 + d * (ell + wireD)` for `H - depth u ≤ d`
  have hP1 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d →
      ∃ ku ≥ k0, subSafeReady D u (node (r.stateAt ku) u) r' ∧ time ku ≤ time k0 + (d : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu; refine ⟨k0, le_rfl, ⟨hAll u, fun c hc hp => ?_⟩, by simp⟩
      have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc ≥ k0, (node (r.stateAt kc) u).childSafe r' c.1 = true ∧
          time kc ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, _, hRC, hTC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.subtreeSafe r') kc0 (fun st => st.sentSubSafe r')
          (sentSubSafe_wit run c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeSafe r')))).mpr ?_
            exact ⟨.send e (.subtreeSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running run noStops t c, hF, subSafeReady_mono run ht c r' hRC, rfl⟩⟩)
          (sendCap e (pktTag (.subtreeSafe r')))
        obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.subtreeSafe r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by
          rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]
        have hTR' : time (jR + 1) ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
            _ ≤ (time kc0 + ell) + wireD := add_le_add hTS le_rfl
            _ ≤ (time k0 + (d' : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTC0 le_rfl) le_rfl
            _ = time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
        have hTMax : time (max k0 (jR + 1)) ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          rcases le_total k0 (jR + 1) with h | h
          · rw [max_eq_right h]; exact hTR'
          · rw [max_eq_left h]; exact le_add_of_nonneg_right zero_le
        refine ⟨max k0 (jR + 1), le_max_left _ _, ?_, hTMax⟩
        have hM : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hM _ (le_max_right _ _)
      classical
      choose kC hkC using hCh
      let kU := max k0 (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        rcases le_total k0 (Finset.univ.sup kC) with h | h
        · rw [show kU = Finset.univ.sup kC from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hME]; exact (hkC cM).2.2
        · rw [show kU = k0 from max_eq_left h]; exact le_add_of_nonneg_right zero_le
      refine ⟨kU, le_max_left _ _, ⟨hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩, hkUT⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2.1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
      exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 2a: `csReady` at `u` by `time k0 + (H + D.depth u) * (ell + wireD)`
  have hP2a : ∀ d, ∀ u : Fin n, D.depth u = d →
      ∃ ku, csReady D u (node (r.stateAt ku) u) r' ∧ time ku ≤ time k0 + ((H + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, _, hR, hT⟩ := hP1 H u (by omega)
      exact ⟨ku, by unfold csReady; split_ifs; exact hR, by simpa using hT⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP, hTP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.clusterSafe r') kP (fun st => st.sentCSDown r' u)
        (sentCSDown_wit run u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.clusterSafe r')))).mpr ?_
          exact ⟨.send e (.clusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running run noStops t (D.parent u), hF, csReady_mono run ht (D.parent u) r' hRP, rfl⟩⟩)
        (sendCap e (pktTag (.clusterSafe r')))
      obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.clusterSafe r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.clusterSafe r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      refine ⟨jR + 1, by simp [csReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
        _ ≤ (time kP + ell) + wireD := add_le_add hTS le_rfl
        _ ≤ (time k0 + ((H + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTP le_rfl) le_rfl
        _ = time k0 + ((H + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  have hCSAll : ∀ u : Fin n, ∃ ku, csReady D u (node (r.stateAt ku) u) r' ∧
      time ku ≤ time k0 + ((2 * H : Nat) : ℝ≥0) * (ell + wireD) := by
    intro u; obtain ⟨ku, hR, hT⟩ := hP2a (D.depth u) u rfl
    have hLe : ((H + D.depth u : Nat) : ℝ≥0) ≤ ((2 * H : Nat) : ℝ≥0) := by
      have := D.depth_le_log u; exact_mod_cast (show H + D.depth u ≤ 2 * H by omega)
    exact ⟨ku, hR, hT.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))⟩
  -- Phase 2b: preferred edges deliver `nbClusterSafe` by `time k0 + (2*H + 1) * (ell + wireD)`
  have hP2b : ∀ e : SyncEdge edge, isPrefEdge D hSymm e = true →
      ∃ ke, (node (r.stateAt ke) e.1.2).prefRecv r' e.1.1 = true ∧
        time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
    intro e hPref
    obtain ⟨kSrc, hRSrc, hTSrc⟩ := hCSAll e.1.1
    obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.nbClusterSafe r') kSrc (fun st => st.sentPref r' e.1.2)
      (sentPref_wit run e r') (fun t ht hF => by
        let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
        refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt t) (.inl e.1.1) (.inl (⟨e, rfl⟩, pktTag (.nbClusterSafe r')))).mpr ?_
        exact ⟨.send e (.nbClusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, hPref, gamma_running run noStops t e.1.1, hF, csReady_mono run ht e.1.1 r' hRSrc, rfl⟩⟩)
      (sendCap e (pktTag (.nbClusterSafe r')))
    obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.nbClusterSafe r') uS hEvS
    have hLocR := step_node_local (run.2 jR (.receive e (.nbClusterSafe r')) uR hEvR)
      (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
    rcases hLocR with ⟨_, hEqR⟩
    refine ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp, ?_⟩
    calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
      _ ≤ (time kSrc + ell) + wireD := add_le_add hTS le_rfl
      _ ≤ (time k0 + ((2 * H : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTSrc le_rfl) le_rfl
      _ = time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Phase 3: `subReadyReady` at `u` by `time k0 + (2*H + 1 + d) * (ell + wireD)` for `H - depth u ≤ d`
  have hP3 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d →
      ∃ ku, subReadyReady D hSymm u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k0 + ((2 * H + 1 + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS, hTCS⟩ := hCSAll u
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true ∧
          time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke, hte⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke, hte⟩
      choose kIn hkIn using hIn
      let kU := max kCS (Finset.univ.sup kIn)
      have hkUT : time kU ≤ time k0 + ((2 * H + 1 + 0 : Nat) : ℝ≥0) * (ell + wireD) := by
        have hTCS' : time kCS ≤ time k0 + ((2 * H + 1 + 0 : Nat) : ℝ≥0) * (ell + wireD) := by
          have hLe : ((2 * H : Nat) : ℝ≥0) ≤ ((2 * H + 1 + 0 : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H ≤ 2 * H + 1 + 0 by omega)
          exact hTCS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        rcases le_total kCS (Finset.univ.sup kIn) with h | h
        · rw [show kU = Finset.univ.sup kIn from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset InPref) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
            exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨eM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
            rw [hME]; simpa using (hkIn eM).2
        · rw [show kU = kCS from max_eq_left h]; exact hTCS'
      refine ⟨kU, ⟨csReady_mono run (le_max_left _ _) u r' hRCS, ?_, fun c hc hp => ?_⟩, hkUT⟩
      · intro e ht hp; let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkIn ie).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (run.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans (le_max_right _ _))
      · have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS, hTCS⟩ := hCSAll u
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true ∧
          time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke, hte⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke, hte⟩
      choose kIn hkIn using hIn
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc, (node (r.stateAt kc) u).childReady r' c.1 = true ∧
          time kc ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, hRC, hTC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.subtreeReady r') kc0 (fun st => st.sentSubReady r')
          (sentSubReady_wit run c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeReady r')))).mpr ?_
            exact ⟨.send e (.subtreeReady r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running run noStops t c, hF, subReadyReady_mono run ht c r' hRC, rfl⟩⟩)
          (sendCap e (pktTag (.subtreeReady r')))
        obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.subtreeReady r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeReady r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        refine ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e], ?_⟩
        calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
          _ ≤ (time kc0 + ell) + wireD := add_le_add hTS le_rfl
          _ ≤ (time k0 + ((2 * H + 1 + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTC0 le_rfl) le_rfl
          _ = time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
      choose kC hkC using hCh
      let kU := max (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
        have h1 : time kCS ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          have hLe : ((2 * H : Nat) : ℝ≥0) ≤ ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H ≤ 2 * H + 1 + (d' + 1) by omega)
          exact hTCS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        have h2 : time (Finset.univ.sup kIn) ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          by_cases hEmp : (Finset.univ : Finset InPref) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨eM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
            rw [hME]
            have hLe : ((2 * H + 1 : Nat) : ℝ≥0) ≤ ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H + 1 ≤ 2 * H + 1 + (d' + 1) by omega)
            exact (hkIn eM).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        have h3 : time (Finset.univ.sup kC) ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hME]; exact (hkC cM).2
        rcases le_total (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC) with hA | hA
        · rw [show kU = Finset.univ.sup kC from max_eq_right hA]; exact h3
        · rw [show kU = max kCS (Finset.univ.sup kIn) from max_eq_left hA]
          rcases le_total kCS (Finset.univ.sup kIn) with hB | hB
          · rw [max_eq_right hB]; exact h2
          · rw [max_eq_left hB]; exact h1
      refine ⟨kU, ⟨csReady_mono run ((le_max_left _ _).trans (le_max_left _ _)) u r' hRCS, ?_, ?_⟩, hkUT⟩
      · intro e ht hp; let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkIn ie).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (run.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · intro c hc hp; let ch : Child := ⟨c, hc, hp⟩
        have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childReady r' c = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkC ch).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childReady_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 4: `pulseReady` at `u` by `time k0 + (3*H + 1 + D.depth u) * (ell + wireD)`
  have hP4 : ∀ d, ∀ u : Fin n, D.depth u = d →
      ∃ ku, pulseReady D hSymm u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k0 + ((3 * H + 1 + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, hR, hT⟩ := hP3 H u (by omega)
      refine ⟨ku, by unfold pulseReady; split_ifs; exact hR, ?_⟩
      have hEqN : 3 * H + 1 + 0 = 2 * H + 1 + H := by omega
      rw [hEqN]; exact hT
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP, hTP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.pulse r') kP (fun st => st.sentPulseDown r' u)
        (sentPulseDown_wit run u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.pulse r')))).mpr ?_
          exact ⟨.send e (.pulse r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running run noStops t (D.parent u), hF, pulseReady_mono run ht (D.parent u) r' hRP, rfl⟩⟩)
        (sendCap e (pktTag (.pulse r')))
      obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.pulse r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      refine ⟨jR + 1, by simp [pulseReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
        _ ≤ (time kP + ell) + wireD := add_le_add hTS le_rfl
        _ ≤ (time k0 + ((3 * H + 1 + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTP le_rfl) le_rfl
        _ = time k0 + ((3 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Final step: emit `respond v r'` within `+ ell`!
  obtain ⟨kV, hRV, hTV⟩ := hP4 (D.depth v) v rfl
  have hTV' : time kV ≤ time k0 + ((4 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
    have hLe : ((3 * H + 1 + D.depth v : Nat) : ℝ≥0) ≤ ((4 * H + 1 : Nat) : ℝ≥0) := by
      have := D.depth_le_log v; exact_mod_cast (show 3 * H + 1 + D.depth v ≤ 4 * H + 1 by omega)
    exact hTV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
  have hTargetEq : time k0 + ((4 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) + ell =
      time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell + ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
    dsimp only [H]; push_cast; ring
  cases hG : (node (r.stateAt kV) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_wit run v r' kV hG
    refine ⟨j, respond_ge_of_not_goEmitted run hNotYet hEvJ, u, hEvJ, ?_⟩
    rw [← hTargetEq]; exact (clock.mono hjLt).trans (hTV'.trans (le_add_of_nonneg_right zero_le))
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
    have hEnG : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt kV) :=
      (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
        (r.stateAt kV) (.inl v) (.inr r')).mpr
        ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, gamma_running run noStops kV v, hG, hRV, rfl⟩⟩
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ := clock.wait ⟨.inl v, .inr r'⟩ kV bG hbGEq hEnG
    have hTimeGoal : time (j + 1) ≤ time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell +
        ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
      rw [← hTargetEq]; exact (hTimeJ.trans (add_le_add le_rfl hbGLe)).trans (add_le_add hTV' le_rfl)
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr r') at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'; have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMem); subst hEqR
        exact ⟨j, respond_ge_of_not_goEmitted run hNotYet hEvJ, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_wit run v r' (j + 1) hG1
        exact ⟨j0, respond_ge_of_not_goEmitted run hNotYet hEv0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        have hEn1 : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt (j + 1)) :=
          (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt (j + 1)) (.inl v) (.inr r')).mpr
            ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
              ⟨rfl, gamma_running run noStops (j + 1) v, hG1, pulseReady_mono run (Nat.le_succ_of_le hge) v r' hRV, rfl⟩⟩
        exact (hDis (hPost ▸ hEn1)).elim

end Proofs

end DistributedAlgorithms.Synchronizers.Gamma
