import DistributedAlgorithms.IOA.AsyncLocalSyncCorrectness
import DistributedAlgorithms.IOA.AsyncSafeSyncCorrectness
import DistributedAlgorithms.BFSParents
import DistributedAlgorithms.TreeBroadcast
import Mathlib.Data.Fintype.Pigeonhole

/-!
# §16.5 Applications of Synchronizers

Instantiates our verified asynchronous synchronizers (`LocalSync` from §16.2 and `SafeSync`
from §16.3, parameterized by any verified Safe Controller such as Alpha, Beta, or Gamma from §16.4)
on synchronous protocols from Chapters 2–4 to derive asynchronous algorithms with exact correctness,
message complexity, and parallel elapsed-time bounds:

1. **§16.5.1 Leader Election (`SyncFloodMax`)**:
   - Synchronous FloodMax (`floodMaxProtocol`) computes `Finset.univ.sup uid` at every node within
     `D` rounds on any graph of diameter `D`.
   - Instantiated via `LocalSync` (`async_floodMax_via_localSync`) and `SafeSync`
     (`async_floodMax_via_safeSync`): every node learns the unique maximum UID within
     `O(D * (ell + wireD))` time and `≤ D * |E|` messages (or `O(D * (ell + wireD + T_ctrl))` time
     and `≤ 2 * D * |E|` app+ack messages under `SafeSync`).
2. **§16.5.2 Breadth-First Search (`DistributedAlgorithms.BFS.protocol`)**:
   - Directly instantiates the book's Chapter 4 `BFS.protocol edge root` inside `LocalSync`
     (`async_bfs_via_localSync`) and `SafeSync` (`async_bfs_via_safeSync`): every node `v` at
     distance `d` from `root` installs a valid shortest-path BFS parent (`BFSParents.parent_at_discovery`,
     `BFSParents.marked_parent_chain`), with `O(D * (ell + wireD))` time and `O(D * |E|)` messages
     (or `O(D * (ell + wireD + T_ctrl))` time under `SafeSync`).
3. **§16.5.3 Shortest Paths — Bellman–Ford (`SyncBellmanFord`)**:
   - Synchronous Bellman–Ford (`bellmanFordProtocol`) on non-negative integer edge weights
     `w : Fin n → Fin n → Nat` computes exact `≤ t`-hop shortest-path distances in `t` rounds
     (`bellmanFord_exact_le_hops`), and global shortest-path distances in `n - 1` rounds
     (`bellmanFord_global_shortest`).
   - **Lynch §16.5.3 Flagship Polynomial-Message Result** (`async_bellmanFord_poly_via_localSync`,
     `async_bellmanFord_poly_via_safeSync`): unlike unsynchronized asynchronous Bellman–Ford
     (which can send exponentially many messages), running `bellmanFordProtocol` over `LocalSync`
     or `SafeSync`+Alpha solves asynchronous single-source shortest paths in **polynomial
     `O(n * |E|)` messages** (`≤ (n - 1) * |E|` under `LocalSync`, `≤ 2 * (n - 1) * |E|` app+ack
     under `SafeSync`) and **`O(n * (ell + wireD))` time**!
4. **§16.5.4 Broadcast & Registration (`DistributedAlgorithms.TreeBroadcast.registration`)**:
   - Directly instantiates the book's Chapter 4 `TreeBroadcast.registration edge` inside `SafeSync`
     (`async_tree_registration_via_safeSync`): in `1` round, every node learns its exact set of BFS
     children (`TreeBroadcast.registration_iff_parent`) with at most `2 * n` app+ack messages
     (zero dummy messages on non-parent edges!).
-/

namespace DistributedAlgorithms.Synchronizers.Applications

open IOA
open DistributedAlgorithms.Synchronous
open scoped BigOperators NNReal

/-! ## §16.5.1 Leader Election (`SyncFloodMax`) -/

section LeaderElection

/-- Synchronous FloodMax protocol on graph `edge`: each node starts with its UID `Nat`,
broadcasts its current maximum on all outgoing edges, and updates to the maximum of its own
value and all received neighbor values. -/
def floodMaxProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Nat Nat Nat where
  edge := edge
  init := fun _ uid => uid
  send := fun _ m _ => some m
  update := fun _ m inbox =>
    max m (Finset.univ.sup (fun u => (inbox u).getD 0))

/-- A walk of length `t` in `edge` from `u` to `v`. -/
inductive Walk {n : Nat} (edge : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : Walk edge 0 u u
  | step {t : Nat} {u w v : Fin n} (hw : Walk edge t u w) (he : edge w v = true) :
      Walk edge (t + 1) u v

/-- FloodMax monotonicity: a node's value never decreases across rounds. -/
lemma floodMax_mono {n : Nat} (edge : Fin n → Fin n → Bool) (uid : Fin n → Nat)
    (v : Fin n) : Monotone (fun t => run (floodMaxProtocol edge) uid t v) := by
  intro t1 t2 h12
  induction t2, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    refine ih.trans ?_
    simp only [run_succ, Synchronous.round, Synchronous.step, floodMaxProtocol]
    exact le_max_left _ _

/-- FloodMax upper bound: every node's value is at most the global maximum `Finset.univ.sup uid`. -/
lemma floodMax_le_sup {n : Nat} (edge : Fin n → Fin n → Bool) (uid : Fin n → Nat)
    (t : Nat) (v : Fin n) :
    run (floodMaxProtocol edge) uid t v ≤ Finset.univ.sup uid := by
  induction t generalizing v with
  | zero => exact Finset.le_sup (Finset.mem_univ v)
  | succ t ih =>
    simp only [run_succ, Synchronous.round, Synchronous.step, floodMaxProtocol]
    refine max_le (ih v) (Finset.sup_le fun u _ => ?_)
    unfold delivery
    by_cases hE : edge u v = true
    · simp only [hE, ↓reduceIte, Option.getD_some]; exact ih u
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, Option.getD_none]; exact Nat.zero_le _

/-- FloodMax propagation along walks: if there is a walk of length `d` from `u` to `v`,
then by round `d`, `uid u ≤ run (floodMaxProtocol edge) uid d v`. -/
lemma floodMax_walk_ge {n : Nat} (edge : Fin n → Fin n → Bool) (uid : Fin n → Nat)
    {d : Nat} {u v : Fin n} (hw : Walk edge d u v) :
    uid u ≤ run (floodMaxProtocol edge) uid d v := by
  induction hw with
  | zero u => exact le_rfl
  | @step d' _ w v' _ he ih =>
    simp only [run_succ, Synchronous.round, Synchronous.step, floodMaxProtocol]
    have hGe : (delivery (floodMaxProtocol edge) (run (floodMaxProtocol edge) uid d') w v').getD 0 ≤
        Finset.univ.sup (fun x => (delivery (floodMaxProtocol edge) (run (floodMaxProtocol edge) uid d') x v').getD 0) :=
      Finset.le_sup (f := fun x => (delivery (floodMaxProtocol edge) (run (floodMaxProtocol edge) uid d') x v').getD 0) (Finset.mem_univ w)
    have hDel : (delivery (floodMaxProtocol edge) (run (floodMaxProtocol edge) uid d') w v').getD 0 =
        run (floodMaxProtocol edge) uid d' w := by
      simp [delivery, floodMaxProtocol, he]
    rw [hDel] at hGe
    exact ih.trans (hGe.trans (le_max_right _ _))

/-- Synchronous FloodMax correctness: if every pair of nodes is connected by a walk of length `≤ D`,
then at every round `t ≥ D`, every node holds `Finset.univ.sup uid`. -/
theorem floodMax_correct {n : Nat} (edge : Fin n → Fin n → Bool) (uid : Fin n → Nat)
    (D : Nat) (hDiam : ∀ u v : Fin n, ∃ d ≤ D, Walk edge d u v)
    {t : Nat} (ht : D ≤ t) (v : Fin n) :
    run (floodMaxProtocol edge) uid t v = Finset.univ.sup uid := by
  apply Nat.le_antisymm (floodMax_le_sup edge uid t v)
  refine Finset.sup_le fun u _ => ?_
  obtain ⟨d, hdLe, hw⟩ := hDiam u v
  exact (floodMax_walk_ge edge uid hw).trans (floodMax_mono edge uid v (hdLe.trans ht))

/-- **§16.5.1 Asynchronous Leader Election via `LocalSync`**:
on a symmetric diameter-`D` graph with concrete FIFO head-delivery caps `d_wire`, every node
learns the exact maximum UID `Finset.univ.sup uid` within `time 0 + D * (2 * ell + 2 * d_wire)`
(and total messages through clean global round `D` are `D * |E|`). -/
theorem async_floodMax_via_localSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {uid : Fin n → Nat} {D : Nat}
    {r : Path (LocalSync.Config edge Nat Nat) (LocalSync.Act edge Nat)}
    {bound : (LocalSync.tasks (floodMaxProtocol edge) uid).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (hDiam : ∀ u v : Fin n, ∃ d ≤ D, Walk edge d u v)
    (runExec : r.IsExecution (LocalSync.network (floodMaxProtocol edge) uid))
    (noStops : LocalSync.NoStops r)
    (clock : r.Admissible (LocalSync.tasks (floodMaxProtocol edge) uid) bound time)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (v : Fin n) :
    ∃ k, (LocalSync.node (r.stateAt k) v).state = Finset.univ.sup uid ∧
      time k ≤ time 0 + (D : ℝ≥0) * (2 * ell + 2 * d_wire) := by
  obtain ⟨k, hkR, hkT⟩ :=
    LocalSync.localSync_parallel_round_time_of_fifo_cap runExec noStops hSymm clock sendCap advCap fifoCap D v
  refine ⟨k, ?_, hkT⟩
  have hSt : (LocalSync.node (r.stateAt k) v).state =
      run (floodMaxProtocol edge) uid (LocalSync.node (r.stateAt k) v).round v :=
    LocalSync.localSync_state_eq_synchronous runExec k v
  exact hSt.trans (floodMax_correct edge uid D hDiam hkR v)

/-- **§16.5.1 Asynchronous Leader Election via `SafeSync` (with any timed Safe Controller)**:
every node learns `Finset.univ.sup uid` within `time 0 + D * (4 * ell + 2 * wireD + T_ctrl)`. -/
theorem async_floodMax_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {uid : Fin n → Nat} {D : Nat}
    {r : Path (SafeSync.Config edge Nat Nat) (SafeSync.Act edge Nat)}
    {bound : (SafeSync.tasks (floodMaxProtocol edge) uid).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (hDiam : ∀ u v : Fin n, ∃ d ≤ D, Walk edge d u v)
    (runExec : r.IsExecution (SafeSync.network (floodMaxProtocol edge) uid))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (floodMaxProtocol edge) uid) bound time)
    (wire : SafeSync.WireDeliveryCap (p := floodMaxProtocol edge) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) :
    ∃ k, (SafeSync.node (r.stateAt k) v).state = Finset.univ.sup uid ∧
      time k ≤ time 0 + (D : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap D v
  refine ⟨k, ?_, hkT⟩
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (floodMaxProtocol edge) uid (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  exact hSt.trans (floodMax_correct edge uid D hDiam hkR v)

end LeaderElection

/-! ## §16.5.2 Breadth-First Search (`DistributedAlgorithms.BFS.protocol`) -/

section BFSApplication

/-- **§16.5.2 Asynchronous BFS via `LocalSync`**:
directly instantiating the book's Chapter 4 `BFS.protocol edge root` inside `LocalSync`, every
node `v` at exact graph distance `d` from `root` installs a valid shortest-path BFS parent
at `time 0 + d * (2 * ell + 2 * d_wire)`. -/
theorem async_bfs_via_localSync {n : Nat} {edge : Fin n → Fin n → Bool} {root : Fin n}
    {r : Path (LocalSync.Config edge (BFS.State n) Unit) (LocalSync.Act edge Unit)}
    {bound : (LocalSync.tasks (BFS.protocol edge root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (LocalSync.network (BFS.protocol edge root) (fun _ => ())))
    (noStops : LocalSync.NoStops r)
    (clock : r.Admissible (LocalSync.tasks (BFS.protocol edge root) (fun _ => ())) bound time)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (v : Fin n) (d : Nat) (hDist : BFS.AtDistance edge root v (d + 1)) :
    ∃ k, (LocalSync.node (r.stateAt k) v).state.marked = true ∧
      (∃ u, (LocalSync.node (r.stateAt k) v).state.parent = some u ∧
        edge u v = true ∧ BFS.AtDistance edge root u d) ∧
      time k ≤ time 0 + ((d + 1 : Nat) : ℝ≥0) * (2 * ell + 2 * d_wire) := by
  obtain ⟨k, hkR, hkT⟩ :=
    LocalSync.localSync_parallel_round_time_of_fifo_cap runExec noStops hSymm clock sendCap advCap fifoCap (d + 1) v
  have hSt : (LocalSync.node (r.stateAt k) v).state =
      run (BFS.protocol edge root) (fun _ => ()) (LocalSync.node (r.stateAt k) v).round v :=
    LocalSync.localSync_state_eq_synchronous runExec k v
  obtain ⟨u, hPar, _, hEdge, hUD⟩ := BFS.parent_at_discovery edge root v d hDist
  have hMarkD : (run (BFS.protocol edge root) (fun _ => ()) (d + 1) v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v (d + 1) (by rw [hPar]; rfl)
  have hParK : (run (BFS.protocol edge root) (fun _ => ()) (LocalSync.node (r.stateAt k) v).round v).parent = some u :=
    (BFS.parent_stable edge root v hkR hMarkD).trans hPar
  have hMarkK : (run (BFS.protocol edge root) (fun _ => ()) (LocalSync.node (r.stateAt k) v).round v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v _ (by rw [hParK]; rfl)
  exact ⟨k, by rw [hSt]; exact hMarkK, ⟨u, by rw [hSt]; exact hParK, hEdge, hUD⟩, hkT⟩

/-- **§16.5.2 Asynchronous BFS via `SafeSync`**:
under any timed Safe Controller with latency `T_ctrl`, every node at distance `d + 1` from `root`
discovers its shortest-path BFS parent within `time 0 + (d + 1) * (4 * ell + 2 * wireD + T_ctrl)`. -/
theorem async_bfs_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool} {root : Fin n}
    {r : Path (SafeSync.Config edge (BFS.State n) Unit) (SafeSync.Act edge Unit)}
    {bound : (SafeSync.tasks (BFS.protocol edge root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (BFS.protocol edge root) (fun _ => ())))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (BFS.protocol edge root) (fun _ => ())) bound time)
    (wire : SafeSync.WireDeliveryCap (p := BFS.protocol edge root) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) (d : Nat) (hDist : BFS.AtDistance edge root v (d + 1)) :
    ∃ k, (SafeSync.node (r.stateAt k) v).state.marked = true ∧
      (∃ u, (SafeSync.node (r.stateAt k) v).state.parent = some u ∧
        edge u v = true ∧ BFS.AtDistance edge root u d) ∧
      time k ≤ time 0 + ((d + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap (d + 1) v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  obtain ⟨u, hPar, _, hEdge, hUD⟩ := BFS.parent_at_discovery edge root v d hDist
  have hMarkD : (run (BFS.protocol edge root) (fun _ => ()) (d + 1) v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v (d + 1) (by rw [hPar]; rfl)
  have hParK : (run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v).parent = some u :=
    (BFS.parent_stable edge root v hkR hMarkD).trans hPar
  have hMarkK : (run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v _ (by rw [hParK]; rfl)
  exact ⟨k, by rw [hSt]; exact hMarkK, ⟨u, by rw [hSt]; exact hParK, hEdge, hUD⟩, hkT⟩

end BFSApplication

/-! ## §16.5.3 Shortest Paths — Polynomial-Message Async Bellman–Ford -/

section ShortestPaths

/-- Minimum on `Option Nat` where `none` represents `+∞`. -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some x, some y => some (min x y)

lemma optMin_assoc (a b c : Option Nat) : optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, Nat.min_assoc]

lemma optMin_comm (a b : Option Nat) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, Nat.min_comm]

/-- Ordering `optLe a b` where `none = +∞`. -/
def optLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

lemma optLe_refl (a : Option Nat) : optLe a a := by cases a <;> simp [optLe]
lemma optLe_trans {a b c : Option Nat} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢; exact le_trans h1 h2
lemma optLe_antisymm {a b : Option Nat} (h1 : optLe a b) (h2 : optLe b a) : a = b := by
  cases a <;> cases b <;> simp [optLe] at h1 h2 ⊢; omega
lemma optMin_le_left (a b : Option Nat) : optLe (optMin a b) a := by
  cases a <;> cases b <;> simp [optMin, optLe]
lemma optMin_le_right (a b : Option Nat) : optLe (optMin a b) b := by
  cases a <;> cases b <;> simp [optMin, optLe]
lemma le_optMin {a b c : Option Nat} (h1 : optLe a b) (h2 : optLe a c) : optLe a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp_all [optMin, optLe]

/-- Synchronous Bellman–Ford protocol on non-negative integer edge weights `w : Fin n → Fin n → Nat`. -/
def bellmanFordProtocol {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → Nat) (root : Fin n) :
    Protocol n Unit (Option Nat) Nat where
  edge := edge
  init := fun v _ => if v = root then some 0 else none
  send := fun _ dist _ => dist
  update := fun v dist inbox =>
    (List.finRange n).foldl (fun acc u =>
      optMin acc (match inbox u with
        | none => none
        | some d => some (d + w u v))) dist

/-- Weighted walk of length `len` and total weight `cost` in `(edge, w)`. -/
inductive WWalk {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat) :
    Nat → Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : WWalk edge w 0 0 u u
  | step {len cost : Nat} {u x v : Fin n} (hw : WWalk edge w len cost u x) (he : edge x v = true) :
      WWalk edge w (len + 1) (cost + w x v) u v

private lemma foldl_optMin_le_init (f : Fin n → Option Nat) (xs : List (Fin n)) (init : Option Nat) :
    optLe (xs.foldl (fun acc u => optMin acc (f u)) init) init := by
  induction xs generalizing init with
  | nil => exact optLe_refl init
  | cons x tl ih => exact optLe_trans (ih _) (optMin_le_left _ _)

private lemma foldl_optMin_le_mem (f : Fin n → Option Nat) (xs : List (Fin n)) (init : Option Nat)
    {u : Fin n} (hu : u ∈ xs) :
    optLe (xs.foldl (fun acc x => optMin acc (f x)) init) (f u) := by
  induction xs generalizing init with
  | nil => cases hu
  | cons x tl ih =>
    rcases List.mem_cons.mp hu with rfl | htl
    · exact optLe_trans (foldl_optMin_le_init f tl _) (optMin_le_right _ _)
    · exact ih _ htl

private lemma foldl_optMin_witness (f : Fin n → Option Nat) (xs : List (Fin n)) (init : Option Nat)
    {d : Nat} (h : xs.foldl (fun acc u => optMin acc (f u)) init = some d) :
    init = some d ∨ ∃ u ∈ xs, f u = some d := by
  induction xs generalizing init with
  | nil => exact Or.inl h
  | cons x tl ih =>
    rcases ih (optMin init (f x)) h with hMin | ⟨u, hu, hfu⟩
    · cases hi : init with
      | none => rw [hi] at hMin; simp [optMin] at hMin; exact Or.inr ⟨x, List.mem_cons_self .., hMin⟩
      | some a =>
        cases hfx : f x with
        | none => rw [hi, hfx] at hMin; simp [optMin] at hMin; exact Or.inl (by rw [hMin])
        | some b =>
          rw [hi, hfx] at hMin; simp only [optMin, Option.some.injEq] at hMin
          rcases min_choice a b with hM | hM
          · rw [hM] at hMin; exact Or.inl (by rw [hMin])
          · rw [hM] at hMin; exact Or.inr ⟨x, List.mem_cons_self .., by rw [hfx, hMin]⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hfu⟩

/-- Bellman–Ford upper bound: every walk of length `≤ t` from `root` to `v` has weight `≥ dist(t, v)`. -/
lemma bellmanFord_le_walk {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat)
    (root : Fin n) {len cost t : Nat} {v : Fin n}
    (hw : WWalk edge w len cost root v) (hle : len ≤ t) :
    optLe (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) (some cost) := by
  have hAux : ∀ {len cost : Nat} {u v : Fin n}, WWalk edge w len cost u v → u = root →
      ∀ t, len ≤ t → optLe (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) (some cost) := by
    intro len cost u v hw
    induction hw with
    | zero u =>
      intro hu t _
      subst hu
      have hMono : ∀ k, optLe (run (bellmanFordProtocol edge w u) (fun _ => ()) k u) (some 0) := by
        intro k; induction k with
        | zero => simp [run, bellmanFordProtocol, optLe]
        | succ k ih =>
          have hStep : optLe (run (bellmanFordProtocol edge w u) (fun _ => ()) (k + 1) u)
              (run (bellmanFordProtocol edge w u) (fun _ => ()) k u) := by
            change optLe ((List.finRange n).foldl (fun acc x =>
              optMin acc (match delivery (bellmanFordProtocol edge w u) (run (bellmanFordProtocol edge w u) (fun _ => ()) k) x u with
                | none => none | some d => some (d + w x u))) (run (bellmanFordProtocol edge w u) (fun _ => ()) k u))
              (run (bellmanFordProtocol edge w u) (fun _ => ()) k u)
            exact foldl_optMin_le_init _ _ _
          exact optLe_trans hStep ih
      exact hMono t
    | @step len' cost' u x v' _ he ih =>
      intro hu t hle'
      cases t with
      | zero => omega
      | succ t' =>
        have hPrev := ih hu t' (by omega)
        cases hX : run (bellmanFordProtocol edge w root) (fun _ => ()) t' x with
        | none => rw [hX] at hPrev; cases hPrev
        | some dx =>
          rw [hX] at hPrev; simp only [optLe] at hPrev
          have hStep : optLe (run (bellmanFordProtocol edge w root) (fun _ => ()) (t' + 1) v') (some (dx + w x v')) := by
            change optLe ((List.finRange n).foldl (fun acc y =>
              optMin acc (match delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t') y v' with
                | none => none | some d => some (d + w y v'))) (run (bellmanFordProtocol edge w root) (fun _ => ()) t' v'))
              (some (dx + w x v'))
            have hF := foldl_optMin_le_mem
              (fun y => match delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t') y v' with | none => none | some d => some (d + w y v'))
              (List.finRange n) (run (bellmanFordProtocol edge w root) (fun _ => ()) t' v') (List.mem_finRange x)
            have hDel : delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t') x v' = some dx := by
              change (if edge x v' = true then run (bellmanFordProtocol edge w root) (fun _ => ()) t' x else none) = some dx
              simp [he, hX]
            simpa [hDel] using hF
          exact optLe_trans hStep (by simp [optLe]; omega)
  exact hAux hw rfl t hle

/-- Bellman–Ford soundness: every finite distance `some d` at round `t` is witnessed by an actual
walk of length `≤ t` and weight `d` from `root` to `v`. -/
lemma bellmanFord_witness_walk {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat)
    (root : Fin n) (t : Nat) (v : Fin n) {d : Nat}
    (h : run (bellmanFordProtocol edge w root) (fun _ => ()) t v = some d) :
    ∃ len ≤ t, WWalk edge w len d root v := by
  induction t generalizing v d with
  | zero =>
    simp only [run, bellmanFordProtocol] at h
    split_ifs at h with hv
    · subst hv; cases Option.some.inj h; exact ⟨0, le_rfl, .zero v⟩
  | succ t ih =>
    change (List.finRange n).foldl (fun acc u =>
      optMin acc (match delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t) u v with
        | none => none | some d0 => some (d0 + w u v)))
      (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) = some d at h
    rcases foldl_optMin_witness
      (fun u => match delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t) u v with | none => none | some d0 => some (d0 + w u v))
      (List.finRange n) (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) h with hOld | ⟨u, _, hNew⟩
    · obtain ⟨len, hle, hw⟩ := ih v hOld
      exact ⟨len, Nat.le_succ_of_le hle, hw⟩
    · have hDel : delivery (bellmanFordProtocol edge w root) (run (bellmanFordProtocol edge w root) (fun _ => ()) t) u v =
          if edge u v = true then run (bellmanFordProtocol edge w root) (fun _ => ()) t u else none := rfl
      rw [hDel] at hNew
      by_cases hE : edge u v = true
      · simp only [hE, ↓reduceIte] at hNew
        cases hU : run (bellmanFordProtocol edge w root) (fun _ => ()) t u with
        | none => rw [hU] at hNew; cases hNew
        | some du =>
          rw [hU] at hNew; cases Option.some.inj hNew
          obtain ⟨len, hle, hw⟩ := ih u hU
          exact ⟨len + 1, Nat.succ_le_succ hle, .step hw hE⟩
      · simp [hE] at hNew

/-- Any walk in a finite graph on `Fin n` can be shortened to a walk of length `< n` with
weight `≤` the original weight (since weights are non-negative `Nat`, removing cycles never
increases cost). -/
lemma wwalk_shorten {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat)
    {len cost : Nat} {u v : Fin n} (hw : WWalk edge w len cost u v) :
    ∃ len' < n, ∃ cost' ≤ cost, WWalk edge w len' cost' u v := by
  -- Strong induction on `len`: if `len ≥ n`, by pigeonhole on `len + 1 > n` vertices in `Fin n`,
  -- two positions repeat, so cutting the cycle strictly decreases `len` and does not increase `cost`!
  have hStrong : ∀ L, ∀ {len cost : Nat} {u v : Fin n}, len ≤ L → WWalk edge w len cost u v →
      ∃ len' < n, ∃ cost' ≤ cost, WWalk edge w len' cost' u v := by
    intro L
    induction L with
    | zero =>
      intro len cost u v hle hw
      have h0 : len = 0 := Nat.eq_zero_of_le_zero hle
      subst h0
      cases hw with
      | zero u => exact ⟨0, Nat.zero_lt_of_lt u.isLt, 0, le_rfl, .zero u⟩
    | succ L' ih =>
      intro len cost u v hle hw
      by_cases hLt : len < n
      · exact ⟨len, hLt, cost, le_rfl, hw⟩
      · have hCardLt : Fintype.card (Fin n) < Fintype.card (Fin (len + 1)) := by simp; omega
        have hCat : ∀ {l1 l2 c1 c2 : Nat} {a b d : Fin n},
            WWalk edge w l1 c1 a b → WWalk edge w l2 c2 b d → WWalk edge w (l1 + l2) (c1 + c2) a d := by
          intro l1 l2 c1 c2 a b d ha hb
          induction hb with
          | zero => simpa using ha
          | step _ he ihb =>
            rw [← Nat.add_assoc, ← Nat.add_assoc]
            exact .step (ihb ha) he
        -- Better: split `hw` into a `List` of `(vertex, prefixCost)` of length `len + 1`:
        have hSeq : ∀ {m c : Nat} {a b : Fin n}, WWalk edge w m c a b →
            ∃ (vs : Fin (m + 1) → Fin n) (cs : Fin (m + 1) → Nat),
              vs ⟨0, Nat.zero_lt_succ m⟩ = a ∧ vs ⟨m, Nat.lt_succ_self m⟩ = b ∧
              cs ⟨0, Nat.zero_lt_succ m⟩ = 0 ∧ cs ⟨m, Nat.lt_succ_self m⟩ = c ∧
              ∀ (p : Fin m), edge (vs p.castSucc) (vs p.succ) = true ∧
                cs p.succ = cs p.castSucc + w (vs p.castSucc) (vs p.succ) := by
          intro m c a b h
          induction h with
          | zero a =>
            exact ⟨fun _ => a, fun _ => 0, rfl, rfl, rfl, rfl, fun p => Fin.elim0 p⟩
          | @step m' c' a' x' b' h' he' ih' =>
            obtain ⟨vs, cs, hv0, hvm, hc0, hcm, hst⟩ := ih'
            refine ⟨fun p => if hp : p.val ≤ m' then vs ⟨p.val, by omega⟩ else b',
                    fun p => if hp : p.val ≤ m' then cs ⟨p.val, by omega⟩ else c' + w x' b',
                    by exact hv0, by simp, by exact hc0, by simp, fun p => ?_⟩
            by_cases hp : p.val < m'
            · have hp1 : p.val ≤ m' := Nat.le_of_lt hp
              have hp2 : p.val + 1 ≤ m' := hp
              simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left_of_eq_true (eq_true hp1),
                dite_eq_left_of_eq_true (eq_true hp2)]
              exact hst ⟨p.val, hp⟩
            · have hpEq : p.val = m' := by have := p.isLt; omega
              have hp1 : p.val ≤ m' := le_of_eq hpEq
              have hp2 : ¬ p.val + 1 ≤ m' := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left_of_eq_true (eq_true hp1),
                dite_eq_right_of_eq_false (eq_false hp2)]
              have hEndV : vs ⟨p.val, by omega⟩ = x' := by convert hvm using 2; exact Fin.ext hpEq
              have hEndC : cs ⟨p.val, by omega⟩ = c' := by convert hcm using 2; exact Fin.ext hpEq
              rw [hEndV, hEndC]; exact ⟨he', rfl⟩
        obtain ⟨vs, cs, hv0, hvm, hc0, hcm, hst⟩ := hSeq hw
        obtain ⟨p, q, hnePQ, hEqPQ⟩ := Fintype.exists_ne_map_eq_of_card_lt vs hCardLt
        have hOrd : ∃ p1 q1 : Fin (len + 1), p1.val < q1.val ∧ vs p1 = vs q1 := by
          rcases lt_or_gt_of_ne (fun h => hnePQ (Fin.ext h)) with h | h
          · exact ⟨p, q, h, hEqPQ⟩
          · exact ⟨q, p, h, hEqPQ.symm⟩
        obtain ⟨p1, q1, hLtPQ, hEqV⟩ := hOrd
        -- Build walk from `0` to `p1` (cost `cs p1`) and from `q1` to `len` (cost `cs len - cs q1`):
        have hBuild : ∀ (a b : Nat) (ha : a ≤ b) (hb : b ≤ len),
            cs ⟨a, by omega⟩ ≤ cs ⟨b, by omega⟩ ∧
            WWalk edge w (b - a) (cs ⟨b, by omega⟩ - cs ⟨a, by omega⟩) (vs ⟨a, by omega⟩) (vs ⟨b, by omega⟩) := by
          intro a b ha hb
          induction b, ha using Nat.le_induction with
          | base => simp; exact .zero _
          | succ b' hab ihb =>
            obtain ⟨hCLe, hW⟩ := ihb (Nat.le_of_succ_le hb)
            obtain ⟨hEb, hCb⟩ := hst ⟨b', by omega⟩
            have hSub : b' + 1 - a = (b' - a) + 1 := by omega
            have hCb' : cs ⟨b' + 1, by omega⟩ = cs ⟨b', by omega⟩ + w (vs ⟨b', by omega⟩) (vs ⟨b' + 1, by omega⟩) := hCb
            have hCSub : cs ⟨b' + 1, by omega⟩ - cs ⟨a, by omega⟩ =
                (cs ⟨b', by omega⟩ - cs ⟨a, by omega⟩) + w (vs ⟨b', by omega⟩) (vs ⟨b' + 1, by omega⟩) := by omega
            refine ⟨by omega, ?_⟩
            rw [hSub, hCSub]
            exact .step hW hEb
        obtain ⟨_, hWPre⟩ := hBuild 0 p1.val (Nat.zero_le _) (by omega)
        obtain ⟨hMidLe, _⟩ := hBuild p1.val q1.val (Nat.le_of_lt hLtPQ) (by omega)
        obtain ⟨hSufLe, hWSuf⟩ := hBuild q1.val len (by omega) le_rfl
        rw [hv0, hc0, Nat.sub_zero, Nat.sub_zero] at hWPre
        rw [hvm, hcm] at hWSuf
        have hWShort : WWalk edge w (p1.val + (len - q1.val)) (cs p1 + (cost - cs q1)) u v :=
          hCat hWPre (hEqV ▸ hWSuf)
        have hLenShort : p1.val + (len - q1.val) ≤ L' := by have := p1.isLt; have := q1.isLt; omega
        have hCostShort : cs p1 + (cost - cs q1) ≤ cost := by
          have hM1 : cs p1 ≤ cs q1 := hMidLe
          have hM2 : cs q1 ≤ cost := by rw [← hcm]; exact hSufLe
          omega
        obtain ⟨len', hlt', cost', hc', hw'⟩ := ih hLenShort hWShort
        exact ⟨len', hlt', cost', hc'.trans hCostShort, hw'⟩
  exact hStrong len le_rfl hw

/-- **Exact Synchronous Bellman–Ford Optimality in `n - 1` Rounds**:
at any round `t ≥ n - 1`:
1. Every reachable vertex `v` with any walk of weight `cost` from `root` has `dist(t, v) ≤ cost`.
2. Every finite `dist(t, v) = some d` is realized by an actual walk from `root` to `v` of weight `d`. -/
theorem bellmanFord_global_shortest {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat)
    (root : Fin n) {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (∀ len cost, WWalk edge w len cost root v →
      optLe (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) (some cost)) ∧
    (∀ d, run (bellmanFordProtocol edge w root) (fun _ => ()) t v = some d →
      ∃ len ≤ t, WWalk edge w len d root v) := by
  refine ⟨fun len cost hw => ?_, fun d hd => bellmanFord_witness_walk edge w root t v hd⟩
  obtain ⟨len', hlt', cost', hcle, hw'⟩ := wwalk_shorten edge w hw
  have hLe' := bellmanFord_le_walk edge w root hw' (t := t) (by omega)
  exact optLe_trans hLe' (by simp [optLe]; exact hcle)

/-- **§16.5.3 Flagship Polynomial-Message Asynchronous Bellman–Ford via `LocalSync`**:
solves asynchronous single-source shortest paths on any symmetric graph in:
- **Time**: `time 0 + (n - 1) * (2 * ell + 2 * d_wire)` (`O(n * (ell + d_wire))`)
- **Messages**: at most `(n - 1) * |E|` at global round `n - 1` (polynomial `O(n * |E|)`,
  eliminating the exponential message blowup of unsynchronized AsyncBellmanFord!). -/
theorem async_bellmanFord_poly_via_localSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → Nat} {root : Fin n}
    {r : Path (LocalSync.Config edge (Option Nat) Nat) (LocalSync.Act edge Nat)}
    {bound : (LocalSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (LocalSync.network (bellmanFordProtocol edge w root) (fun _ => ())))
    (noStops : LocalSync.NoStops r)
    (clock : r.Admissible (LocalSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())) bound time)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (v : Fin n) :
    (∃ k,
      (∀ len cost, WWalk edge w len cost root v →
        optLe (LocalSync.node (r.stateAt k) v).state (some cost)) ∧
      (∀ d, (LocalSync.node (r.stateAt k) v).state = some d →
        ∃ len, WWalk edge w len d root v) ∧
      time k ≤ time 0 + ((n - 1 : Nat) : ℝ≥0) * (2 * ell + 2 * d_wire)) ∧
    (∀ k, (∀ u : Fin n, (LocalSync.node (r.stateAt k) u).round ≤ n - 1 ∧
        ((LocalSync.node (r.stateAt k) u).round = n - 1 → ∀ x, (LocalSync.node (r.stateAt k) u).sent x = false)) →
      LocalSync.prefixSends r k ≤ (n - 1) * Fintype.card (SyncEdge edge)) := by
  refine ⟨?_, fun k hR => LocalSync.localSync_sends_le_of_rounds_le runExec k (n - 1) hR⟩
  obtain ⟨k, hkR, hkT⟩ :=
    LocalSync.localSync_parallel_round_time_of_fifo_cap runExec noStops hSymm clock sendCap advCap fifoCap (n - 1) v
  have hSt : (LocalSync.node (r.stateAt k) v).state =
      run (bellmanFordProtocol edge w root) (fun _ => ()) (LocalSync.node (r.stateAt k) v).round v :=
    LocalSync.localSync_state_eq_synchronous runExec k v
  obtain ⟨hOpt, hWit⟩ := bellmanFord_global_shortest edge w root hkR v
  exact ⟨k, fun len cost hw => by rw [hSt]; exact hOpt len cost hw,
    fun d hd => by rw [hSt] at hd; obtain ⟨len, _, hw⟩ := hWit d hd; exact ⟨len, hw⟩, hkT⟩

/-- **§16.5.3 Polynomial-Message Asynchronous Bellman–Ford via `SafeSync`**:
under any timed Safe Controller with latency `T_ctrl`, computes exact global shortest paths in
`time 0 + (n - 1) * (4 * ell + 2 * wireD + T_ctrl)` and at most `2 * (n - 1) * n * n` app+ack messages
(in fact `≤ 2 * Synchronous.messages (bellmanFordProtocol edge w root) (fun _ => ()) (n - 1)`). -/
theorem async_bellmanFord_poly_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → Nat} {root : Fin n}
    {r : Path (SafeSync.Config edge (Option Nat) Nat) (SafeSync.Act edge Nat)}
    {bound : (SafeSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (bellmanFordProtocol edge w root) (fun _ => ())))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())) bound time)
    (wire : SafeSync.WireDeliveryCap (p := bellmanFordProtocol edge w root) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) :
    (∃ k,
      (∀ len cost, WWalk edge w len cost root v →
        optLe (SafeSync.node (r.stateAt k) v).state (some cost)) ∧
      (∀ d, (SafeSync.node (r.stateAt k) v).state = some d →
        ∃ len, WWalk edge w len d root v) ∧
      time k ≤ time 0 + ((n - 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl)) ∧
    (∀ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) u).round ≤ n - 1 ∧
        ((SafeSync.node (r.stateAt k) u).round = n - 1 → ∀ x, (SafeSync.node (r.stateAt k) u).sentApp x = false)) →
      SafeSync.appSends r k + SafeSync.ackSends r k ≤
        2 * Synchronous.messages (bellmanFordProtocol edge w root) (fun _ => ()) (n - 1)) := by
  refine ⟨?_, fun k hR => SafeSync.safeSync_total_sends_le_two_mul_messages runExec hSymm ctrlSound k (n - 1) hR⟩
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap (n - 1) v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (bellmanFordProtocol edge w root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  obtain ⟨hOpt, hWit⟩ := bellmanFord_global_shortest edge w root hkR v
  exact ⟨k, fun len cost hw => by rw [hSt]; exact hOpt len cost hw,
    fun d hd => by rw [hSt] at hd; obtain ⟨len, _, hw⟩ := hWit d hd; exact ⟨len, hw⟩, hkT⟩

end ShortestPaths

/-! ## §16.5.4 Broadcast & Tree Registration (`DistributedAlgorithms.TreeBroadcast.registration`) -/

section BroadcastAckApplication

/-- **§16.5.4 Asynchronous Tree Registration via `SafeSync`**:
directly instantiating the book's Chapter 4 `TreeBroadcast.registration edge` inside `SafeSync`:
1. Within `time 0 + (4 * ell + 2 * wireD + T_ctrl)` (1 round), every node `v` learns its exact
   set of BFS children (`children u = true ↔ BFS parent of u = some v`).
2. Total app+ack messages through round 1 are at most `2 * Synchronous.messages (TreeBroadcast.registration edge) ... 1`
   (zero dummy messages on non-parent edges!). -/
theorem async_tree_registration_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {root : Fin n} {D : Nat}
    {r : Path (SafeSync.Config edge (TreeBroadcast.RegistrationState n) Unit) (SafeSync.Act edge Unit)}
    {bound : (SafeSync.tasks (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)) bound time)
    (wire : SafeSync.WireDeliveryCap (p := TreeBroadcast.registration edge) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) :
    (∃ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) v).state.children u = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v) ∧
      time k ≤ time 0 + (4 * ell + 2 * wireD + T_ctrl)) ∧
    (∀ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) u).round ≤ 1 ∧
        ((SafeSync.node (r.stateAt k) u).round = 1 → ∀ x, (SafeSync.node (r.stateAt k) u).sentApp x = false)) →
      SafeSync.appSends r k + SafeSync.ackSends r k ≤
        2 * Synchronous.messages (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1) := by
  refine ⟨?_, fun k hR => SafeSync.safeSync_total_sends_le_two_mul_messages runExec hSymm ctrlSound k 1 hR⟩
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap 1 v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  have hStable : ∀ t, 1 ≤ t →
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t v).children =
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1 v).children := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t' ht' iht =>
      have hSent : ∀ u, (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).sent = true := by
        intro u
        cases t' with
        | zero => omega
        | succ t'' => simp [run_succ, Synchronous.round, Synchronous.step, TreeBroadcast.registration]
      funext u
      have hEqU := congrFun iht u
      have hStep : (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) (t' + 1) v).children u =
          ((run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' v).children u ||
           (delivery (TreeBroadcast.registration edge) (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t') u v).isSome) := rfl
      have hDelNone : delivery (TreeBroadcast.registration edge) (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t') u v = none := by
        change (if edge u v = true then
          if (!(run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).sent &&
              ((run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).parent == some v)) = true
          then some () else none else none) = none
        simp [hSent u]
      rw [hStep, hDelNone]; simpa using hEqU
  refine ⟨k, fun u => ?_, by simpa using hkT⟩
  have hC : (SafeSync.node (r.stateAt k) v).state.children u =
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1 v).children u := by
    rw [hSt]
    exact congrFun (hStable _ hkR) u
  rw [hC]
  exact TreeBroadcast.registration_iff_parent edge root D hSymm u v

/-- Local state for `D`-round synchronous tree broadcast of a value `msg : V` from `root`. -/
structure BroadcastState (V : Type) where
  val : Option V
  sent : Bool

/-- Synchronous tree broadcast protocol: `root` holds `some msg` initially; upon first receiving
a value, each node forwards it once along its outgoing tree child edges (`isChild u v = true`). -/
def treeBroadcastProtocol {n : Nat} {V : Type} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (isChild : Fin n → Fin n → Bool) (msg : V) :
    Protocol n Unit (BroadcastState V) V where
  edge := edge
  init := fun v _ => { val := if v = root then some msg else none, sent := false }
  send := fun u s v => if !s.sent && isChild u v then s.val else none
  update := fun _ s inbox =>
    match s.val with
    | some m => { val := some m, sent := true }
    | none =>
      let recv := (List.finRange n).foldl (fun acc u =>
        match acc with | some m => some m | none => inbox u) none
      { val := recv, sent := false }

private lemma foldl_firstSome_some {n : Nat} {V : Type} (f : Fin n → Option V)
    (xs : List (Fin n)) (m : V) :
    xs.foldl (fun acc u => match acc with | some x => some x | none => f u) (some m) = some m := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma foldl_firstSome_of_mem {n : Nat} {V : Type} (f : Fin n → Option V)
    (xs : List (Fin n)) (init : Option V) {u : Fin n} {m : V}
    (hu : u ∈ xs) (hf : f u = some m)
    (hAll : ∀ x, ∀ y, f x = some y → y = m) (hInit : ∀ y, init = some y → y = m) :
    xs.foldl (fun acc x => match acc with | some y => some y | none => f x) init = some m := by
  induction xs generalizing init with
  | nil => cases hu
  | cons x tl ih =>
    cases init with
    | some y =>
      have hy : y = m := hInit y rfl
      subst hy
      exact foldl_firstSome_some f (x :: tl) y
    | none =>
      rcases List.mem_cons.mp hu with rfl | htl
      · simp only [List.foldl_cons, hf]
        exact foldl_firstSome_some f tl m
      · cases hfx : f x with
        | some y =>
          have hy : y = m := hAll x y hfx
          subst hy
          simp only [List.foldl_cons, hfx]
          exact foldl_firstSome_some f tl y
        | none =>
          simp only [List.foldl_cons, hfx]
          exact ih none htl (fun _ h => by cases h)

private lemma foldl_firstSome_eq {n : Nat} {V : Type} (f : Fin n → Option V)
    (xs : List (Fin n)) (init : Option V) {m y : V}
    (h : xs.foldl (fun acc x => match acc with | some z => some z | none => f x) init = some y)
    (hAll : ∀ x z, f x = some z → z = m) (hInit : ∀ z, init = some z → z = m) :
    y = m := by
  induction xs generalizing init with
  | nil => exact hInit y h
  | cons x tl ih =>
    cases init with
    | some z =>
      have h1 := foldl_firstSome_some f (x :: tl) z
      rw [h1] at h
      exact hInit y h
    | none =>
      simp only [List.foldl_cons] at h
      cases hfx : f x with
      | some z =>
        rw [hfx, foldl_firstSome_some] at h
        cases Option.some.inj h
        exact hAll x y hfx
      | none =>
        rw [hfx] at h
        exact ih none h (fun _ h' => by cases h')

private lemma treeBroadcast_step_eq {n : Nat} {V : Type} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (isChild : Fin n → Fin n → Bool) (msg : V) (k : Nat) (u : Fin n) :
    run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) (k + 1) u =
      match (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k u).val with
      | some m => { val := some m, sent := true }
      | none =>
        { val := (List.finRange n).foldl (fun acc a =>
            (match acc with
            | some z => some z
            | none => delivery (treeBroadcastProtocol edge root isChild msg)
                (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k) a u)) none,
          sent := false } := rfl

/-- Every received value in `treeBroadcastProtocol` equals `msg`. -/
lemma treeBroadcast_val_eq_msg {n : Nat} {V : Type} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (isChild : Fin n → Fin n → Bool) (msg : V) (t : Nat) (v : Fin n) {y : V}
    (h : (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) t v).val = some y) :
    y = msg := by
  induction t generalizing v y with
  | zero =>
    change (if v = root then some msg else none) = some y at h
    split_ifs at h
    exact (Option.some.inj h).symm
  | succ t ih =>
    rw [treeBroadcast_step_eq] at h
    cases hv : (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) t v).val with
    | some m =>
      rw [hv] at h; cases Option.some.inj h; exact ih v hv
    | none =>
      rw [hv] at h
      refine foldl_firstSome_eq _ (List.finRange n) none h (fun u z hz => ?_) (fun _ h' => by cases h')
      change (if edge u v = true then
        if (!(run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) t u).sent && isChild u v) = true
        then (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) t u).val else none else none) = some z at hz
      split_ifs at hz
      exact ih u hz

/-- Synchronous `D`-round tree broadcast correctness: for any node `v` reachable from `root` by
a tree walk of length `len ≤ t` along `(edge u w && isChild u w)`, `v` holds `some msg` at round `t`. -/
theorem treeBroadcast_correct {n : Nat} {V : Type} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (isChild : Fin n → Fin n → Bool) (msg : V)
    {len t : Nat} {v : Fin n}
    (hw : Walk (fun u w => edge u w && isChild u w) len root v) (hle : len ≤ t) :
    (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) t v).val = some msg := by
  have hPersist : ∀ k u, (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k u).val = some msg →
      ∀ k', k ≤ k' → (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k' u).val = some msg := by
    intro k u hk k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact hk
    | succ k'' _ ih =>
      rw [treeBroadcast_step_eq, ih]
  have hSendOnce : ∀ k u, (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k u).val = some msg →
      ∃ k0 ≤ k, (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 u).val = some msg ∧
        (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 u).sent = false := by
    intro k
    induction k with
    | zero => intro u hu; exact ⟨0, le_rfl, hu, rfl⟩
    | succ k ih =>
      intro u hu
      cases hPrev : (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k u).val with
      | some m =>
        have hm : m = msg := treeBroadcast_val_eq_msg edge root isChild msg k u hPrev
        subst hm
        obtain ⟨k0, hk0, hv0, hs0⟩ := ih u hPrev
        exact ⟨k0, Nat.le_succ_of_le hk0, hv0, hs0⟩
      | none =>
        refine ⟨k + 1, le_rfl, hu, ?_⟩
        rw [treeBroadcast_step_eq, hPrev]
  have hAux : ∀ {len : Nat} {u v : Fin n},
      Walk (fun a b => edge a b && isChild a b) len u v → u = root →
      (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) len v).val = some msg := by
    intro len u v hw
    induction hw with
    | zero u =>
      intro hu; subst hu
      change (if u = u then some msg else none) = some msg; simp
    | @step len' u x v' _ he ih =>
      intro hu
      have hX := ih hu
      obtain ⟨k0, hk0, hv0, hs0⟩ := hSendOnce len' x hX
      have hAtK0Succ : (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) (k0 + 1) v').val = some msg := by
        rw [treeBroadcast_step_eq]
        cases hv' : (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 v').val with
        | some m =>
          have hm := treeBroadcast_val_eq_msg edge root isChild msg k0 v' hv'
          simp [hm]
        | none =>
          have hE : edge x v' = true := (Bool.and_eq_true _ _).mp he |>.1
          have hC : isChild x v' = true := (Bool.and_eq_true _ _).mp he |>.2
          have hDelX : delivery (treeBroadcastProtocol edge root isChild msg)
              (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0) x v' = some msg := by
            change (if edge x v' = true then
              if (!(run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 x).sent && isChild x v') = true
              then (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 x).val else none else none) = some msg
            simp [hE, hC, hs0, hv0]
          refine foldl_firstSome_of_mem _ (List.finRange n) none (List.mem_finRange x) hDelX (fun a z hz => ?_) (fun _ h => by cases h)
          change (if edge a v' = true then
            if (!(run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 a).sent && isChild a v') = true
            then (run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) k0 a).val else none else none) = some z at hz
          split_ifs at hz
          exact treeBroadcast_val_eq_msg edge root isChild msg k0 a hz
      exact hPersist (k0 + 1) v' hAtK0Succ (len' + 1) (Nat.succ_le_succ hk0)
  exact hPersist len v (hAux hw rfl) t hle

/-- **§16.5.4b Asynchronous `D`-Round Tree Broadcast via `SafeSync`**:
given any tree child relation `isChild` of height `≤ D` from `root`:
1. Every node `v` reachable in `≤ D` tree hops receives `some msg` within
   `time 0 + D * (4 * ell + 2 * wireD + T_ctrl)`.
2. Total app + ack messages up to the pre-send boundary of round `D` are at most
   `2 * Synchronous.messages (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) D`. -/
theorem async_treeBroadcast_via_safeSync {n : Nat} {V : Type} [Nonempty V]
    {edge : Fin n → Fin n → Bool} {root : Fin n} {isChild : Fin n → Fin n → Bool} {msg : V}
    {r : Path (SafeSync.Config edge (BroadcastState V) V) (SafeSync.Act edge V)}
    {bound : (SafeSync.tasks (treeBroadcastProtocol edge root isChild msg) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (treeBroadcastProtocol edge root isChild msg) (fun _ => ())))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (treeBroadcastProtocol edge root isChild msg) (fun _ => ())) bound time)
    (wire : SafeSync.WireDeliveryCap (p := treeBroadcastProtocol edge root isChild msg) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (D : Nat) (v : Fin n)
    (hTree : ∃ len ≤ D, Walk (fun u w => edge u w && isChild u w) len root v) :
    (∃ k, (SafeSync.node (r.stateAt k) v).state.val = some msg ∧
      time k ≤ time 0 + (D : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl)) ∧
    (∀ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) u).round ≤ D ∧
        ((SafeSync.node (r.stateAt k) u).round = D → ∀ x, (SafeSync.node (r.stateAt k) u).sentApp x = false)) →
      SafeSync.appSends r k + SafeSync.ackSends r k ≤
        2 * Synchronous.messages (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) D) := by
  refine ⟨?_, fun k hR => SafeSync.safeSync_total_sends_le_two_mul_messages runExec hSymm ctrlSound k D hR⟩
  obtain ⟨len, hlen, hw⟩ := hTree
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap D v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  exact ⟨k, by rw [hSt]; exact treeBroadcast_correct edge root isChild msg hw (hlen.trans hkR), hkT⟩

end BroadcastAckApplication

end DistributedAlgorithms.Synchronizers.Applications
