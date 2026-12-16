import DistributedAlgorithms.SyncMSTRejection
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Synchronous Optimized MST and Leader Election for Arbitrary Weights

This module extends the synchronous probe-based optimized MST execution
(`DistributedAlgorithms.SyncMSTRejection.probeRun`) to arbitrary (possibly tied)
edge weights in any linearly ordered cancellative commutative additive monoid `W`,
and derives unique leader election directly from the converged rooted spanning tree.

Each incident edge weight `w s(u, v)` is locally lifted to the lexicographic key
`(w s(u, v), (min (uid u) (uid v), max (uid u) (uid v))) : W ×ₗ (Nat ×ₗ Nat)`
using `Sym2.lift` on the symmetric sorted UID pair. Injectivity of `uid` yields
injectivity of the lifted weights without imposing distinctness on `w`; an
`AddMonoidHom` projection of edge-weight sums shows that any MST for the lifted
weights is an MST for the original weights `w`. After local halting (`done = true`),
each vertex outputs `some true` iff its parent is `none` and `some false` otherwise
(`none` while pending), electing the unique final root determined by the algorithm.
-/

namespace DistributedAlgorithms.SyncMSTElection

open DistributedAlgorithms.SyncMSTMinimum
open DistributedAlgorithms.SyncMSTJoin
open DistributedAlgorithms.SyncMSTIteration
open DistributedAlgorithms.SyncMSTTermination
open DistributedAlgorithms.SyncMSTRejection

section WeightLifting

/-- Symmetric sorted endpoint UID pair `(min (uid u) (uid v), max (uid u) (uid v))`
in lexicographic order on `Nat ×ₗ Nat`. -/
def sortedUidPair {n : Nat} (uid : Fin n → Nat) (u v : Fin n) : Nat ×ₗ Nat :=
  toLex (min (uid u) (uid v), max (uid u) (uid v))

/-- Explicit reversal invariance of the symmetric sorted UID pair. -/
theorem sortedUidPair_comm {n : Nat} (uid : Fin n → Nat) (u v : Fin n) :
    sortedUidPair uid u v = sortedUidPair uid v u := by
  unfold sortedUidPair
  rw [min_comm, max_comm]

/-- Undirected edge tie-breaker built via `Sym2.lift` on the symmetric sorted UID pair. -/
def edgeUidKey {n : Nat} (uid : Fin n → Nat) : Sym2 (Fin n) → Nat ×ₗ Nat :=
  Sym2.lift ⟨sortedUidPair uid, sortedUidPair_comm uid⟩

@[simp]
theorem edgeUidKey_mk {n : Nat} (uid : Fin n → Nat) (u v : Fin n) :
    edgeUidKey uid s(u, v) = sortedUidPair uid u v :=
  rfl

/-- Locally computable lexicographic key constructed solely from an incident original
edge weight `wt` and the two endpoint natural UIDs `uidU`, `uidV`. -/
def localKey {W : Type} (wt : W) (uidU uidV : Nat) : W ×ₗ (Nat ×ₗ Nat) :=
  toLex (wt, toLex (min uidU uidV, max uidU uidV))

/-- Explicit reversal invariance of `localKey` under swapping the two endpoint UIDs. -/
theorem localKey_swap {W : Type} (wt : W) (uidU uidV : Nat) :
    localKey wt uidU uidV = localKey wt uidV uidU := by
  unfold localKey
  rw [min_comm, max_comm]

/-- Lift an arbitrary edge-weight function `w : Sym2 (Fin n) → W` into
`W ×ₗ (Nat ×ₗ Nat)` with original weight first and `edgeUidKey uid` second. -/
def liftedWeight {n : Nat} {W : Type} (w : Sym2 (Fin n) → W) (uid : Fin n → Nat)
    (e : Sym2 (Fin n)) : W ×ₗ (Nat ×ₗ Nat) :=
  toLex (w e, edgeUidKey uid e)

/-- On any edge `s(u, v)`, `liftedWeight` is definitionally the locally computable key
from `w s(u, v)`, `uid u`, and `uid v`. -/
@[simp]
theorem liftedWeight_mk {n : Nat} {W : Type} (w : Sym2 (Fin n) → W) (uid : Fin n → Nat)
    (u v : Fin n) :
    liftedWeight w uid s(u, v) = localKey (w s(u, v)) (uid u) (uid v) :=
  rfl

/-- Equal sorted pairs `(min, max)` of natural numbers determine the unordered pair up to swap. -/
private theorem eq_or_eq_swap_of_min_max_eq {a b c d : Nat}
    (hmin : min a b = min c d) (hmax : max a b = max c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [min_eq_left hab, min_eq_left hcd] at hmin
    rw [max_eq_right hab, max_eq_right hcd] at hmax
    exact Or.inl ⟨hmin, hmax⟩
  · rw [min_eq_left hab, min_eq_right hdc] at hmin
    rw [max_eq_right hab, max_eq_left hdc] at hmax
    exact Or.inr ⟨hmin, hmax⟩
  · rw [min_eq_right hba, min_eq_left hcd] at hmin
    rw [max_eq_left hba, max_eq_right hcd] at hmax
    exact Or.inr ⟨hmax, hmin⟩
  · rw [min_eq_right hba, min_eq_right hdc] at hmin
    rw [max_eq_left hba, max_eq_left hdc] at hmax
    exact Or.inl ⟨hmax, hmin⟩

/-- Injectivity of `uid` implies injectivity of `edgeUidKey uid` on `Sym2 (Fin n)`. -/
theorem edgeUidKey_injective {n : Nat} {uid : Fin n → Nat}
    (huid : Function.Injective uid) :
    Function.Injective (edgeUidKey uid) := by
  intro e₁ e₂
  refine Sym2.inductionOn₂ e₁ e₂ ?_
  intro a b c d h
  have hpair : (min (uid a) (uid b), max (uid a) (uid b)) =
      (min (uid c) (uid d), max (uid c) (uid d)) :=
    congrArg ofLex h
  have hmin : min (uid a) (uid b) = min (uid c) (uid d) := congrArg Prod.fst hpair
  have hmax : max (uid a) (uid b) = max (uid c) (uid d) := congrArg Prod.snd hpair
  rcases eq_or_eq_swap_of_min_max_eq hmin hmax with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · rw [huid hac, huid hbd]
  · rw [huid had, huid hbc, Sym2.eq_swap]

/-- Injectivity of `uid` implies injectivity of the entire lexicographic lifted key
on `Sym2 (Fin n)`, even when original edge weights `w` have arbitrary ties. -/
theorem liftedWeight_injective {n : Nat} {W : Type}
    (w : Sym2 (Fin n) → W) {uid : Fin n → Nat}
    (huid : Function.Injective uid) :
    Function.Injective (liftedWeight w uid) := by
  intro e₁ e₂ h
  have hkey : edgeUidKey uid e₁ = edgeUidKey uid e₂ :=
    congrArg (fun x => (ofLex x).2) h
  exact edgeUidKey_injective huid hkey

/-- In particular, `liftedWeight w uid` is injective on `G.edgeSet`. -/
theorem liftedWeight_injOn {n : Nat} {W : Type} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → W) {uid : Fin n → Nat}
    (huid : Function.Injective uid) :
    Set.InjOn (liftedWeight w uid) G.edgeSet :=
  fun _ _ _ _ h => liftedWeight_injective w huid h

/-- Additive monoid homomorphism projecting lexicographic keys back to original weights `W`. -/
def weightProj (W : Type) [AddCommMonoid W] : (W ×ₗ (Nat ×ₗ Nat)) →+ W where
  toFun x := (ofLex x).1
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem weightProj_liftedWeight {n : Nat} {W : Type} [AddCommMonoid W]
    (w : Sym2 (Fin n) → W) (uid : Fin n → Nat) (e : Sym2 (Fin n)) :
    weightProj W (liftedWeight w uid e) = w e :=
  rfl

/-- Projection to the first coordinate is monotone with respect to lexicographic order. -/
theorem weightProj_mono {W : Type} [Preorder W] [AddCommMonoid W]
    {x y : W ×ₗ (Nat ×ₗ Nat)} (h : x ≤ y) :
    weightProj W x ≤ weightProj W y :=
  (Prod.Lex.le_iff.1 h).elim le_of_lt (fun h' => le_of_eq h'.1)

/-- The `AddMonoidHom` projection maps the total lifted weight of any spanning subgraph `T`
to its total original weight in `W`. -/
theorem weightProj_weight {n : Nat} {W : Type} [AddCommMonoid W]
    (w : Sym2 (Fin n) → W) (uid : Fin n → Nat) (T : SimpleGraph (Fin n)) :
    weightProj W (GHS.weight (liftedWeight w uid) T) = GHS.weight w T := by
  classical
  rw [GHS.weight_eq_sum, GHS.weight_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun e _ => weightProj_liftedWeight w uid e

/-- Any minimum spanning tree for the lexicographically lifted weights is a minimum
spanning tree for the original (possibly tied) edge weights `w`. -/
theorem isMinimumTree_of_lifted {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W]
    {G T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (hMST : GHS.IsMinimumTree G (liftedWeight w uid) T) :
    GHS.IsMinimumTree G w T := by
  refine ⟨hMST.1, fun U hU => ?_⟩
  rw [← weightProj_weight w uid T, ← weightProj_weight w uid U]
  exact weightProj_mono (hMST.2 U hU)

end WeightLifting

section LocalElection

/-- Local leader-election output at vertex `v` from `cfg.done` and `cfg.forest.parent`:
- `none` while pending (`cfg.done v = false`),
- `some true` once halted at the root (`cfg.forest.parent v = none`),
- `some false` once halted at a nonroot (`cfg.forest.parent v = some _`). -/
def localElectionOutput {n : Nat} (cfg : LocalConfig n) (v : Fin n) : Option Bool :=
  if cfg.done v then
    match cfg.forest.parent v with
    | none => some true
    | some _ => some false
  else
    none

theorem localElectionOutput_eq_none_iff {n : Nat} (cfg : LocalConfig n) (v : Fin n) :
    localElectionOutput cfg v = none ↔ cfg.done v = false := by
  unfold localElectionOutput
  cases hd : cfg.done v <;> cases hp : cfg.forest.parent v <;> simp

theorem localElectionOutput_eq_some_true_iff {n : Nat} (cfg : LocalConfig n) (v : Fin n) :
    localElectionOutput cfg v = some true ↔
      cfg.done v = true ∧ cfg.forest.parent v = none := by
  unfold localElectionOutput
  cases hd : cfg.done v <;> cases hp : cfg.forest.parent v <;> simp

theorem localElectionOutput_eq_some_false_iff {n : Nat} (cfg : LocalConfig n) (v : Fin n) :
    localElectionOutput cfg v = some false ↔
      cfg.done v = true ∧ cfg.forest.parent v ≠ none := by
  unfold localElectionOutput
  cases hd : cfg.done v <;> cases hp : cfg.forest.parent v <;> simp

/-- Every valid terminal forest on a nonempty roster has a unique root, equal to the
common stable fragment label. -/
theorem unique_root_of_valid_terminal {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} [Nonempty (Fin n)]
    (hF : ValidForest G D F) (hTerm : IsTerminal F) :
    ∃ r : Fin n,
      (∀ v : Fin n, F.label v = r) ∧
      F.parent r = none ∧
      (∀ v : Fin n, F.parent v = none ↔ v = r) := by
  obtain ⟨v₀⟩ := ‹Nonempty (Fin n)›
  refine ⟨F.label v₀, fun v => hTerm v v₀, ?_, ?_⟩
  · exact (hF.root_iff (F.label v₀)).2 (hTerm (F.label v₀) v₀)
  · intro v
    constructor
    · intro hv
      rw [← (hF.root_iff v).1 hv]
      exact hTerm v v₀
    · rintro rfl
      exact (hF.root_iff (F.label v₀)).2 (hTerm (F.label v₀) v₀)

/-- Once every vertex is `done` in a valid terminal forest on a nonempty roster,
there is a unique elected leader (`some true`)—namely the final root / common stable
label—and every other vertex outputs nonleader (`some false`). -/
theorem localElectionOutput_unique_of_valid_terminal {n : Nat}
    {G : SimpleGraph (Fin n)} {D : Nat} {cfg : LocalConfig n} [Nonempty (Fin n)]
    (hDone : ∀ v : Fin n, cfg.done v = true)
    (hF : ValidForest G D cfg.forest)
    (hTerm : IsTerminal cfg.forest) :
    ∃ r : Fin n,
      (∀ v : Fin n, cfg.forest.label v = r) ∧
      localElectionOutput cfg r = some true ∧
      (∀ v : Fin n, v ≠ r → localElectionOutput cfg v = some false) ∧
      (∀ v : Fin n, localElectionOutput cfg v = some true ↔ v = r) := by
  obtain ⟨r, hlabel, hroot, hiff⟩ := unique_root_of_valid_terminal hF hTerm
  refine ⟨r, hlabel, ?_, ?_, ?_⟩
  · exact (localElectionOutput_eq_some_true_iff cfg r).2 ⟨hDone r, hroot⟩
  · intro v hv
    refine (localElectionOutput_eq_some_false_iff cfg v).2 ⟨hDone v, ?_⟩
    intro hp
    exact hv ((hiff v).1 hp)
  · intro v
    rw [localElectionOutput_eq_some_true_iff, hiff]
    exact ⟨fun h => h.2, fun h => ⟨hDone v, h⟩⟩

end LocalElection

section MSTElection

/-- Run the existing synchronous probe-based MST execution on arbitrary (possibly tied)
original edge weights `w`, lifted locally using injective vertex UIDs `uid`. -/
def mstElectionRun {n : Nat} {W : Type} [LinearOrder W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (uid : Fin n → Nat) (k : Nat) : ProbeConfig n :=
  probeRun G (liftedWeight w uid) k

/-- Local leader-election output at vertex `v` after `k` phase boundaries of `mstElectionRun`. -/
def electionOutput {n : Nat} {W : Type} [LinearOrder W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (uid : Fin n → Nat) (k : Nat) (v : Fin n) : Option Bool :=
  localElectionOutput (mstElectionRun G w uid k).localConfig v

/-- Initially (`k = 0`), every vertex is pending and outputs `none`. -/
theorem electionOutput_zero {n : Nat} {W : Type} [LinearOrder W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (uid : Fin n → Nat) (v : Fin n) :
    electionOutput G w uid 0 v = none :=
  rfl

/-- At every phase boundary `k`, `mstElectionRun` agrees with the locally guarded
`iterLocal` execution on the lifted weights. -/
theorem mstElectionRun_boundary_eq {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) (k : Nat) :
    (mstElectionRun G w uid k).localConfig = iterLocal G (liftedWeight w uid) k :=
  probeRun_boundary_eq connected (liftedWeight_injOn G w huid) k

/-- Running beyond the verified deadline `Nat.log2 n + 1` leaves the entire
`ProbeConfig` state (forest, done bits, rejections, rounds, and messages) frozen. -/
theorem mstElectionRun_frozen {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) (more : Nat) :
    mstElectionRun G w uid (Nat.log2 n + 1 + more) =
      mstElectionRun G w uid (Nat.log2 n + 1) :=
  probeRun_frozen connected (liftedWeight_injOn G w huid) more

/-- Once a process halts at a reachable phase boundary, the whole optimized run
is quiet, including the election outputs and accumulated traffic. -/
theorem mstElectionRun_stable_of_done {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid)
    {k : Nat} {v : Fin n} (done : (mstElectionRun G w uid k).localConfig.done v = true)
    (more : Nat) :
    mstElectionRun G w uid (k + more) = mstElectionRun G w uid k := by
  have same := mstElectionRun_boundary_eq (w := w) connected huid k
  have allDone (u : Fin n) : (mstElectionRun G w uid k).localConfig.done u = true := by
    rw [same, iterLocal_done_agree connected (liftedWeight_injOn G w huid) k u v, ← same]
    exact done
  have quiet : (List.finRange n).any
      (fun u => !(mstElectionRun G w uid k).localConfig.done u) = false := by
    cases h : (List.finRange n).any
        (fun u => !(mstElectionRun G w uid k).localConfig.done u) with
    | false => rfl
    | true =>
      obtain ⟨u, _, hu⟩ := List.any_eq_true.mp h
      simp [allDone u] at hu
  induction more with
  | zero => rfl
  | succ j ih =>
    change probeStep G (liftedWeight w uid) (mstElectionRun G w uid (k + j)) = _
    rw [ih]
    simp [probeStep, quiet]

/-- End-to-end synchronous optimized MST and leader election theorem for arbitrary
(including tied) input edge weights `w` in any linearly ordered cancellative commutative
additive monoid `W`, on any connected graph with injective natural UIDs.

By phase boundary `k = Nat.log2 n + 1`:
1. Every vertex halts locally (`done = true`).
2. The forest is globally terminal (`IsTerminal`).
3. The final valid spanning forest defines a minimum spanning tree for the original
   edge weights `w`.
4. There is a unique elected leader `r` (the algorithm's final root / common stable
   label) outputting `some true`, and every other vertex outputs `some false`.
5. The execution remains completely frozen for all subsequent phase boundaries.
6. Rounds are at most `(Nat.log2 n + 1) * (5 * n)` and messages are at most
   `2 * directedEdgeCount G + (Nat.log2 n + 1) * (5 * n)`. -/
theorem syncMST_election_log2_succ {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) :
    let k := Nat.log2 n + 1
    let s := mstElectionRun G w uid k
    (∀ v : Fin n, s.localConfig.done v = true) ∧
    IsTerminal s.localConfig.forest ∧
    (∃ hF : ValidForest G (stageDepth n) s.localConfig.forest,
      GHS.IsMinimumTree G w (parentGraph hF)) ∧
    (∃ r : Fin n,
      (∀ v : Fin n, s.localConfig.forest.label v = r) ∧
      electionOutput G w uid k r = some true ∧
      (∀ v : Fin n, v ≠ r → electionOutput G w uid k v = some false) ∧
      (∀ v : Fin n, electionOutput G w uid k v = some true ↔ v = r)) ∧
    (∀ more : Nat, mstElectionRun G w uid (k + more) = s) ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * directedEdgeCount G + k * (5 * n) := by
  dsimp only
  have hInj : Set.InjOn (liftedWeight w uid) G.edgeSet :=
    liftedWeight_injOn G w huid
  have hRej := syncMST_rejection_log2_succ connected hInj
  dsimp only at hRej
  obtain ⟨hDone, ⟨hF, hMST_lifted⟩, hRounds, hMsgs⟩ := hRej
  have hBase := syncMST_local_log2_succ connected hInj
  dsimp only at hBase
  obtain ⟨_, _, hTerm_iter, _, _, _, _, _, _⟩ := hBase
  have hEq : (mstElectionRun G w uid (Nat.log2 n + 1)).localConfig =
      iterLocal G (liftedWeight w uid) (Nat.log2 n + 1) :=
    probeRun_boundary_eq connected hInj (Nat.log2 n + 1)
  have hTerm : IsTerminal (mstElectionRun G w uid (Nat.log2 n + 1)).localConfig.forest := by
    rw [hEq]
    exact hTerm_iter
  have hMST : GHS.IsMinimumTree G w (parentGraph hF) :=
    isMinimumTree_of_lifted hMST_lifted
  have : Nonempty (Fin n) := connected.nonempty
  have hElect := localElectionOutput_unique_of_valid_terminal hDone hF hTerm
  refine ⟨hDone, hTerm, ⟨hF, hMST⟩, hElect, ?_, hRounds, hMsgs⟩
  intro more
  exact mstElectionRun_frozen connected huid more

/-- Existence and uniqueness (`∃!`) of the elected leader at the verified deadline. -/
theorem syncMST_election_unique_leader {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) :
    ∃! r : Fin n, electionOutput G w uid (Nat.log2 n + 1) r = some true := by
  have h := syncMST_election_log2_succ (w := w) connected huid
  dsimp only at h
  obtain ⟨_, _, _, ⟨r, _, hr, _, hiff⟩, _, _, _⟩ := h
  exact ⟨r, hr, fun v hv => (hiff v).1 hv⟩

end MSTElection

section UnweightedElection

/-- Constant original weight `c` on every undirected pair of vertices. -/
def constWeight {W : Type} (n : Nat) (c : W) : Sym2 (Fin n) → W :=
  fun _ => c

/-- Unweighted synchronous spanning-tree leader election obtained by instantiating
`mstElectionRun` with constant original weight `0 : Nat`. -/
def unweightedElectionRun {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uid : Fin n → Nat) (k : Nat) : ProbeConfig n :=
  mstElectionRun G (constWeight n (0 : Nat)) uid k

/-- Local leader-election output at vertex `v` after `k` phase boundaries of
unweighted election. -/
def unweightedElectionOutput {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uid : Fin n → Nat) (k : Nat) (v : Fin n) : Option Bool :=
  electionOutput G (constWeight n (0 : Nat)) uid k v

/-- End-to-end unweighted leader election corollary with spanning tree, unique leader,
nonleader outputs at all other vertices, post-deadline freezing, and explicit
round/message bounds. -/
theorem unweighted_election_log2_succ {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) :
    let k := Nat.log2 n + 1
    let s := unweightedElectionRun G uid k
    (∀ v : Fin n, s.localConfig.done v = true) ∧
    IsTerminal s.localConfig.forest ∧
    (∃ hF : ValidForest G (stageDepth n) s.localConfig.forest,
      GHS.SpanningTree G (parentGraph hF)) ∧
    (∃ r : Fin n,
      (∀ v : Fin n, s.localConfig.forest.label v = r) ∧
      unweightedElectionOutput G uid k r = some true ∧
      (∀ v : Fin n, v ≠ r → unweightedElectionOutput G uid k v = some false) ∧
      (∀ v : Fin n, unweightedElectionOutput G uid k v = some true ↔ v = r)) ∧
    (∀ more : Nat, unweightedElectionRun G uid (k + more) = s) ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * directedEdgeCount G + k * (5 * n) := by
  dsimp only
  have h := syncMST_election_log2_succ (w := constWeight n (0 : Nat)) connected huid
  dsimp only at h
  obtain ⟨hDone, hTerm, ⟨hF, hMST⟩, hElect, hFrozen, hRounds, hMsgs⟩ := h
  exact ⟨hDone, hTerm, ⟨hF, hMST.1⟩, hElect, hFrozen, hRounds, hMsgs⟩

/-- Existence and uniqueness (`∃!`) of the elected leader for unweighted election. -/
theorem unweighted_election_unique_leader {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) :
    ∃! r : Fin n, unweightedElectionOutput G uid (Nat.log2 n + 1) r = some true :=
  syncMST_election_unique_leader (w := constWeight n (0 : Nat)) connected huid

end UnweightedElection

end DistributedAlgorithms.SyncMSTElection
