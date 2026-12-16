import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import DistributedAlgorithms.Synchronous

/-!
# Chapter 16 — §16.6 The `s`-Session Problem & Asynchronous Time Lower Bound (AFL83)

Formalizes the Arjomandi–Fischer–Lynch (1983) / Lynch §16.6 (Theorem 16.9) separation between
synchronous and asynchronous networks on the **`s`-Session Problem**:

1. **Problem Specification (`HasSessions`)**:
   A finite trace `seq : List E` over nodes `Fin n` (with location `loc : E → Fin n` and special-event
   predicate `isSpecial : E → Bool`) contains `s` **sessions** if `seq` can be decomposed into `s`
   consecutive segments, each containing at least one special event at every node `v : Fin n`.
2. **Synchronous Upper Bound (`synchronous_s_session_upper_bound`)**:
   A trivial `s`-round synchronous protocol (`syncSessionProtocol`) performs one special action per
   node per round, achieving `s` sessions in `s` rounds (elapsed time `s * d` under round duration `d`).
3. **Asynchronous Time Lower Bound** (`afl83_special_event_lower_bound`):
   Take a symmetric graph with two nodes at distance at least `D ≥ 1`, a positive message delay
   `d`, and `s ≥ 1`. In a timed execution where each matched message takes at least `d`,
   if every special action occurs strictly before `(s - 1) * D * d`, the alternating-block sort
   gives a causal reordering with fewer than `s` sessions. Thus, if every causal reordering
   contains `s` sessions, some special action occurs at or after the bound.
   The clock-free FIFO protocol interface and its causal replay proof are in
   `AsyncSessionProtocolBound`.
-/

namespace DistributedAlgorithms.Synchronizers.SessionLowerBound

open NNReal DistributedAlgorithms.Synchronous

/-! ## §16.6.1 Graph Walks & Capped Distance -/

/-- Directed walk of length `len` from `u` to `v` in `(Fin n, edge)`. -/
inductive Walk {n : Nat} (edge : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : Walk edge 0 u u
  | step {len : Nat} {u x v : Fin n} (hw : Walk edge len u x) (he : edge x v = true) :
      Walk edge (len + 1) u v

open Classical in
/-- Capped graph distance `distCap edge D u0 v := min(dist(u0, v), D)` (equals `D` if `v` has
no walk of length `< D` from `u0`). Computed noncomputably via `Nat.find` on `≤ D`. -/
noncomputable def distCap {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u0 v : Fin n) : Nat :=
  if h : ∃ k ≤ D, Walk edge k u0 v then Nat.find h else D

open Classical in
lemma distCap_le {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u0 v : Fin n) :
    distCap edge D u0 v ≤ D := by
  unfold distCap
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

open Classical in
lemma distCap_self {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u0 : Fin n) :
    distCap edge D u0 u0 = 0 := by
  unfold distCap
  have h0 : ∃ k ≤ D, Walk edge k u0 u0 := ⟨0, Nat.zero_le D, .zero u0⟩
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h0 ⟨Nat.zero_le D, .zero u0⟩)

open Classical in
lemma distCap_eq_of_ge {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u0 v0 : Fin n)
    (hGe : ∀ k < D, ¬ Walk edge k u0 v0) :
    distCap edge D u0 v0 = D := by
  unfold distCap
  split_ifs with h
  · have hLe : Nat.find h ≤ D := (Nat.find_spec h).1
    have hW : Walk edge (Nat.find h) u0 v0 := (Nat.find_spec h).2
    by_contra hNe
    exact hGe (Nat.find h) (by omega) hW
  · rfl

open Classical in
/-- Triangle inequality for capped distance on any graph: if `edge x y = true`, then
`distCap edge D u0 y ≤ distCap edge D u0 x + 1`. -/
lemma distCap_edge_le {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u0 x y : Fin n)
    (he : edge x y = true) :
    distCap edge D u0 y ≤ distCap edge D u0 x + 1 := by
  by_cases hX : ∃ k ≤ D, Walk edge k u0 x
  · have hXEq : distCap edge D u0 x = Nat.find hX := by
      unfold distCap; rw [dite_eq_left_of_eq_true (eq_true hX)]
    rw [hXEq]
    by_cases hLt : Nat.find hX < D
    · have hY : ∃ k ≤ D, Walk edge k u0 y :=
        ⟨Nat.find hX + 1, hLt, .step (Nat.find_spec hX).2 he⟩
      have hYEq : distCap edge D u0 y = Nat.find hY := by
        unfold distCap; rw [dite_eq_left_of_eq_true (eq_true hY)]
      rw [hYEq]
      exact Nat.find_min' hY ⟨hLt, .step (Nat.find_spec hX).2 he⟩
    · have hGe : D ≤ Nat.find hX := Nat.le_of_not_lt hLt
      exact (distCap_le edge D u0 y).trans (by omega)
  · have hXEq : distCap edge D u0 x = D := by
      unfold distCap; rw [dite_eq_right_of_eq_false (eq_false hX)]
    rw [hXEq]
    exact (distCap_le edge D u0 y).trans (Nat.le_succ D)

/-! ## §16.6.2 The `s`-Session Specification -/

/-- A trace `seq : List E` contains `s` **sessions** (with respect to node locations `loc` and
special-event predicate `isSpecial`) if it can be partitioned into `s` consecutive segments,
each containing at least one special event at every node `v : Fin n`. -/
def HasSessions {n : Nat} {E : Type} (loc : E → Fin n) (isSpecial : E → Bool) :
    Nat → List E → Prop
  | 0, _ => True
  | s + 1, seq =>
    ∃ pre suf, seq = pre ++ suf ∧
      (∀ v : Fin n, ∃ e ∈ pre, isSpecial e = true ∧ loc e = v) ∧
      HasSessions loc isSpecial s suf

/-- **Monotonicity of `HasSessions` under suffixes / bucket lower bounds**:
If a trace `seq` is sorted in non-decreasing order of `bucket : E → Nat`, all elements have
`b ≤ bucket e`, and `u0` events always have even buckets while `v0` events always have odd buckets,
then `HasSessions s seq` (for `s ≥ 1`) forces a special event in `seq` with `b + s ≤ bucket e`. -/
lemma hasSessions_special_bucket_lower_bound {n : Nat} {E : Type}
    (loc : E → Fin n) (isSpecial : E → Bool) (bucket : E → Nat)
    (u0 v0 : Fin n)
    (hEven : ∀ e, loc e = u0 → bucket e % 2 = 0)
    (hOdd : ∀ e, loc e = v0 → bucket e % 2 = 1)
    {s : Nat} (hs : 1 ≤ s) :
    ∀ {seq : List E} {b : Nat},
      seq.Pairwise (fun x y => bucket x ≤ bucket y) →
      (∀ e ∈ seq, b ≤ bucket e) →
      HasSessions loc isSpecial s seq →
      ∃ e ∈ seq, isSpecial e = true ∧ b + s ≤ bucket e := by
  induction s, hs using Nat.le_induction with
  | base =>
    intro seq b _ hGe ⟨pre, suf, hEq, hAll, _⟩
    obtain ⟨eU, heU, hSpecialU, hLocU⟩ := hAll u0
    obtain ⟨eV, heV, hSpecialV, hLocV⟩ := hAll v0
    have hMemU : eU ∈ seq := by rw [hEq]; exact List.mem_append_left suf heU
    have hMemV : eV ∈ seq := by rw [hEq]; exact List.mem_append_left suf heV
    have hGeU := hGe eU hMemU
    have hGeV := hGe eV hMemV
    have hEvU := hEven eU hLocU
    have hOdV := hOdd eV hLocV
    by_cases hU : b + 1 ≤ bucket eU
    · exact ⟨eU, hMemU, hSpecialU, hU⟩
    · exact ⟨eV, hMemV, hSpecialV, by omega⟩
  | succ s' hs' ih =>
    intro seq b hPair hGe ⟨pre, suf, hEq, hAll, hSuf⟩
    obtain ⟨eU, heU, hSpecialU, hLocU⟩ := hAll u0
    obtain ⟨eV, heV, hSpecialV, hLocV⟩ := hAll v0
    have hMemU : eU ∈ seq := by rw [hEq]; exact List.mem_append_left suf heU
    have hMemV : eV ∈ seq := by rw [hEq]; exact List.mem_append_left suf heV
    have hGeU := hGe eU hMemU
    have hGeV := hGe eV hMemV
    have hEvU := hEven eU hLocU
    have hOdV := hOdd eV hLocV
    have hPreWitness : ∃ e1 ∈ pre, isSpecial e1 = true ∧ b + 1 ≤ bucket e1 := by
      by_cases hU : b + 1 ≤ bucket eU
      · exact ⟨eU, heU, hSpecialU, hU⟩
      · exact ⟨eV, heV, hSpecialV, by omega⟩
    obtain ⟨e1, he1, _, hb1⟩ := hPreWitness
    rw [hEq] at hPair
    have hPairApp := List.pairwise_append.mp hPair
    have hSufPair : suf.Pairwise (fun x y => bucket x ≤ bucket y) := hPairApp.2.1
    have hSufGe : ∀ e ∈ suf, b + 1 ≤ bucket e := by
      intro e he
      exact hb1.trans (hPairApp.2.2 e1 he1 e he)
    obtain ⟨e, heSuf, hSpecial, hBound⟩ := ih hSufPair hSufGe hSuf
    exact ⟨e, by rw [hEq]; exact List.mem_append_right pre heSuf, hSpecial, by omega⟩

/-- **Monotonicity of `HasSessions` under suffixes / bucket lower bounds**:
If a trace `seq` is sorted in non-decreasing order of `bucket : E → Nat`, all elements have
`b ≤ bucket e`, and `u0` events always have even buckets while `v0` events always have odd buckets,
then `HasSessions s seq` (for `s ≥ 1`) forces an element in `seq` with `b + s ≤ bucket e`. -/
lemma hasSessions_bucket_lower_bound {n : Nat} {E : Type}
    (loc : E → Fin n) (isSpecial : E → Bool) (bucket : E → Nat)
    (u0 v0 : Fin n)
    (hEven : ∀ e, loc e = u0 → bucket e % 2 = 0)
    (hOdd : ∀ e, loc e = v0 → bucket e % 2 = 1)
    {s : Nat} (hs : 1 ≤ s) :
    ∀ {seq : List E} {b : Nat},
      seq.Pairwise (fun x y => bucket x ≤ bucket y) →
      (∀ e ∈ seq, b ≤ bucket e) →
      HasSessions loc isSpecial s seq →
      ∃ e ∈ seq, b + s ≤ bucket e := by
  intro seq b ord ge sessions
  obtain ⟨e, mem, _, bound⟩ :=
    hasSessions_special_bucket_lower_bound loc isSpecial bucket u0 v0 hEven hOdd hs ord ge sessions
  exact ⟨e, mem, bound⟩

/-! ## §16.6.3 Synchronous Upper Bound (`s` Rounds) -/

/-- Trivial synchronous `s`-session protocol: every node increments its local counter by 1 in every
round, performing one special action per round. -/
def syncSessionProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Unit Nat Unit where
  edge := edge
  init := fun _ _ => 0
  send := fun _ _ _ => none
  update := fun _ c _ => c + 1

/-- In `syncSessionProtocol`, after `t` synchronous rounds every node has completed `t` special
actions. -/
lemma syncSession_count {n : Nat} (edge : Fin n → Fin n → Bool) (t : Nat) (v : Fin n) :
    run (syncSessionProtocol edge) (fun _ => ()) t v = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih

/-- The `s`-round synchronous trace (emitting one special event `(r, v)` per node `v` in each round
`r = 0, ..., s - 1`, at time `r * d`) satisfies `HasSessions s` with every event timestamp `≤ (s - 1) * d`
(and total completion time `≤ s * d`). -/
def syncSessionTrace (n s : Nat) : List (Nat × Fin n) :=
  (List.range s).flatMap (fun r => (List.finRange n).map (fun v => (r, v)))

/-- **§16.6 Synchronous Upper Bound**: `s` synchronous rounds achieve `HasSessions s` with
all events occurring at round indices `< s` (elapsed time `≤ s * d` for round duration `d`). -/
theorem synchronous_s_session_upper_bound (n s : Nat) (d : ℝ≥0) :
    HasSessions (fun e : Nat × Fin n => e.2) (fun _ => true) s (syncSessionTrace n s) ∧
    ∀ e ∈ syncSessionTrace n s, ((e.1 + 1 : Nat) : ℝ≥0) * d ≤ (s : ℝ≥0) * d := by
  constructor
  · unfold syncSessionTrace
    have hGen : ∀ (k : Nat) (rs : List Nat), rs.length = k →
        HasSessions (fun e : Nat × Fin n => e.2) (fun _ => true) k
          (rs.flatMap (fun r => (List.finRange n).map (fun v => (r, v)))) := by
      intro k
      induction k with
      | zero => intro _ _; trivial
      | succ k ih =>
        intro rs hLen
        cases rs with
        | nil => simp at hLen
        | cons r tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          refine ⟨(List.finRange n).map (fun v => (r, v)),
            tl.flatMap (fun r' => (List.finRange n).map (fun v => (r', v))), rfl, ?_, ih tl hLen⟩
          intro v
          exact ⟨(r, v), List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, rfl, rfl⟩
    exact hGen s (List.range s) (List.length_range)
  · intro e he
    unfold syncSessionTrace at he
    rw [List.mem_flatMap] at he
    obtain ⟨r, hr, hMap⟩ := he
    rw [List.mem_range] at hr
    rw [List.mem_map] at hMap
    obtain ⟨v, _, rfl⟩ := hMap
    have hLe : ((r + 1 : Nat) : ℝ≥0) ≤ (s : ℝ≥0) := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_right hLe zero_le

/-! ## §16.6.4 Asynchronous Timed Executions & Causal Reorderings -/

/-- A finite asynchronous timed execution over graph `(Fin n, edge)` with minimum message delay `d`.
- `m`: number of events (`Fin m`, indexed in original execution order `0, 1, ..., m - 1`).
- `loc i`: node performing event `i`.
- `isSpecial i`: whether event `i` is a special action for the `s`-session problem.
- `time i`: occurrence timestamp of event `i` in `ℝ≥0`.
- `msgEdge i j`: event `i` sends a message along `edge (loc i) (loc j) = true` received at event `j`. -/
structure AsyncTimedExec {n : Nat} (edge : Fin n → Fin n → Bool) (d : ℝ≥0) where
  m : Nat
  loc : Fin m → Fin n
  isSpecial : Fin m → Bool
  time : Fin m → ℝ≥0
  msgEdge : Fin m → Fin m → Prop
  msg_graph : ∀ i j, msgEdge i j → edge (loc i) (loc j) = true
  msg_order : ∀ i j, msgEdge i j → i.val < j.val
  local_time : ∀ i j, i.val < j.val → loc i = loc j → time i ≤ time j
  msg_delay : ∀ i j, msgEdge i j → time i + d ≤ time j

/-- A permutation `perm : List (Fin E.m)` of `List.finRange E.m` is a **valid causal reordering**
of `E` if it preserves:
1. Local event order at every node `v` (so every node's local view / state sequence is identical).
2. Send-before-receive order for every message `(i, j)`.
(Note: as proved in `causal_reordering_preserves_fifo` below, (1) + (2) automatically preserve
FIFO delivery order on every directed channel as well.) -/
structure IsCausalReordering {n : Nat} {edge : Fin n → Fin n → Bool} {d : ℝ≥0}
    (E : AsyncTimedExec edge d) (perm : List (Fin E.m)) : Prop where
  is_perm : perm.Perm (List.finRange E.m)
  preserves_local : ∀ i j : Fin E.m, i.val < j.val → E.loc i = E.loc j →
    perm.idxOf i < perm.idxOf j
  preserves_msg : ∀ i j : Fin E.m, E.msgEdge i j →
    perm.idxOf i < perm.idxOf j

/-- **FIFO Channel Preservation**: any causal reordering automatically preserves FIFO order on
every directed channel `(u, v)`: if message 1 `(s1, r1)` precedes message 2 `(s2, r2)` on the
same channel `(u, v)` (`s1 < s2` at `u` and `r1 < r2` at `v`), then in `perm`, `s1` precedes `s2`,
`r1` precedes `r2`, and each send precedes its own receive. -/
theorem causal_reordering_preserves_fifo {n : Nat} {edge : Fin n → Fin n → Bool} {d : ℝ≥0}
    {E : AsyncTimedExec edge d} {perm : List (Fin E.m)} (hReord : IsCausalReordering E perm)
    {s1 s2 r1 r2 : Fin E.m}
    (hm1 : E.msgEdge s1 r1) (hm2 : E.msgEdge s2 r2)
    (hSameSrc : E.loc s1 = E.loc s2) (hSameDst : E.loc r1 = E.loc r2)
    (hSendOrd : s1.val < s2.val) (hRecvOrd : r1.val < r2.val) :
    perm.idxOf s1 < perm.idxOf s2 ∧
    perm.idxOf r1 < perm.idxOf r2 ∧
    perm.idxOf s1 < perm.idxOf r1 ∧
    perm.idxOf s2 < perm.idxOf r2 :=
  ⟨hReord.preserves_local s1 s2 hSendOrd hSameSrc,
   hReord.preserves_local r1 r2 hRecvOrd hSameDst,
   hReord.preserves_msg s1 r1 hm1,
   hReord.preserves_msg s2 r2 hm2⟩

/-! ## §16.6.5 The AFL83 Alternating-Block Causal Reordering Construction -/

section AFL83Proof

variable {n : Nat} {edge : Fin n → Fin n → Bool} {d : ℝ≥0}

/-- Block index `⌊t / (D * d)⌋` for a timestamp `t : ℝ≥0`. -/
noncomputable def blockIdx (D : Nat) (d : ℝ≥0) (t : ℝ≥0) : Nat :=
  Nat.floor (t / ((D : ℝ≥0) * d))

/-- Shifted within-block sort key for event `i`:
- On even blocks: `time i + distCap(u0, loc i) * d` (pushes `v0` to the second half).
- On odd blocks:  `time i + (D - distCap(u0, loc i)) * d` (pushes `u0` to the second half). -/
noncomputable def sortKey (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i : Fin E.m) : ℝ≥0 :=
  if blockIdx D d (E.time i) % 2 = 0 then
    E.time i + (distCap edge D u0 (E.loc i) : ℝ≥0) * d
  else
    E.time i + ((D - distCap edge D u0 (E.loc i) : Nat) : ℝ≥0) * d

open Classical in
/-- Monochromatic bucket index: `blk` if `sortKey < (blk + 1) * D * d`, else `blk + 1`.
Every `u0` event lands in an EVEN bucket and every `v0` event lands in an ODD bucket! -/
noncomputable def eventBucket (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i : Fin E.m) : Nat :=
  blockIdx D d (E.time i) +
    if sortKey D u0 E i < ((blockIdx D d (E.time i) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d then 0 else 1

open Classical in
/-- Total lexicographic order on events `Fin E.m` by `(blockIdx, sortKey, index)`. -/
noncomputable def aflLe (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i j : Fin E.m) : Bool :=
  if blockIdx D d (E.time i) < blockIdx D d (E.time j) then true
  else if blockIdx D d (E.time j) < blockIdx D d (E.time i) then false
  else if sortKey D u0 E i < sortKey D u0 E j then true
  else if sortKey D u0 E j < sortKey D u0 E i then false
  else decide (i.val ≤ j.val)

private lemma aflLe_iff (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i j : Fin E.m) :
    aflLe D u0 E i j = true ↔
      blockIdx D d (E.time i) < blockIdx D d (E.time j) ∨
      (blockIdx D d (E.time i) = blockIdx D d (E.time j) ∧
        (sortKey D u0 E i < sortKey D u0 E j ∨
          (sortKey D u0 E i = sortKey D u0 E j ∧ i.val ≤ j.val))) := by
  classical
  unfold aflLe
  by_cases h1 : blockIdx D d (E.time i) < blockIdx D d (E.time j)
  · simp [h1]
  · by_cases h2 : blockIdx D d (E.time j) < blockIdx D d (E.time i)
    · simp [h1, h2]; omega
    · have hEqB : blockIdx D d (E.time i) = blockIdx D d (E.time j) := by omega
      simp only [hEqB, lt_self_iff_false, ↓reduceIte, false_or, true_and]
      by_cases h3 : sortKey D u0 E i < sortKey D u0 E j
      · simp [h3]
      · by_cases h4 : sortKey D u0 E j < sortKey D u0 E i
        · simp [h3, h4]
          exact fun h => absurd h (ne_of_gt h4)
        · have hEqK : sortKey D u0 E i = sortKey D u0 E j := le_antisymm (not_lt.mp h4) (not_lt.mp h3)
          simp [hEqK]

private lemma aflLe_total (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i j : Fin E.m) :
    aflLe D u0 E i j = true ∨ aflLe D u0 E j i = true := by
  rw [aflLe_iff, aflLe_iff]
  rcases lt_trichotomy (blockIdx D d (E.time i)) (blockIdx D d (E.time j)) with hB | hB | hB
  · exact Or.inl (Or.inl hB)
  · rcases lt_trichotomy (sortKey D u0 E i) (sortKey D u0 E j) with hK | hK | hK
    · exact Or.inl (Or.inr ⟨hB, Or.inl hK⟩)
    · rcases le_total i.val j.val with hI | hI
      · exact Or.inl (Or.inr ⟨hB, Or.inr ⟨hK, hI⟩⟩)
      · exact Or.inr (Or.inr ⟨hB.symm, Or.inr ⟨hK.symm, hI⟩⟩)
    · exact Or.inr (Or.inr ⟨hB.symm, Or.inl hK⟩)
  · exact Or.inr (Or.inl hB)

private lemma aflLe_trans (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i j k : Fin E.m)
    (h1 : aflLe D u0 E i j = true) (h2 : aflLe D u0 E j k = true) :
    aflLe D u0 E i k = true := by
  rw [aflLe_iff] at h1 h2 ⊢
  rcases h1 with hB1 | ⟨hB1, hK1⟩ <;> rcases h2 with hB2 | ⟨hB2, hK2⟩
  · exact Or.inl (lt_trans hB1 hB2)
  · exact Or.inl (hB2 ▸ hB1)
  · exact Or.inl (hB1 ▸ hB2)
  · refine Or.inr ⟨hB1.trans hB2, ?_⟩
    rcases hK1 with hK1 | ⟨hK1, hI1⟩ <;> rcases hK2 with hK2 | ⟨hK2, hI2⟩
    · exact Or.inl (lt_trans hK1 hK2)
    · exact Or.inl (hK2 ▸ hK1)
    · exact Or.inl (hK1 ▸ hK2)
    · exact Or.inr ⟨hK1.trans hK2, le_trans hI1 hI2⟩

private lemma aflLe_antisymm (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d) (i j : Fin E.m)
    (h1 : aflLe D u0 E i j = true) (h2 : aflLe D u0 E j i = true) : i = j := by
  rw [aflLe_iff] at h1 h2
  rcases h1 with hB1 | ⟨hB1, hK1⟩
  · rcases h2 with hB2 | ⟨hB2, _⟩ <;> omega
  · rcases h2 with hB2 | ⟨_, hK2⟩
    · omega
    · rcases hK1 with hK1 | ⟨hK1, hI1⟩
      · rcases hK2 with hK2 | ⟨hK2, _⟩
        · exact absurd (lt_trans hK1 hK2) (lt_irrefl _)
        · exact absurd (hK2 ▸ hK1) (lt_irrefl _)
      · rcases hK2 with hK2 | ⟨_, hI2⟩
        · exact absurd (hK1 ▸ hK2) (lt_irrefl _)
        · exact Fin.ext (le_antisymm hI1 hI2)

private lemma aflLe_implies_bucket_le (D : Nat) (u0 : Fin n) (E : AsyncTimedExec edge d)
    (i j : Fin E.m) (h : aflLe D u0 E i j = true) :
    eventBucket D u0 E i ≤ eventBucket D u0 E j := by
  classical
  rw [aflLe_iff] at h
  unfold eventBucket
  rcases h with hB | ⟨hB, hK⟩
  · split_ifs <;> omega
  · rw [hB]
    have hKLe : sortKey D u0 E i ≤ sortKey D u0 E j := by
      rcases hK with hLt | ⟨hEq, _⟩
      · exact le_of_lt hLt
      · exact le_of_eq hEq
    by_cases h1 : sortKey D u0 E i < ((blockIdx D d (E.time j) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d
    · by_cases h2 : sortKey D u0 E j < ((blockIdx D d (E.time j) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h2 : sortKey D u0 E j < ((blockIdx D d (E.time j) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d
      · exact absurd (lt_of_le_of_lt hKLe h2) h1
      · simp only [h1, h2, ↓reduceIte]; omega

private lemma blockIdx_mono (D : Nat) (d : ℝ≥0) {t1 t2 : ℝ≥0} (h : t1 ≤ t2) :
    blockIdx D d t1 ≤ blockIdx D d t2 := by
  unfold blockIdx
  exact Nat.floor_mono (div_le_div_of_nonneg_right h zero_le)

private lemma blockIdx_bounds (D : Nat) (d : ℝ≥0) (hD : 1 ≤ D) (hd : 0 < d) (t : ℝ≥0) :
    (blockIdx D d t : ℝ≥0) * (D : ℝ≥0) * d ≤ t ∧
    t < ((blockIdx D d t + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d := by
  have hDd : (0 : ℝ≥0) < (D : ℝ≥0) * d := mul_pos (by exact_mod_cast (by omega : 0 < D)) hd
  constructor
  · have h1 : (blockIdx D d t : ℝ≥0) ≤ t / ((D : ℝ≥0) * d) := Nat.floor_le zero_le
    have h2 := (le_div_iff₀ hDd).mp h1
    simpa [mul_assoc] using h2
  · have h1 : t / ((D : ℝ≥0) * d) < (blockIdx D d t : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hDd).mp h1
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using h2

private lemma blockIdx_lt_of_time_lt (D : Nat) (d : ℝ≥0) (hD : 1 ≤ D) (hd : 0 < d)
    {k : Nat} {t : ℝ≥0} (ht : t < (k : ℝ≥0) * (D : ℝ≥0) * d) :
    blockIdx D d t < k := by
  have hDd : (0 : ℝ≥0) < (D : ℝ≥0) * d := mul_pos (by exact_mod_cast (by omega : 0 < D)) hd
  have hDiv : t / ((D : ℝ≥0) * d) < (k : ℝ≥0) := by
    rw [div_lt_iff₀ hDd]; simpa [mul_assoc] using ht
  exact (Nat.floor_lt zero_le).mpr hDiv

private lemma idxOf_lt_of_pairwise {α : Type} [DecidableEq α] {r : α → α → Prop}
    {l : List α} (hPair : l.Pairwise r) (hNodup : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : ¬ r b a) (hne : a ≠ b) :
    l.idxOf a < l.idxOf b := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    rw [List.pairwise_cons] at hPair
    rw [List.nodup_cons] at hNodup
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp [hne]
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hPair.1 a ha') hab
      · have hxa : x ≠ a := fun h => hNodup.1 (h ▸ ha')
        have hxb : x ≠ b := fun h => hNodup.1 (h ▸ hb')
        simp only [List.idxOf_cons, beq_false_of_ne hxa, beq_false_of_ne hxb]
        exact Nat.succ_lt_succ (ih hPair.2 hNodup.2 ha' hb')

/-- **Theorem 16.9 Core Construction (Arjomandi–Fischer–Lynch 1983)**:
On any symmetric graph `(Fin n, edge)` with two nodes `u0, v0` at distance `≥ D` (`D ≥ 1`),
for any `d > 0`, `s ≥ 1`, and any `d`-delay execution `E : AsyncTimedExec edge d`:
if every special event in `E` occurs strictly before time `(s - 1) * D * d`, then sorting `E`'s events by
`(blockIdx, sortKey, index)` produces a valid causal reordering `perm` that has **fewer than `s`
sessions** (`¬ HasSessions E.loc E.isSpecial s perm`). -/
theorem afl83_reordering_of_early_special_events
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hFast : ∀ i : Fin E.m, E.isSpecial i = true → E.time i < ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d) :
    ∃ perm : List (Fin E.m),
      IsCausalReordering E perm ∧
      ¬ HasSessions E.loc E.isSpecial s perm := by
  let perm : List (Fin E.m) := (List.finRange E.m).mergeSort (aflLe D u0 E)
  have hPerm : perm.Perm (List.finRange E.m) := List.mergeSort_perm _ _
  have hNodup : perm.Nodup := hPerm.nodup_iff.mpr (List.nodup_finRange E.m)
  have hPair : perm.Pairwise (fun x y => aflLe D u0 E x y = true) :=
    List.pairwise_mergeSort (le := aflLe D u0 E)
      (fun a b c h1 h2 => aflLe_trans D u0 E a b c h1 h2)
      (fun a b => (Bool.or_eq_true _ _).mpr (aflLe_total D u0 E a b)) _
  have hMem : ∀ i : Fin E.m, i ∈ perm := fun i => hPerm.mem_iff.mpr (List.mem_finRange i)
  have hNotRev : ∀ i j : Fin E.m, i ≠ j → aflLe D u0 E i j = true → ¬ aflLe D u0 E j i = true := by
    intro i j hne h1 h2
    exact hne (aflLe_antisymm D u0 E i j h1 h2)
  have hReord : IsCausalReordering E perm := by
    refine ⟨hPerm, ?_, ?_⟩
    · -- Local order preservation
      intro i j hij hLoc
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      have hT : E.time i ≤ E.time j := E.local_time i j hij hLoc
      have hB : blockIdx D d (E.time i) ≤ blockIdx D d (E.time j) := blockIdx_mono D d hT
      have hAfl : aflLe D u0 E i j = true := by
        rw [aflLe_iff]
        rcases lt_or_eq_of_le hB with hBLt | hBEq
        · exact Or.inl hBLt
        · refine Or.inr ⟨hBEq, ?_⟩
          have hKLe : sortKey D u0 E i ≤ sortKey D u0 E j := by
            unfold sortKey
            rw [hBEq, hLoc]
            split_ifs <;> exact add_le_add_left hT _
          rcases lt_or_eq_of_le hKLe with hKLt | hKEq
          · exact Or.inl hKLt
          · exact Or.inr ⟨hKEq, Nat.le_of_lt hij⟩
      exact idxOf_lt_of_pairwise hPair hNodup (hMem i) (hMem j) (hNotRev i j hne hAfl) hne
    · -- Message causality preservation
      intro i j hMsg
      have hij : i.val < j.val := E.msg_order i j hMsg
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      have hEdge : edge (E.loc i) (E.loc j) = true := E.msg_graph i j hMsg
      have hDelay : E.time i + d ≤ E.time j := E.msg_delay i j hMsg
      have hT : E.time i ≤ E.time j := le_trans (le_self_add) hDelay
      have hB : blockIdx D d (E.time i) ≤ blockIdx D d (E.time j) := blockIdx_mono D d hT
      have hAfl : aflLe D u0 E i j = true := by
        rw [aflLe_iff]
        rcases lt_or_eq_of_le hB with hBLt | hBEq
        · exact Or.inl hBLt
        · refine Or.inr ⟨hBEq, ?_⟩
          have hKLe : sortKey D u0 E i ≤ sortKey D u0 E j := by
            unfold sortKey
            rw [hBEq]
            split_ifs with hPar
            · -- Even block: need `dist(loc i) ≤ dist(loc j) + 1` (by symmetry of `edge`)
              have hTri : distCap edge D u0 (E.loc i) ≤ distCap edge D u0 (E.loc j) + 1 :=
                distCap_edge_le edge D u0 (E.loc j) (E.loc i) (by rw [hSymm]; exact hEdge)
              have hCast : (distCap edge D u0 (E.loc i) : ℝ≥0) * d ≤
                  (distCap edge D u0 (E.loc j) : ℝ≥0) * d + d := by
                have hC : (distCap edge D u0 (E.loc i) : ℝ≥0) ≤ (distCap edge D u0 (E.loc j) : ℝ≥0) + 1 := by
                  exact_mod_cast hTri
                calc (distCap edge D u0 (E.loc i) : ℝ≥0) * d
                    ≤ ((distCap edge D u0 (E.loc j) : ℝ≥0) + 1) * d := mul_le_mul_of_nonneg_right hC zero_le
                  _ = (distCap edge D u0 (E.loc j) : ℝ≥0) * d + d := by ring
              calc E.time i + (distCap edge D u0 (E.loc i) : ℝ≥0) * d
                  ≤ E.time i + ((distCap edge D u0 (E.loc j) : ℝ≥0) * d + d) := add_le_add_right hCast _
                _ = (E.time i + d) + (distCap edge D u0 (E.loc j) : ℝ≥0) * d := by ring
                _ ≤ E.time j + (distCap edge D u0 (E.loc j) : ℝ≥0) * d := add_le_add_left hDelay _
            · -- Odd block: need `D - dist(loc i) ≤ (D - dist(loc j)) + 1`
              have hTri : distCap edge D u0 (E.loc j) ≤ distCap edge D u0 (E.loc i) + 1 :=
                distCap_edge_le edge D u0 (E.loc i) (E.loc j) hEdge
              have hRev : D - distCap edge D u0 (E.loc i) ≤ (D - distCap edge D u0 (E.loc j)) + 1 := by
                have := distCap_le edge D u0 (E.loc i)
                have := distCap_le edge D u0 (E.loc j)
                omega
              have hCast : ((D - distCap edge D u0 (E.loc i) : Nat) : ℝ≥0) * d ≤
                  ((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) * d + d := by
                have hC : ((D - distCap edge D u0 (E.loc i) : Nat) : ℝ≥0) ≤
                    ((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) + 1 := by
                  exact_mod_cast hRev
                calc ((D - distCap edge D u0 (E.loc i) : Nat) : ℝ≥0) * d
                    ≤ (((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) + 1) * d :=
                      mul_le_mul_of_nonneg_right hC zero_le
                  _ = ((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) * d + d := by ring
              calc E.time i + ((D - distCap edge D u0 (E.loc i) : Nat) : ℝ≥0) * d
                  ≤ E.time i + (((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) * d + d) :=
                    add_le_add_right hCast _
                _ = (E.time i + d) + ((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) * d := by ring
                _ ≤ E.time j + ((D - distCap edge D u0 (E.loc j) : Nat) : ℝ≥0) * d :=
                    add_le_add_left hDelay _
          rcases lt_or_eq_of_le hKLe with hKLt | hKEq
          · exact Or.inl hKLt
          · exact Or.inr ⟨hKEq, Nat.le_of_lt hij⟩
      exact idxOf_lt_of_pairwise hPair hNodup (hMem i) (hMem j) (hNotRev i j hne hAfl) hne
  refine ⟨perm, hReord, ?_⟩
  intro hSess
  -- Prove `eventBucket` is non-decreasing along `perm`, even at `u0`, odd at `v0`, and `≤ s - 1`!
  have hPairB : perm.Pairwise (fun x y => eventBucket D u0 E x ≤ eventBucket D u0 E y) :=
    hPair.imp (fun h => aflLe_implies_bucket_le D u0 E _ _ h)
  have hEvenU : ∀ i : Fin E.m, E.loc i = u0 → eventBucket D u0 E i % 2 = 0 := by
    classical
    intro i hLoc
    obtain ⟨hLo, hHi⟩ := blockIdx_bounds D d hD hd (E.time i)
    unfold eventBucket sortKey
    rw [hLoc, distCap_self]
    by_cases hPar : blockIdx D d (E.time i) % 2 = 0
    · simp only [hPar, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, hHi]
    · have hGe : ¬ E.time i + ((D - 0 : Nat) : ℝ≥0) * d <
          ((blockIdx D d (E.time i) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d := by
        rw [not_lt, Nat.sub_zero]
        calc ((blockIdx D d (E.time i) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d
            = (blockIdx D d (E.time i) : ℝ≥0) * (D : ℝ≥0) * d + (D : ℝ≥0) * d := by
              simp [Nat.cast_add, add_mul]
          _ ≤ E.time i + (D : ℝ≥0) * d := add_le_add_left hLo _
      simp only [hPar, ↓reduceIte, hGe]
      omega
  have hOddV : ∀ i : Fin E.m, E.loc i = v0 → eventBucket D u0 E i % 2 = 1 := by
    classical
    intro i hLoc
    obtain ⟨hLo, hHi⟩ := blockIdx_bounds D d hD hd (E.time i)
    unfold eventBucket sortKey
    rw [hLoc, distCap_eq_of_ge edge D u0 v0 hDist]
    by_cases hPar : blockIdx D d (E.time i) % 2 = 0
    · have hGe : ¬ E.time i + (D : ℝ≥0) * d <
          ((blockIdx D d (E.time i) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d := by
        rw [not_lt]
        calc ((blockIdx D d (E.time i) + 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d
            = (blockIdx D d (E.time i) : ℝ≥0) * (D : ℝ≥0) * d + (D : ℝ≥0) * d := by
              simp [Nat.cast_add, add_mul]
          _ ≤ E.time i + (D : ℝ≥0) * d := add_le_add_left hLo _
      simp only [hPar, ↓reduceIte, hGe]
      omega
    · simp only [hPar, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, hHi]
      omega
  obtain ⟨e, _, hSpecial, hBucketGe⟩ :=
    hasSessions_special_bucket_lower_bound E.loc E.isSpecial (eventBucket D u0 E) u0 v0 hEvenU hOddV hs
      hPairB (fun _ _ => Nat.zero_le _) hSess
  -- Every special event in `E` has `blockIdx < s - 1`, hence `eventBucket ≤ s - 1`, contradicting `s ≤ eventBucket e`!
  have hBlkLt : blockIdx D d (E.time e) < s - 1 :=
    blockIdx_lt_of_time_lt D d hD hd (hFast e hSpecial)
  have hBucketLe : eventBucket D u0 E e ≤ s - 1 := by
    classical
    unfold eventBucket
    split_ifs <;> omega
  omega

/-- **Theorem 16.9 Core Construction (Arjomandi–Fischer–Lynch 1983)**:
On any symmetric graph `(Fin n, edge)` with two nodes `u0, v0` at distance `≥ D` (`D ≥ 1`),
for any `d > 0`, `s ≥ 1`, and any `d`-delay execution `E : AsyncTimedExec edge d`:
if every event in `E` occurs strictly before time `(s - 1) * D * d`, then sorting `E`'s events by
`(blockIdx, sortKey, index)` produces a valid causal reordering `perm` that has **fewer than `s`
sessions** (`¬ HasSessions E.loc E.isSpecial s perm`). -/
theorem afl83_reordering_exists
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hFast : ∀ i : Fin E.m, E.time i < ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d) :
    ∃ perm : List (Fin E.m),
      IsCausalReordering E perm ∧
      ¬ HasSessions E.loc E.isSpecial s perm :=
  afl83_reordering_of_early_special_events hSymm u0 v0 D hD hDist hd s hs E (fun i _ => hFast i)

/-- **Theorem 16.9 (Arjomandi–Fischer–Lynch 1983, Lynch §16.6)**:
On any symmetric undirected graph `(Fin n, edge)` containing two nodes `u0, v0` at graph distance
`≥ D` (`D ≥ 1`), for any `d > 0` and `s ≥ 1`:
if an asynchronous execution `E` with message delay `≥ d` has the property that every causal
reordering of `E` contains at least `s` sessions (as required for any asynchronous network algorithm
solving the `s`-session problem), then `E` MUST contain an event with timestamp at least
`(s - 1) * D * d`. -/
theorem afl83_s_session_lower_bound
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hSolves : ∀ perm, IsCausalReordering E perm → HasSessions E.loc E.isSpecial s perm) :
    ∃ i : Fin E.m, ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ E.time i := by
  by_contra hAll
  push Not at hAll
  obtain ⟨perm, hReord, hNoSess⟩ := afl83_reordering_exists hSymm u0 v0 D hD hDist hd s hs E hAll
  exact hNoSess (hSolves perm hReord)

/-- The time bound is attained by a special action. Later communication or silent
steps cannot substitute for time spent reaching the final special action. -/
theorem afl83_special_event_lower_bound
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hSolves : ∀ perm, IsCausalReordering E perm → HasSessions E.loc E.isSpecial s perm) :
    ∃ i : Fin E.m, E.isSpecial i = true ∧ ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ E.time i := by
  by_contra fast
  have early (i : Fin E.m) (h : E.isSpecial i = true) :
      E.time i < ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d :=
    lt_of_not_ge (fun bound => fast ⟨i, h, bound⟩)
  obtain ⟨perm, causal, tooFew⟩ :=
    afl83_reordering_of_early_special_events hSymm u0 v0 D hD hDist hd s hs E early
  exact tooFew (hSolves perm causal)

end AFL83Proof

end DistributedAlgorithms.Synchronizers.SessionLowerBound
