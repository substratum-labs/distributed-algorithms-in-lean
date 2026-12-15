import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import DistributedAlgorithms.Ring

/-!
# Variable-Start Unidirectional Synchronous Ring Election

This module implements and verifies a variable-start leader election algorithm
on a reliable, nonempty, unknown-size clockwise synchronous ring with pairwise
distinct positive natural UIDs and arbitrary external wake signals.

## Exact Boundary Convention and Local Operations

Time proceeds in discrete synchronous rounds `t = 0, 1, 2, ...`.
`runState uid wake t` is the global configuration at **boundary `t`** (immediately
before round `t` is processed), consisting of:
- each node's local state `nodes i : NodeState`, and
- the incoming link buffer `inMsg i : Option Msg`, carrying the message sent by
  `prev i` during round `t - 1` (`none` at boundary `t = 0`).

During round `t`, every node `i` independently executes the purely local
transition `stepNode (nodes i) (inMsg i) (wake t i)` — using **no** ring size,
vertex index, global start minimum, global time, or future wake signals —
producing its post-boundary state `(nodes' i)` for boundary `t + 1` and at most
one physical outgoing message `sentMsg uid wake t i : Option Msg` placed onto
edge `i → advance i 1` (arriving at `advance i 1` at boundary `t + 1`):

1. **Asleep (`active = false`)**:
   - An incoming message `inMsg = some m` at boundary `t` takes strict
     precedence over `wake t i`: the node becomes an active **non-starter**,
     records `minUid := some m.uid`, and (for `m.lane = fast`) immediately
     relays `fast m.uid` on its outgoing link during round `t`.
   - If `inMsg = none` and `wake t i = true`, the node becomes an active
     **starter**, records `minUid := some myUid`, and injects `fast myUid`
     into the fast lane during round `t`.
   - Otherwise it stays asleep and sends `none`.
2. **Active (`active = true`)**:
   - External wake signals are ignored (`active` and `isStarter` are persistent;
     retroactive starts are impossible).
   - If `inMsg = some m` arrives:
     - If `isStarter = true`, `m.uid = myUid`, and `m.uid ≤ cur` (where
       `minUid = some cur`), the starter announces election (`elected := true`),
       clears any pending slow token, and sends `none`.
     - Else if `m.uid < cur`, the node updates `minUid := some m.uid`, cancels
       any larger pending slow token, and schedules `m.uid` as a slow token
       waiting `period m.uid = 2 ^ m.uid` rounds counting its sending round
       (round `t` is the first waiting round, so `waitLeft := period m.uid - 2`
       additional wait rounds remain before the sending round, emitting `none`
       in round `t`).
     - Else `m` is discarded and any pending slow token ticks normally.
   - If `inMsg = none`, any pending slow token ticks: if `waitLeft = 0`, it
     emits `slow p.uid` during round `t` and clears `pending`; if
     `waitLeft = w + 1`, it decrements to `w` and emits `none`.

## Module Structure

- **Section 1**: Ring geometry helpers and natural-number / geometric floor sum
  lemmas.
- **Section 2**: Executable local and global semantics (`stepNode`, `runState`,
  `sentMsg`) and physical message counters.
- **Section 3**: Factored fast wake-up component and equivalence to the full
  evaluator, including no slow arrival at an inactive node and fast/slow slot
  exclusivity.
- **Section 4**: Reachable structural invariants and general observability of
  simultaneous ties, same-boundary precedence, and late external signals.
- **Section 5**: Ghost analysis (`Analysis` namespace, separate from executable
  semantics): first wake, activation times, final minimum starter, per-UID
  unique live token invariant, unique persistent election after a full lap,
  deadline bound, quietness from election, and `< 4 * n` physical message
  complexity over every finite prefix.
- **Section 6**: Concrete computable singleton and multi-node examples
  exhibiting simultaneous ties, same-boundary override at a global-minimum
  non-starter, and late external wake signals.
-/

namespace DistributedAlgorithms.VariableStartElection

open DistributedAlgorithms.Ring

/-! ## Section 1: Ring Geometry, Arithmetic, and Ghost-Analysis Primitives -/

section Helpers

variable {n : Nat} [NeZero n]

lemma advance_one_prev (i : Fin n) : prev (advance i 1) = i := by
  simp

lemma advance_prev_one (i : Fin n) : advance (prev i) 1 = i := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]

lemma prev_eq_iff_advance_one (i j : Fin n) : prev i = j ↔ i = advance j 1 := by
  constructor
  · intro h
    rw [← h, advance_prev_one]
  · intro h
    rw [h, advance_one_prev]

lemma advance_injective_of_lt {i : Fin n} {a b : Nat}
    (ha : a < n) (hb : b < n) (h : advance i a = advance i b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hba
  · have h1 : advance (advance i a) (b - a) = advance i a := by
      rw [advance_add, show a + (b - a) = b by omega, ← h]
    exact before_lap_ne (advance i a) (by omega) (by omega) h1
  · have h1 : advance (advance i b) (a - b) = advance i b := by
      rw [advance_add, show b + (a - b) = a by omega, h]
    exact before_lap_ne (advance i b) (by omega) (by omega) h1

/-- Clockwise hop distance from `i` to `j` in `Fin n`. -/
def dist (i j : Fin n) : Nat :=
  (j.val + n - i.val) % n

lemma dist_lt (i j : Fin n) : dist i j < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))

lemma advance_dist (i j : Fin n) : advance i (dist i j) = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  change (i.val + (j.val + n - i.val) % n) % n = j.val
  rw [Nat.add_comm i.val, Nat.mod_add_mod]
  rw [show j.val + n - i.val + i.val = j.val + n by omega]
  simp [Nat.mod_eq_of_lt hj]

lemma dist_advance (i : Fin n) {k : Nat} (hk : k < n) : dist i (advance i k) = k :=
  advance_injective_of_lt (dist_lt i _) hk (advance_dist i (advance i k))

lemma dist_self (i : Fin n) : dist i i = 0 := by
  have h := dist_advance i (k := 0) (Nat.pos_of_ne_zero (NeZero.ne n))
  simpa using h

lemma dist_pos {i j : Fin n} (h : i ≠ j) : 0 < dist i j := by
  by_contra h0
  have hd : dist i j = 0 := by omega
  have ha := advance_dist i j
  rw [hd, advance_zero] at ha
  exact h ha

omit [NeZero n] in
lemma dist_swap {i j : Fin n} (h : i ≠ j) : dist i j + dist j i = n := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
  unfold dist
  by_cases hlt : i.val < j.val
  · have h1 : (j.val + n - i.val) % n = j.val - i.val := by
      rw [show j.val + n - i.val = (j.val - i.val) + n by omega]
      simp [Nat.mod_eq_of_lt (by omega : j.val - i.val < n)]
    have h2 : (i.val + n - j.val) % n = i.val + n - j.val :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (j.val + n - i.val) % n = j.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + n - j.val) % n = i.val - j.val := by
      rw [show i.val + n - j.val = (i.val - j.val) + n by omega]
      simp [Nat.mod_eq_of_lt (by omega : i.val - j.val < n)]
    omega

end Helpers

/-- Slow-lane waiting period per edge: `p(u) = 2 ^ u` rounds (counting the send round). -/
def period (u : Nat) : Nat := 2 ^ u

lemma period_pos (u : Nat) : 0 < period u := by
  induction u with
  | zero => simp [period]
  | succ u ih =>
    simp only [period, Nat.pow_succ] at ih ⊢
    omega

lemma period_ge_two {u : Nat} (hu : 0 < u) : 2 ≤ period u := by
  cases u with
  | zero => omega
  | succ k =>
    have hp := period_pos k
    simp only [period, Nat.pow_succ] at hp ⊢
    omega

lemma period_add (m k : Nat) : period (m + k) = period m * 2 ^ k :=
  Nat.pow_add 2 m k

/-- Geometric floor sum: `∑_{i < N} ⌊M / 2^(i+1)⌋ < M` for every `M > 0`. -/
lemma sum_div_two_pow_lt (N M : Nat) (hM : 0 < M) :
    (Finset.range N).sum (fun i => M / 2 ^ (i + 1)) < M := by
  induction N generalizing M with
  | zero => simpa using hM
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.pow_one]
    have hshift : ∀ i, M / 2 ^ (i + 1 + 1) = (M / 2) / 2 ^ (i + 1) := by
      intro i
      rw [Nat.div_div_eq_div_mul]
      congr 1
      rw [Nat.pow_succ, Nat.mul_comm]
    have hsum : (Finset.range N).sum (fun i => M / 2 ^ (i + 1 + 1)) =
        (Finset.range N).sum (fun i => (M / 2) / 2 ^ (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hshift i
    rw [hsum]
    by_cases hM2 : 0 < M / 2
    · have hlt := ih (M / 2) hM2
      omega
    · have hzero : M / 2 = 0 := by omega
      have hsz : (Finset.range N).sum (fun i => (M / 2) / 2 ^ (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [hzero]
      omega

private lemma finset_sum_le_of_subset {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s ⊆ t) (f : α → Nat) : s.sum f ≤ t.sum f := by
  exact Finset.sum_le_sum_of_subset h

private lemma finset_exists_upper (K : Finset Nat) : ∃ N, ∀ k ∈ K, k ≤ N := by
  refine Finset.induction_on K ?_ ?_
  · exact ⟨0, by simp⟩
  · intro a s _ ih
    obtain ⟨N, hN⟩ := ih
    refine ⟨max a N, ?_⟩
    intro k hk
    simp only [Finset.mem_insert] at hk
    rcases hk with rfl | hks
    · exact Nat.le_max_left k N
    · exact Nat.le_trans (hN k hks) (Nat.le_max_right a N)

/-- For any finite set `K` of positive natural offsets and any `M > 0`,
    `∑_{k ∈ K} ⌊M / 2^k⌋ < M`. -/
lemma finset_sum_div_two_pow_lt (K : Finset Nat) (hK : ∀ k ∈ K, 1 ≤ k)
    (M : Nat) (hM : 0 < M) :
    K.sum (fun k => M / 2 ^ k) < M := by
  obtain ⟨N, hN⟩ := finset_exists_upper K
  let S : Finset Nat := (Finset.range N).image (fun i => i + 1)
  have hsub : K ⊆ S := by
    intro k hk
    have hk1 := hK k hk
    have hkN := hN k hk
    simp only [S, Finset.mem_image, Finset.mem_range]
    exact ⟨k - 1, by omega, by omega⟩
  have hle : K.sum (fun k => M / 2 ^ k) ≤ S.sum (fun k => M / 2 ^ k) :=
    finset_sum_le_of_subset hsub _
  have himg : S.sum (fun k => M / 2 ^ k) = (Finset.range N).sum (fun i => M / 2 ^ (i + 1)) := by
    dsimp only [S]
    rw [Finset.sum_image]
    intro x _ y _ hxy
    change x + 1 = y + 1 at hxy
    omega
  have hlt := sum_div_two_pow_lt N M hM
  omega

private lemma finset_sum_ite_eq {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.sum (fun x => if x = a then (1 : Nat) else 0) = if a ∈ s then 1 else 0 := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro b t hbt ih
    rw [Finset.sum_insert hbt, ih]
    by_cases hba : b = a
    · subst hba
      simp [hbt]
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]

private lemma exists_min_on_finset {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → Nat) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro hs
    simp at hs
  · intro a t hat ih _
    by_cases ht : t.Nonempty
    · obtain ⟨x, hx, hmin⟩ := ih ht
      by_cases hax : f a ≤ f x
      · refine ⟨a, by simp, ?_⟩
        intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyt
        · exact Nat.le_refl _
        · exact Nat.le_trans hax (hmin y hyt)
      · refine ⟨x, by simp [hx], ?_⟩
        intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyt
        · omega
        · exact hmin y hyt
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hyt
      · exact Nat.le_refl _
      · exact absurd ⟨y, hyt⟩ ht

private lemma exists_least_nat {P : Nat → Prop} (h : ∃ t, P t) :
    ∃ t₀, P t₀ ∧ ∀ m < t₀, ¬ P m := by
  obtain ⟨t, ht⟩ := h
  revert ht
  refine Nat.strongRecOn t ?_
  intro t ih ht
  by_cases hlt : ∃ m, m < t ∧ P m
  · obtain ⟨m, hmt, hm⟩ := hlt
    exact ih m hmt hm
  · refine ⟨t, ht, ?_⟩
    intro m hmt hm
    exact hlt ⟨m, hmt, hm⟩

private noncomputable def natMin (P : Nat → Prop) (h : ∃ t, P t) : Nat :=
  Classical.choose (exists_least_nat h)

private lemma natMin_spec {P : Nat → Prop} (h : ∃ t, P t) : P (natMin P h) :=
  (Classical.choose_spec (exists_least_nat h)).1

private lemma natMin_min {P : Nat → Prop} (h : ∃ t, P t) {m : Nat}
    (hm : m < natMin P h) : ¬ P m :=
  (Classical.choose_spec (exists_least_nat h)).2 m hm

private lemma natMin_le {P : Nat → Prop} (h : ∃ t, P t) {m : Nat} (hm : P m) :
    natMin P h ≤ m := by
  by_contra hgt
  exact natMin_min h (by omega) hm

/-! ## Section 2: Executable Local and Ring Semantics -/

/-- Message lane: fast wake lane (1 edge/round) or slow lane (`2^uid` rounds/edge). -/
inductive Lane where
  | fast
  | slow
  deriving DecidableEq, Repr

/-- Physical message transmitted over one clockwise ring edge in one round. -/
structure Msg where
  lane : Lane
  uid : Nat
  deriving DecidableEq, Repr

/-- Pending slow token stored locally at a node.
    `waitLeft` counts remaining silent wait rounds before the sending round:
    `0` means emit `slow uid` on the next active round unless cancelled. -/
structure PendingSlow where
  uid : Nat
  waitLeft : Nat
  deriving DecidableEq, Repr

/-- Purely local state of a ring node. Contains no ring size, vertex index,
    global time, global start minimum, or future wake schedule. -/
structure NodeState where
  myUid : Nat
  active : Bool
  isStarter : Bool
  minUid : Option Nat
  pending : Option PendingSlow
  elected : Bool
  deriving DecidableEq, Repr

/-- Initial sleeping local state for a node with UID `u`. -/
def initNode (u : Nat) : NodeState :=
  { myUid := u
    active := false
    isStarter := false
    minUid := none
    pending := none
    elected := false }

/-- Advance a locally pending slow token by one round. -/
def tickPending (st : NodeState) : NodeState × Option Msg :=
  match st.pending with
  | none => (st, none)
  | some p =>
    match p.waitLeft with
    | 0 => ({ st with pending := none }, some { lane := Lane.slow, uid := p.uid })
    | w + 1 => ({ st with pending := some { p with waitLeft := w } }, none)

/-- Local transition for an already-active node (external wake signal ignored). -/
def stepActive (st : NodeState) (inMsg : Option Msg) : NodeState × Option Msg :=
  match inMsg with
  | none => tickPending st
  | some m =>
    match st.minUid with
    | none =>
      ({ st with
         minUid := some m.uid
         pending := some { uid := m.uid, waitLeft := period m.uid - 2 } },
       none)
    | some cur =>
      if st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur then
        ({ st with elected := true, pending := none }, none)
      else if m.uid < cur then
        ({ st with
           minUid := some m.uid
           pending := some { uid := m.uid, waitLeft := period m.uid - 2 } },
         none)
      else
        tickPending st

/-- Complete local boundary transition at boundary `t`.
    Processes incoming link message `inMsg` (sent in round `t - 1`, or `none`
    at `t = 0`) and external wake signal `extWake`, returning the post-boundary
    local state and the round-`t` outgoing link message. -/
def stepNode (st : NodeState) (inMsg : Option Msg) (extWake : Bool) :
    NodeState × Option Msg :=
  if st.active = true then
    stepActive st inMsg
  else
    match inMsg with
    | some m =>
      match m.lane with
      | Lane.fast =>
        ({ st with
           active := true
           isStarter := false
           minUid := some m.uid
           pending := none },
         some { lane := Lane.fast, uid := m.uid })
      | Lane.slow =>
        ({ st with
           active := true
           isStarter := false
           minUid := some m.uid
           pending := some { uid := m.uid, waitLeft := period m.uid - 2 } },
         none)
    | none =>
      if extWake = true then
        ({ st with
           active := true
           isStarter := true
           minUid := some st.myUid
           pending := none },
         some { lane := Lane.fast, uid := st.myUid })
      else
        (st, none)

/-- Global ring configuration at boundary `t` (before round `t` executes). -/
structure GlobalState (n : Nat) where
  nodes : Fin n → NodeState
  inMsg : Fin n → Option Msg

/-- Initial ring configuration at boundary `0`: all nodes asleep, all links empty. -/
def initGlobal {n : Nat} (uid : Fin n → Nat) : GlobalState n :=
  { nodes := fun i => initNode (uid i)
    inMsg := fun _ => none }

/-- One synchronous ring round producing the boundary-`(t + 1)` configuration
    and the round-`t` outgoing message on every clockwise edge. -/
def stepGlobal {n : Nat} [NeZero n] (g : GlobalState n) (w : Fin n → Bool) :
    GlobalState n × (Fin n → Option Msg) :=
  let res := fun i => stepNode (g.nodes i) (g.inMsg i) (w i)
  let out := fun i => (res i).2
  ({ nodes := fun i => (res i).1
     inMsg := fun i => out (prev i) },
   out)

/-- Executable trace evaluator: global configuration at boundary `t`. -/
def runState {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool) :
    Nat → GlobalState n
  | 0 => initGlobal uid
  | t + 1 => (stepGlobal (runState uid wake t) (wake t)).1

/-- Physical message transmitted on edge `i → advance i 1` during round `t`. -/
def sentMsg {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)
    (t : Nat) (i : Fin n) : Option Msg :=
  (stepGlobal (runState uid wake t) (wake t)).2 i

def isFastOpt : Option Msg → Bool
  | some m => match m.lane with | Lane.fast => true | Lane.slow => false
  | none => false

def isSlowOpt : Option Msg → Bool
  | some m => match m.lane with | Lane.slow => true | Lane.fast => false
  | none => false

/-- Projection of a physical edge slot onto the fast-lane tagged slot. -/
def fastSlot : Option Msg → Option Nat
  | some { lane := Lane.fast, uid := u } => some u
  | _ => none

/-- Projection of a physical edge slot onto the slow-lane tagged slot. -/
def slowSlot : Option Msg → Option Nat
  | some { lane := Lane.slow, uid := u } => some u
  | _ => none

/-- Total physical fast-lane sends over rounds `0, 1, ..., T - 1`. -/
def fastSendCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)
    (T : Nat) : Nat :=
  (Finset.range T).sum (fun t =>
    (Finset.univ : Finset (Fin n)).sum (fun i =>
      if isFastOpt (sentMsg uid wake t i) = true then 1 else 0))

/-- Total physical slow-lane sends over rounds `0, 1, ..., T - 1`. -/
def slowSendCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)
    (T : Nat) : Nat :=
  (Finset.range T).sum (fun t =>
    (Finset.univ : Finset (Fin n)).sum (fun i =>
      if isSlowOpt (sentMsg uid wake t i) = true then 1 else 0))

/-- Total physical sends (fast or slow) over rounds `0, 1, ..., T - 1`. -/
def totalSendCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)
    (T : Nat) : Nat :=
  (Finset.range T).sum (fun t =>
    (Finset.univ : Finset (Fin n)).sum (fun i =>
      if (sentMsg uid wake t i).isSome = true then 1 else 0))

@[simp] lemma runState_zero_nodes {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (i : Fin n) :
    (runState uid wake 0).nodes i = initNode (uid i) := rfl

@[simp] lemma runState_zero_inMsg {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (i : Fin n) :
    (runState uid wake 0).inMsg i = none := rfl

lemma runState_succ_nodes {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (t : Nat) (i : Fin n) :
    (runState uid wake (t + 1)).nodes i =
      (stepNode ((runState uid wake t).nodes i) ((runState uid wake t).inMsg i) (wake t i)).1 :=
  rfl

lemma sentMsg_eq {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (t : Nat) (i : Fin n) :
    sentMsg uid wake t i =
      (stepNode ((runState uid wake t).nodes i) ((runState uid wake t).inMsg i) (wake t i)).2 :=
  rfl

lemma runState_succ_inMsg {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (t : Nat) (i : Fin n) :
    (runState uid wake (t + 1)).inMsg i = sentMsg uid wake t (prev i) := rfl

lemma runState_succ_inMsg_advance {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (wake : Nat → Fin n → Bool) (t : Nat) (i : Fin n) :
    (runState uid wake (t + 1)).inMsg (advance i 1) = sentMsg uid wake t i := by
  rw [runState_succ_inMsg, advance_one_prev]

/-! ## Section 3: Factored Fast-Lane Component -/

/-- Local state of the factored fast wake-up component. -/
structure FastState where
  active : Bool
  isStarter : Bool
  deriving DecidableEq, Repr

def initFastNode : FastState :=
  { active := false, isStarter := false }

/-- Purely local transition of the fast wake-up component. -/
def stepFastNode (st : FastState) (inFast : Option Nat) (extWake : Bool) (myUid : Nat) :
    FastState × Option Nat :=
  if st.active = true then
    (st, none)
  else
    match inFast with
    | some u => ({ active := true, isStarter := false }, some u)
    | none =>
      if extWake = true then
        ({ active := true, isStarter := true }, some myUid)
      else
        (st, none)

structure GlobalFastState (n : Nat) where
  nodes : Fin n → FastState
  inFast : Fin n → Option Nat

def initGlobalFast (n : Nat) : GlobalFastState n :=
  { nodes := fun _ => initFastNode
    inFast := fun _ => none }

def stepGlobalFast {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (g : GlobalFastState n) (w : Fin n → Bool) :
    GlobalFastState n × (Fin n → Option Nat) :=
  let res := fun i => stepFastNode (g.nodes i) (g.inFast i) (w i) (uid i)
  let out := fun i => (res i).2
  ({ nodes := fun i => (res i).1
     inFast := fun i => out (prev i) },
   out)

def runFastState {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool) :
    Nat → GlobalFastState n
  | 0 => initGlobalFast n
  | t + 1 => (stepGlobalFast uid (runFastState uid wake t) (wake t)).1

def sentFastMsg {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)
    (t : Nat) (i : Fin n) : Option Nat :=
  (stepGlobalFast uid (runFastState uid wake t) (wake t)).2 i

/-! ## Section 4: Local and Reachable Structural Invariants -/

section Structural

lemma tickPending_myUid (st : NodeState) : (tickPending st).1.myUid = st.myUid := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_active (st : NodeState) : (tickPending st).1.active = st.active := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_isStarter (st : NodeState) : (tickPending st).1.isStarter = st.isStarter := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_minUid (st : NodeState) : (tickPending st).1.minUid = st.minUid := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_elected (st : NodeState) : (tickPending st).1.elected = st.elected := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_not_fast (st : NodeState) : isFastOpt (tickPending st).2 = false := by
  unfold tickPending
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw <;> rfl

lemma tickPending_out_slow (st : NodeState) {m : Msg}
    (hm : (tickPending st).2 = some m) :
    m.lane = Lane.slow ∧ st.pending = some { uid := m.uid, waitLeft := 0 } := by
  unfold tickPending at hm
  cases hp : st.pending with
  | none => simp [hp] at hm
  | some p =>
    rcases p with ⟨pu, pw⟩
    cases pw with
    | zero =>
      simp [hp] at hm
      subst hm
      exact ⟨rfl, rfl⟩
    | succ w => simp [hp] at hm

lemma stepActive_myUid (st : NodeState) (inMsg : Option Msg) :
    (stepActive st inMsg).1.myUid = st.myUid := by
  unfold stepActive
  cases inMsg with
  | none => exact tickPending_myUid st
  | some m =>
    cases hmin : st.minUid with
    | none => rfl
    | some cur =>
      by_cases he : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
      · simp only [ite_eq_left he]
      · by_cases hlt : m.uid < cur
        · simp [he, hlt]
        · simp [he, hlt, tickPending_myUid]

lemma stepActive_active (st : NodeState) (inMsg : Option Msg) :
    (stepActive st inMsg).1.active = st.active := by
  unfold stepActive
  cases inMsg with
  | none => exact tickPending_active st
  | some m =>
    cases hmin : st.minUid with
    | none => rfl
    | some cur =>
      by_cases he : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
      · simp only [ite_eq_left he]
      · by_cases hlt : m.uid < cur
        · simp [he, hlt]
        · simp [he, hlt, tickPending_active]

lemma stepActive_isStarter (st : NodeState) (inMsg : Option Msg) :
    (stepActive st inMsg).1.isStarter = st.isStarter := by
  unfold stepActive
  cases inMsg with
  | none => exact tickPending_isStarter st
  | some m =>
    cases hmin : st.minUid with
    | none => rfl
    | some cur =>
      by_cases he : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
      · simp only [ite_eq_left he]
      · by_cases hlt : m.uid < cur
        · simp [he, hlt]
        · simp [he, hlt, tickPending_isStarter]

lemma stepActive_elected_mono (st : NodeState) (inMsg : Option Msg)
    (he : st.elected = true) : (stepActive st inMsg).1.elected = true := by
  unfold stepActive
  cases inMsg with
  | none => rw [tickPending_elected]; exact he
  | some m =>
    cases hmin : st.minUid with
    | none => exact he
    | some cur =>
      by_cases h1 : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
      · simp only [ite_eq_left h1]
      · by_cases h2 : m.uid < cur
        · simp [h1, h2, he]
        · simp [h1, h2, tickPending_elected, he]

lemma stepActive_not_fast (st : NodeState) (inMsg : Option Msg) :
    isFastOpt (stepActive st inMsg).2 = false := by
  unfold stepActive
  cases inMsg with
  | none => exact tickPending_not_fast st
  | some m =>
    cases hmin : st.minUid with
    | none => rfl
    | some cur =>
      by_cases h1 : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
      · simp only [ite_eq_left h1, isFastOpt]
      · by_cases h2 : m.uid < cur
        · simp [h1, h2, isFastOpt]
        · simp [h1, h2, tickPending_not_fast]

lemma stepActive_out_slow (st : NodeState) (inMsg : Option Msg) {m : Msg}
    (hm : (stepActive st inMsg).2 = some m) :
    m.lane = Lane.slow ∧ st.pending = some { uid := m.uid, waitLeft := 0 } := by
  unfold stepActive at hm
  cases inMsg with
  | none => exact tickPending_out_slow st hm
  | some msg =>
    cases hmin : st.minUid with
    | none => simp [hmin] at hm
    | some cur =>
      by_cases h1 : st.isStarter = true ∧ msg.uid = st.myUid ∧ msg.uid ≤ cur
      · simp only [hmin, ite_eq_left h1] at hm
        contradiction
      · by_cases h2 : msg.uid < cur
        · simp [hmin, h1, h2] at hm
        · simp [hmin, h1, h2] at hm
          exact tickPending_out_slow st hm

/-- An already-active node completely ignores external wake signals. -/
theorem stepNode_late_wake_ignored (st : NodeState) (inMsg : Option Msg)
    (hact : st.active = true) :
    stepNode st inMsg true = stepNode st inMsg false := by
  simp [stepNode, hact]

variable {n : Nat} [NeZero n] (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)

lemma runState_myUid (t : Nat) (i : Fin n) :
    ((runState uid wake t).nodes i).myUid = uid i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runState_succ_nodes]
    unfold stepNode
    by_cases hact : ((runState uid wake t).nodes i).active = true
    · simp [hact, stepActive_myUid, ih]
    · simp only [hact]
      cases hm : (runState uid wake t).inMsg i with
      | none =>
        by_cases hw : wake t i = true <;> simp [hw, ih]
      | some m =>
        rcases m with ⟨ml, mu⟩
        cases ml <;> simp [ih]

lemma runState_active_mono (t : Nat) (i : Fin n)
    (h : ((runState uid wake t).nodes i).active = true) :
    ((runState uid wake (t + 1)).nodes i).active = true := by
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left h, stepActive_active, h]

lemma runState_active_mono_le {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (i : Fin n)
    (h : ((runState uid wake t₁).nodes i).active = true) :
    ((runState uid wake t₂).nodes i).active = true := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact h
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact h
    · exact runState_active_mono uid wake t₂ i (ih (by omega))

lemma runState_isStarter_persistent (t : Nat) (i : Fin n)
    (h : ((runState uid wake t).nodes i).active = true) :
    ((runState uid wake (t + 1)).nodes i).isStarter =
      ((runState uid wake t).nodes i).isStarter := by
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left h, stepActive_isStarter]

lemma runState_isStarter_persistent_le {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (i : Fin n)
    (h : ((runState uid wake t₁).nodes i).active = true) :
    ((runState uid wake t₂).nodes i).isStarter =
      ((runState uid wake t₁).nodes i).isStarter := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; rfl
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; rfl
    · have hlt : t₁ ≤ t₂ := by omega
      have hact2 := runState_active_mono_le uid wake hlt i h
      rw [runState_isStarter_persistent uid wake t₂ i hact2, ih hlt]

lemma runState_elected_mono (t : Nat) (i : Fin n)
    (h : ((runState uid wake t).nodes i).elected = true) :
    ((runState uid wake (t + 1)).nodes i).elected = true := by
  rw [runState_succ_nodes]
  unfold stepNode
  by_cases hact : ((runState uid wake t).nodes i).active = true
  · simp [hact, stepActive_elected_mono _ _ h]
  · simp only [hact]
    cases hm : (runState uid wake t).inMsg i with
    | none =>
      by_cases hw : wake t i = true <;> simp [hw, h]
    | some m =>
      rcases m with ⟨ml, mu⟩
      cases ml <;> simp [h]

lemma runState_elected_mono_le {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (i : Fin n)
    (h : ((runState uid wake t₁).nodes i).elected = true) :
    ((runState uid wake t₂).nodes i).elected = true := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact h
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact h
    · exact runState_elected_mono uid wake t₂ i (ih (by omega))

/-- Combined local well-formedness invariant on every reachable node state. -/
lemma runState_local_wf (t : Nat) (i : Fin n) :
    let st := (runState uid wake t).nodes i
    (st.active = false →
      st.isStarter = false ∧ st.minUid = none ∧ st.pending = none ∧ st.elected = false) ∧
    (st.active = true → ∃ c, st.minUid = some c) ∧
    (∀ p, st.pending = some p → st.active = true ∧ st.minUid = some p.uid) ∧
    (st.isStarter = true → ∀ c, st.minUid = some c → c ≤ uid i) ∧
    (st.elected = true → st.isStarter = true) := by
  induction t with
  | zero =>
    simp [initNode]
  | succ t ih =>
    dsimp only at ih ⊢
    obtain ⟨hasleep, hactMin, hpend, hstartMin, helect⟩ := ih
    have hmy : ((runState uid wake t).nodes i).myUid = uid i := runState_myUid uid wake t i
    rw [runState_succ_nodes]
    set st := (runState uid wake t).nodes i
    set inM := (runState uid wake t).inMsg i
    unfold stepNode
    by_cases hact : st.active = true
    · simp only [hact, ↓reduceIte]
      obtain ⟨cur, hcur⟩ := hactMin hact
      unfold stepActive
      cases inM with
      | none =>
        have ha' : (tickPending st).1.active = true := by rw [tickPending_active]; exact hact
        have hm' : (tickPending st).1.minUid = some cur := by rw [tickPending_minUid]; exact hcur
        have hs' : (tickPending st).1.isStarter = st.isStarter := tickPending_isStarter st
        have he' : (tickPending st).1.elected = st.elected := tickPending_elected st
        refine ⟨fun h => by simp [ha'] at h, fun _ => ⟨cur, hm'⟩, ?_, ?_, ?_⟩
        · intro p hp
          unfold tickPending at hp
          cases hstP : st.pending with
          | none => simp [hstP] at hp
          | some q =>
            rcases q with ⟨qu, qw⟩
            cases qw with
            | zero => simp [hstP] at hp
            | succ w =>
              simp [hstP] at hp
              subst hp
              have ⟨_, hqmin⟩ := hpend _ hstP
              rw [hm', ← hcur]
              exact ⟨ha', hqmin⟩
        · intro hs c hc
          rw [hs'] at hs
          rw [hm'] at hc
          exact hstartMin hs c (hcur.trans hc)
        · intro he
          rw [he'] at he
          rw [hs']
          exact helect he
      | some m =>
        simp only [hcur]
        by_cases h1 : st.isStarter = true ∧ m.uid = st.myUid ∧ m.uid ≤ cur
        · simp only [ite_eq_left h1]
          refine ⟨fun h => by simp [hact] at h, fun _ => ⟨cur, rfl⟩, ?_, ?_, ?_⟩
          · intro p hp; simp at hp
          · intro hs c hc; exact hstartMin hs c (hcur.trans hc)
          · intro _; exact h1.1
        · by_cases h2 : m.uid < cur
          · simp only [h1, h2, ↓reduceIte]
            refine ⟨fun h => by simp [hact] at h, fun _ => ⟨m.uid, rfl⟩, ?_, ?_, ?_⟩
            · intro p hp; simp at hp; subst hp; exact ⟨hact, rfl⟩
            · intro hs c hc
              simp at hc; subst hc
              have hcurLe := hstartMin hs cur hcur
              omega
            · intro he; exact helect he
          · simp only [h1, h2, ↓reduceIte]
            have ha' : (tickPending st).1.active = true := by rw [tickPending_active]; exact hact
            have hm' : (tickPending st).1.minUid = some cur := by rw [tickPending_minUid]; exact hcur
            have hs' : (tickPending st).1.isStarter = st.isStarter := tickPending_isStarter st
            have he' : (tickPending st).1.elected = st.elected := tickPending_elected st
            refine ⟨fun h => by simp [ha'] at h, fun _ => ⟨cur, hm'⟩, ?_, ?_, ?_⟩
            · intro p hp
              unfold tickPending at hp
              cases hstP : st.pending with
              | none => simp [hstP] at hp
              | some q =>
                rcases q with ⟨qu, qw⟩
                cases qw with
                | zero => simp [hstP] at hp
                | succ w =>
                  simp [hstP] at hp
                  subst hp
                  have ⟨_, hqmin⟩ := hpend _ hstP
                  rw [hm', ← hcur]
                  exact ⟨ha', hqmin⟩
            · intro hs c hc
              rw [hs'] at hs
              rw [hm'] at hc
              exact hstartMin hs c (hcur.trans hc)
            · intro he
              rw [he'] at he
              rw [hs']
              exact helect he
    · have hactF : st.active = false := by
        cases h : st.active
        · rfl
        · exact absurd h hact
      obtain ⟨hsF, hminN, hpendN, helectF⟩ := hasleep hactF
      simp only [hact]
      cases inM with
      | none =>
        by_cases hw : wake t i = true
        · simp only [hw, ↓reduceIte]
          refine ⟨fun h => by simp at h, fun _ => ⟨st.myUid, rfl⟩, ?_, ?_, ?_⟩
          · intro p hp; simp at hp
          · intro _ c hc; simp at hc; subst hc; omega
          · intro he; simp [helectF] at he
        · simp only [hw]
          exact ⟨hasleep, hactMin, hpend, hstartMin, helect⟩
      | some m =>
        rcases m with ⟨ml, mu⟩
        cases ml with
        | fast =>
          simp only []
          refine ⟨fun h => by simp at h, fun _ => ⟨mu, rfl⟩, ?_, ?_, ?_⟩
          · intro p hp; simp at hp
          · intro hs; simp at hs
          · intro he; simp [helectF] at he
        | slow =>
          simp only []
          refine ⟨fun h => by simp at h, fun _ => ⟨mu, rfl⟩, ?_, ?_, ?_⟩
          · intro p hp; simp at hp; subst hp; exact ⟨rfl, rfl⟩
          · intro hs; simp at hs
          · intro he; simp [helectF] at he

lemma runState_asleep_fields (t : Nat) (i : Fin n)
    (h : ((runState uid wake t).nodes i).active = false) :
    ((runState uid wake t).nodes i).isStarter = false ∧
    ((runState uid wake t).nodes i).minUid = none ∧
    ((runState uid wake t).nodes i).pending = none ∧
    ((runState uid wake t).nodes i).elected = false :=
  (runState_local_wf uid wake t i).1 h

lemma runState_active_minUid (t : Nat) (i : Fin n)
    (h : ((runState uid wake t).nodes i).active = true) :
    ∃ c, ((runState uid wake t).nodes i).minUid = some c :=
  (runState_local_wf uid wake t i).2.1 h

lemma runState_pending_minUid (t : Nat) (i : Fin n) {p : PendingSlow}
    (h : ((runState uid wake t).nodes i).pending = some p) :
    ((runState uid wake t).nodes i).active = true ∧
    ((runState uid wake t).nodes i).minUid = some p.uid :=
  (runState_local_wf uid wake t i).2.2.1 p h

lemma runState_starter_minUid_le (t : Nat) (i : Fin n)
    (hs : ((runState uid wake t).nodes i).isStarter = true) {c : Nat}
    (hc : ((runState uid wake t).nodes i).minUid = some c) :
    c ≤ uid i :=
  (runState_local_wf uid wake t i).2.2.2.1 hs c hc

lemma runState_elected_imp_starter (t : Nat) (i : Fin n)
    (he : ((runState uid wake t).nodes i).elected = true) :
    ((runState uid wake t).nodes i).isStarter = true :=
  (runState_local_wf uid wake t i).2.2.2.2 he

lemma runState_starter_imp_active (t : Nat) (i : Fin n)
    (hs : ((runState uid wake t).nodes i).isStarter = true) :
    ((runState uid wake t).nodes i).active = true := by
  cases h : ((runState uid wake t).nodes i).active
  · have := (runState_asleep_fields uid wake t i h).1
    simp [this] at hs
  · rfl

/-- Non-starters can never elect. -/
theorem nonstarter_never_elected (t : Nat) (i : Fin n)
    (hns : ((runState uid wake t).nodes i).isStarter = false) :
    ((runState uid wake t).nodes i).elected = false := by
  cases he : ((runState uid wake t).nodes i).elected
  · rfl
  · have := runState_elected_imp_starter uid wake t i he
    simp [hns] at this

/-- Retroactive starts are impossible: once active as a non-starter, a node remains
    a non-starter forever regardless of later external wake signals. -/
theorem no_retroactive_start {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (i : Fin n)
    (hact : ((runState uid wake t₁).nodes i).active = true)
    (hns : ((runState uid wake t₁).nodes i).isStarter = false) :
    ((runState uid wake t₂).nodes i).isStarter = false := by
  rw [runState_isStarter_persistent_le uid wake hle i hact, hns]

/-- Observed minimum UID at an active node is non-increasing over time. -/
lemma runState_minUid_antitone (t : Nat) (i : Fin n) {c₁ c₂ : Nat}
    (h1 : ((runState uid wake t).nodes i).minUid = some c₁)
    (h2 : ((runState uid wake (t + 1)).nodes i).minUid = some c₂) :
    c₂ ≤ c₁ := by
  have hact : ((runState uid wake t).nodes i).active = true := by
    cases ha : ((runState uid wake t).nodes i).active
    · have := (runState_asleep_fields uid wake t i ha).2.1
      simp [this] at h1
    · rfl
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left hact] at h2
  unfold stepActive at h2
  cases hm : (runState uid wake t).inMsg i with
  | none =>
    simp [hm, tickPending_minUid, h1] at h2
    omega
  | some m =>
    simp only [hm, h1] at h2
    by_cases he : ((runState uid wake t).nodes i).isStarter = true ∧
        m.uid = ((runState uid wake t).nodes i).myUid ∧ m.uid ≤ c₁
    · simp only [ite_eq_left he, Option.some.injEq] at h2
      omega
    · by_cases hlt : m.uid < c₁
      · simp [he, hlt] at h2
        omega
      · simp [he, hlt, tickPending_minUid, h1] at h2
        omega

lemma runState_minUid_le_step (t : Nat) (i : Fin n) {u : Nat}
    (h : ∃ c, ((runState uid wake t).nodes i).minUid = some c ∧ c ≤ u) :
    ∃ c', ((runState uid wake (t + 1)).nodes i).minUid = some c' ∧ c' ≤ u := by
  obtain ⟨c, hc, hcu⟩ := h
  have hact : ((runState uid wake t).nodes i).active = true := by
    cases ha : ((runState uid wake t).nodes i).active
    · have := (runState_asleep_fields uid wake t i ha).2.1
      simp [this] at hc
    · rfl
  have hact' := runState_active_mono uid wake t i hact
  obtain ⟨c', hc'⟩ := runState_active_minUid uid wake (t + 1) i hact'
  exact ⟨c', hc', Nat.le_trans (runState_minUid_antitone uid wake t i hc hc') hcu⟩

/-- Key 3-part inductive invariant coupling fast propagation and slow emission:
    1. No slow message ever arrives at an inactive node.
    2. Every active node either has an active clockwise neighbor or a fast
       message currently in flight to that neighbor.
    3. Every node holding a pending slow token already has an active clockwise
       neighbor. -/
lemma runState_invActive (t : Nat) :
    (∀ i m, (runState uid wake t).inMsg i = some m → m.lane = Lane.slow →
      ((runState uid wake t).nodes i).active = true) ∧
    (∀ i, ((runState uid wake t).nodes i).active = true →
      ((runState uid wake t).nodes (advance i 1)).active = true ∨
      ∃ u, (runState uid wake t).inMsg (advance i 1) = some { lane := Lane.fast, uid := u }) ∧
    (∀ i p, ((runState uid wake t).nodes i).pending = some p →
      ((runState uid wake t).nodes (advance i 1)).active = true) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i m hm; simp at hm
    · intro i h; simp [initNode] at h
    · intro i p hp; simp [initNode] at hp
  | succ t ih =>
    obtain ⟨hNoSlow, hSpread, hPendAct⟩ := ih
    have hNextActOfSpread : ∀ i, ((runState uid wake t).nodes i).active = true →
        ((runState uid wake (t + 1)).nodes (advance i 1)).active = true := by
      intro i hi
      rcases hSpread i hi with h1 | ⟨u, h2⟩
      · exact runState_active_mono uid wake t (advance i 1) h1
      · rw [runState_succ_nodes]
        unfold stepNode
        by_cases ha : ((runState uid wake t).nodes (advance i 1)).active = true
        · simp [ha, stepActive_active]
        · simp [ha, h2]
    refine ⟨?_, ?_, ?_⟩
    · intro j m hm hlane
      rw [runState_succ_inMsg, sentMsg_eq] at hm
      set i := prev j
      have hij : advance i 1 = j := advance_prev_one j
      by_cases hact : ((runState uid wake t).nodes i).active = true
      · rw [stepNode.eq_def, ite_eq_left hact] at hm
        have ⟨_, hpi⟩ := stepActive_out_slow _ _ hm
        have hjAct : ((runState uid wake t).nodes j).active = true := by
          rw [← hij]
          exact hPendAct i _ hpi
        exact runState_active_mono uid wake t j hjAct
      · exfalso
        rw [stepNode.eq_def, ite_eq_right hact] at hm
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hw : wake t i = true
          · simp [hin, hw] at hm
            rw [← hm] at hlane
            simp at hlane
          · simp [hin, hw] at hm
        | some m0 =>
          rcases m0 with ⟨ml, mu⟩
          cases ml with
          | fast =>
            simp [hin] at hm
            rw [← hm] at hlane
            simp at hlane
          | slow =>
            simp [hin] at hm
    · intro i hi
      by_cases hact : ((runState uid wake t).nodes i).active = true
      · exact Or.inl (hNextActOfSpread i hact)
      · right
        rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hact] at hi
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hw : wake t i = true
          · refine ⟨((runState uid wake t).nodes i).myUid, ?_⟩
            rw [runState_succ_inMsg_advance, sentMsg_eq, stepNode.eq_def, ite_eq_right hact, hin, ite_eq_left hw]
          · simp [hin, hw] at hi
            exact absurd hi hact
        | some m0 =>
          rcases m0 with ⟨ml, mu⟩
          cases ml with
          | fast =>
            refine ⟨mu, ?_⟩
            rw [runState_succ_inMsg_advance, sentMsg_eq, stepNode.eq_def, ite_eq_right hact, hin]
          | slow =>
            have := hNoSlow i { lane := Lane.slow, uid := mu } hin rfl
            exact absurd this hact
    · intro i p hp
      by_cases hact : ((runState uid wake t).nodes i).active = true
      · exact hNextActOfSpread i hact
      · exfalso
        have hactF : ((runState uid wake t).nodes i).active = false := by
          cases ha : ((runState uid wake t).nodes i).active
          · rfl
          · exact absurd ha hact
        rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hact] at hp
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hw : wake t i = true
          · simp [hin, hw] at hp
          · simp [hin, hw] at hp
            have := (runState_asleep_fields uid wake t i hactF).2.2.1
            simp [this] at hp
        | some m0 =>
          rcases m0 with ⟨ml, mu⟩
          cases ml with
          | fast => simp [hin] at hp
          | slow =>
            have := hNoSlow i { lane := Lane.slow, uid := mu } hin rfl
            exact absurd this hact

/-- On every reachable state, no slow message ever arrives at an inactive node. -/
theorem no_slow_arrival_at_asleep (t : Nat) (i : Fin n) {m : Msg}
    (hm : (runState uid wake t).inMsg i = some m) (hlane : m.lane = Lane.slow) :
    ((runState uid wake t).nodes i).active = true :=
  (runState_invActive uid wake t).1 i m hm hlane

/-- On every reachable state, a node sends a fast message in round `t` if and only
    if it transitions from inactive at boundary `t` to active at boundary `t + 1`. -/
theorem fast_send_iff_activate (t : Nat) (i : Fin n) :
    isFastOpt (sentMsg uid wake t i) = true ↔
      ((runState uid wake t).nodes i).active = false ∧
      ((runState uid wake (t + 1)).nodes i).active = true := by
  constructor
  · intro hf
    rw [sentMsg_eq] at hf
    by_cases hact : ((runState uid wake t).nodes i).active = true
    · rw [stepNode.eq_def, ite_eq_left hact] at hf
      rw [stepActive_not_fast] at hf
      simp at hf
    · have hactF : ((runState uid wake t).nodes i).active = false := by
        cases ha : ((runState uid wake t).nodes i).active
        · rfl
        · exact absurd ha hact
      refine ⟨hactF, ?_⟩
      rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hact]
      rw [stepNode.eq_def, ite_eq_right hact] at hf
      cases hin : (runState uid wake t).inMsg i with
      | none =>
        by_cases hw : wake t i = true
        · simp [hw]
        · simp [hin, hw, isFastOpt] at hf
      | some m0 =>
        rcases m0 with ⟨ml, mu⟩
        cases ml with
        | fast => simp
        | slow => simp [hin, isFastOpt] at hf
  · rintro ⟨hF, hT⟩
    have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hF]
    rw [sentMsg_eq, stepNode.eq_def, ite_eq_right hnotT]
    rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT] at hT
    cases hin : (runState uid wake t).inMsg i with
    | none =>
      by_cases hw : wake t i = true
      · simp [hw, isFastOpt]
      · simp [hin, hw, hF] at hT
    | some m0 =>
      rcases m0 with ⟨ml, mu⟩
      cases ml with
      | fast => simp [isFastOpt]
      | slow =>
        have := no_slow_arrival_at_asleep uid wake t i hin rfl
        simp [hF] at this

/-- Every edge transmits at most one fast message across the entire infinite run. -/
theorem at_most_one_fast_send_per_edge (i : Fin n) {t₁ t₂ : Nat}
    (h1 : isFastOpt (sentMsg uid wake t₁ i) = true)
    (h2 : isFastOpt (sentMsg uid wake t₂ i) = true) : t₁ = t₂ := by
  obtain ⟨h1F, h1T⟩ := (fast_send_iff_activate uid wake t₁ i).mp h1
  obtain ⟨h2F, h2T⟩ := (fast_send_iff_activate uid wake t₂ i).mp h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := runState_active_mono_le uid wake (by omega : t₁ + 1 ≤ t₂) i h1T
    simp [h2F] at this
  · have := runState_active_mono_le uid wake (by omega : t₂ + 1 ≤ t₁) i h2T
    simp [h1F] at this

/-- Fast and slow tagged slots are mutually exclusive on every edge in every round,
    and an asleep node holds no pending slow token. -/
theorem fast_slow_slots_exclusive (t : Nat) (i : Fin n) :
    ¬ (fastSlot (sentMsg uid wake t i) ≠ none ∧ slowSlot (sentMsg uid wake t i) ≠ none) := by
  cases sentMsg uid wake t i with
  | none => simp [fastSlot, slowSlot]
  | some m =>
    rcases m with ⟨ml, mu⟩
    cases ml <;> simp [fastSlot, slowSlot]

/-- Equivalence of the factored fast wake-up component with the full protocol
    evaluator: at every boundary `t` and vertex `i`, activation, starter status,
    and fast-lane link messages coincide identically. -/
theorem fast_factoring_equiv (t : Nat) :
    (∀ i, (runFastState uid wake t).nodes i =
      { active := ((runState uid wake t).nodes i).active
        isStarter := ((runState uid wake t).nodes i).isStarter }) ∧
    (∀ i, (runFastState uid wake t).inFast i = fastSlot ((runState uid wake t).inMsg i)) := by
  induction t with
  | zero =>
    constructor <;> intro i <;> rfl
  | succ t ih =>
    obtain ⟨ihN, ihM⟩ := ih
    have hstep : ∀ i,
        stepFastNode ((runFastState uid wake t).nodes i)
          ((runFastState uid wake t).inFast i) (wake t i) (uid i) =
        ({ active := ((runState uid wake (t + 1)).nodes i).active
           isStarter := ((runState uid wake (t + 1)).nodes i).isStarter },
         fastSlot (sentMsg uid wake t i)) := by
      intro i
      rw [ihN i, ihM i, runState_succ_nodes, sentMsg_eq]
      have hmy := runState_myUid uid wake t i
      unfold stepFastNode stepNode
      by_cases hact : ((runState uid wake t).nodes i).active = true
      · simp only [hact, ↓reduceIte]
        have hf : isFastOpt (stepActive ((runState uid wake t).nodes i)
            ((runState uid wake t).inMsg i)).2 = false := stepActive_not_fast _ _
        have hfs : fastSlot (stepActive ((runState uid wake t).nodes i)
            ((runState uid wake t).inMsg i)).2 = none := by
          cases hm : (stepActive ((runState uid wake t).nodes i)
              ((runState uid wake t).inMsg i)).2 with
          | none => rfl
          | some m =>
            rcases m with ⟨ml, mu⟩
            cases ml with
            | fast => simp [hm, isFastOpt] at hf
            | slow => rfl
        rw [stepActive_active, stepActive_isStarter, hfs, hact]
      · simp only [hact]
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hw : wake t i = true
          · simp [fastSlot, hw, hmy]
          · simp [fastSlot, hw, Bool.eq_false_of_not_eq_true hact]
        | some m =>
          rcases m with ⟨ml, mu⟩
          cases ml with
          | fast => simp [fastSlot]
          | slow =>
            have := no_slow_arrival_at_asleep uid wake t i hin rfl
            exact absurd this hact
    refine ⟨?_, ?_⟩
    · intro i
      change (stepFastNode ((runFastState uid wake t).nodes i)
        ((runFastState uid wake t).inFast i) (wake t i) (uid i)).1 = _
      rw [hstep i]
    · intro i
      change (stepFastNode ((runFastState uid wake t).nodes (prev i))
        ((runFastState uid wake t).inFast (prev i)) (wake t (prev i)) (uid (prev i))).2 = _
      rw [hstep (prev i), runState_succ_inMsg]

theorem sentFastMsg_eq_fastSlot (t : Nat) (i : Fin n) :
    sentFastMsg uid wake t i = fastSlot (sentMsg uid wake t i) := by
  have h := (fast_factoring_equiv uid wake (t + 1)).2 (advance i 1)
  change sentFastMsg uid wake t (prev (advance i 1)) =
    fastSlot (sentMsg uid wake t (prev (advance i 1))) at h
  rw [advance_one_prev] at h
  exact h

/-- Unconditional fast send bound: over any prefix `T` and any wake schedule,
    at most `n` fast messages are sent. -/
theorem fastSendCount_le_n (T : Nat) : fastSendCount uid wake T ≤ n := by
  unfold fastSendCount
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin n,
      (Finset.range T).sum (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) ≤ 1 := by
    intro i
    by_cases hex : ∃ t ∈ Finset.range T, isFastOpt (sentMsg uid wake t i) = true
    · obtain ⟨t₀, ht₀, hfast₀⟩ := hex
      have heq : (Finset.range T).sum
          (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) =
          (Finset.range T).sum (fun t => if t = t₀ then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases hteq : t = t₀
        · subst hteq; simp [hfast₀]
        · have hnf : isFastOpt (sentMsg uid wake t i) ≠ true := fun hf =>
            hteq (at_most_one_fast_send_per_edge uid wake i hf hfast₀)
          simp [hteq, hnf]
      rw [heq, finset_sum_ite_eq]
      simp [ht₀]
    · have hz : (Finset.range T).sum
          (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have hnf : ¬ isFastOpt (sentMsg uid wake t i) = true := fun hf => hex ⟨t, ht, hf⟩
        simp [hnf]
      omega
  calc
    (Finset.univ : Finset (Fin n)).sum
        (fun i => (Finset.range T).sum
          (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0))
      ≤ (Finset.univ : Finset (Fin n)).sum (fun _ => (1 : Nat)) :=
        Finset.sum_le_sum (fun i _ => h1 i)
    _ = n := by simp; rfl

/-! ### General Observability: Precedence, Ties, Late Signals, and Initial Silence -/

/-- Same-boundary incoming message takes strict precedence over an external wake
    signal at an inactive node: the node becomes a non-starter (persistently). -/
theorem same_boundary_msg_overrides_wake (t : Nat) (i : Fin n) {m : Msg}
    (hasleep : ((runState uid wake t).nodes i).active = false)
    (hin : (runState uid wake t).inMsg i = some m) :
    ((runState uid wake (t + 1)).nodes i).active = true ∧
    ((runState uid wake (t + 1)).nodes i).isStarter = false := by
  have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hasleep]
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin]
  rcases m with ⟨ml, mu⟩
  cases ml <;> simp

/-- Simultaneous external wake signals on distinct inactive nodes with empty
    incoming links make both nodes starters at the same boundary. -/
theorem simultaneous_wake_both_starters (t : Nat) (i j : Fin n)
    (hiA : ((runState uid wake t).nodes i).active = false)
    (hjA : ((runState uid wake t).nodes j).active = false)
    (hiM : (runState uid wake t).inMsg i = none)
    (hjM : (runState uid wake t).inMsg j = none)
    (hiW : wake t i = true) (hjW : wake t j = true) :
    ((runState uid wake (t + 1)).nodes i).isStarter = true ∧
    ((runState uid wake (t + 1)).nodes j).isStarter = true := by
  have hni : ¬ ((runState uid wake t).nodes i).active = true := by simp [hiA]
  have hnj : ¬ ((runState uid wake t).nodes j).active = true := by simp [hjA]
  constructor
  · rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hni, hiM, ite_eq_left hiW]
  · rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnj, hjM, ite_eq_left hjW]

/-- An external wake signal at boundary `t` makes a previously inactive node a
    starter iff the node has received no message up to and including boundary `t`. -/
theorem starter_iff_no_prior_msg (t : Nat) (i : Fin n)
    (hasleep : ((runState uid wake t).nodes i).active = false)
    (hw : wake t i = true) :
    ((runState uid wake (t + 1)).nodes i).isStarter = true ↔
      ∀ t' ≤ t, (runState uid wake t').inMsg i = none := by
  have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hasleep]
  constructor
  · intro hs t' ht'
    by_cases heq : t' = t
    · subst heq
      rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT] at hs
      cases hin : (runState uid wake t').inMsg i with
      | none => rfl
      | some m =>
        rcases m with ⟨ml, mu⟩
        cases ml <;> simp [hin] at hs
    · cases hin : (runState uid wake t').inMsg i with
      | none => rfl
      | some m =>
        have hact1 : ((runState uid wake (t' + 1)).nodes i).active = true := by
          by_cases ha : ((runState uid wake t').nodes i).active = true
          · exact runState_active_mono uid wake t' i ha
          · rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right ha, hin]
            rcases m with ⟨ml, mu⟩
            cases ml <;> rfl
        have hactT := runState_active_mono_le uid wake (by omega : t' + 1 ≤ t) i hact1
        simp [hasleep] at hactT
  · intro hnone
    have hin := hnone t (Nat.le_refl t)
    rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin, ite_eq_left hw]

/-- Before any external wake signal occurs, all nodes remain in their initial
    sleeping state, all links remain empty, and no messages are sent. -/
theorem sleep_and_silence_before_wake (w : Nat)
    (hno : ∀ t < w, ∀ i, wake t i = false) :
    (∀ t ≤ w, ∀ i, (runState uid wake t).nodes i = initNode (uid i) ∧
      (runState uid wake t).inMsg i = none) ∧
    (∀ t < w, ∀ i, sentMsg uid wake t i = none) := by
  have hstate : ∀ t ≤ w, ∀ i,
      (runState uid wake t).nodes i = initNode (uid i) ∧
      (runState uid wake t).inMsg i = none := by
    intro t
    induction t with
    | zero =>
      intro _ i
      exact ⟨rfl, rfl⟩
    | succ t ih =>
      intro hle i
      have ht : t < w := by omega
      have hti := ih (by omega) i
      have htp := ih (by omega) (prev i)
      have hwi := hno t ht i
      have hwp := hno t ht (prev i)
      constructor
      · rw [runState_succ_nodes, hti.1, hti.2, hwi]
        rfl
      · rw [runState_succ_inMsg, sentMsg_eq, htp.1, htp.2, hwp]
        rfl
  refine ⟨hstate, ?_⟩
  intro t ht i
  have hti := hstate t (by omega) i
  rw [sentMsg_eq, hti.1, hti.2, hno t ht i]
  rfl

/-- If no wake signal ever arrives, the ring remains asleep and silent forever. -/
theorem silence_of_no_wake (hno : ∀ t i, wake t i = false) (t : Nat) (i : Fin n) :
    (runState uid wake t).nodes i = initNode (uid i) ∧ sentMsg uid wake t i = none := by
  have h := sleep_and_silence_before_wake uid wake (t + 1) (fun t' _ j => hno t' j)
  exact ⟨(h.1 t (by omega) i).1, h.2 t (by omega) i⟩

end Structural

/-! ## Section 5: Ghost Analysis and Main Correctness/Complexity Proofs -/

namespace Analysis

section WithWake

variable {n : Nat} [NeZero n]
variable (uid : Fin n → Nat) (wake : Nat → Fin n → Bool)

/-- Ghost: earliest boundary at which any node receives an external wake signal. -/
noncomputable def firstWake (hw : ∃ t i, wake t i = true) : Nat :=
  natMin (fun t => ∃ i, wake t i = true) hw

omit [NeZero n] in
lemma firstWake_spec (hw : ∃ t i, wake t i = true) :
    ∃ i, wake (firstWake wake hw) i = true :=
  natMin_spec hw

omit [NeZero n] in
lemma firstWake_min (hw : ∃ t i, wake t i = true) {t : Nat}
    (ht : t < firstWake wake hw) (i : Fin n) : wake t i = false := by
  cases h : wake t i
  · rfl
  · exact absurd ⟨i, h⟩ (natMin_min hw ht)

/-- Initial sleep before the first wake boundary. -/
theorem initial_sleep_before_firstWake (hw : ∃ t i, wake t i = true) :
    ∀ t ≤ firstWake wake hw, ∀ i,
      (runState uid wake t).nodes i = initNode (uid i) ∧
      (runState uid wake t).inMsg i = none :=
  (sleep_and_silence_before_wake uid wake (firstWake wake hw)
    (fun _t ht i => firstWake_min wake hw ht i)).1

/-- Complete silence before the first wake round. -/
theorem silence_before_firstWake (hw : ∃ t i, wake t i = true) :
    ∀ t < firstWake wake hw, ∀ i, sentMsg uid wake t i = none :=
  (sleep_and_silence_before_wake uid wake (firstWake wake hw)
    (fun _t ht i => firstWake_min wake hw ht i)).2

lemma active_by_firstWake_add_k (hw : ∃ t i, wake t i = true)
    {a : Fin n} (ha : wake (firstWake wake hw) a = true) :
    ∀ k, ((runState uid wake (firstWake wake hw + k + 1)).nodes (advance a k)).active = true := by
  intro k
  induction k with
  | zero =>
    have h0 := initial_sleep_before_firstWake uid wake hw (firstWake wake hw) (Nat.le_refl _) a
    rw [Nat.add_zero, advance_zero, runState_succ_nodes, h0.1, h0.2, ha]
    rfl
  | succ k ih =>
    have hsp := (runState_invActive uid wake (firstWake wake hw + k + 1)).2.1 (advance a k) ih
    rw [advance_add] at hsp
    have hstep : firstWake wake hw + (k + 1) + 1 = (firstWake wake hw + k + 1) + 1 := by omega
    rw [hstep]
    rcases hsp with hact | ⟨u, hmsg⟩
    · exact runState_active_mono uid wake _ _ hact
    · rw [runState_succ_nodes]
      unfold stepNode
      by_cases h1 : ((runState uid wake (firstWake wake hw + k + 1)).nodes (advance a (k + 1))).active = true
      · simp [h1, stepActive_active]
      · simp [h1, hmsg]

lemma all_active_by_firstWake_add_n (hw : ∃ t i, wake t i = true) (i : Fin n) :
    ((runState uid wake (firstWake wake hw + n)).nodes i).active = true := by
  obtain ⟨a, ha⟩ := firstWake_spec wake hw
  have hk := active_by_firstWake_add_k uid wake hw ha (dist a i)
  rw [advance_dist] at hk
  have hlt := dist_lt a i
  exact runState_active_mono_le uid wake (by omega) i hk

/-- Ghost: unique round `t` at which node `i` transitions from asleep to active. -/
noncomputable def actTime (hw : ∃ t i, wake t i = true) (i : Fin n) : Nat :=
  natMin (fun t => ((runState uid wake (t + 1)).nodes i).active = true)
    ⟨firstWake wake hw + n,
     runState_active_mono uid wake _ i (all_active_by_firstWake_add_n uid wake hw i)⟩

lemma actTime_spec (hw : ∃ t i, wake t i = true) (i : Fin n) :
    ((runState uid wake (actTime uid wake hw i + 1)).nodes i).active = true :=
  natMin_spec (P := fun t => ((runState uid wake (t + 1)).nodes i).active = true) _

lemma actTime_asleep (hw : ∃ t i, wake t i = true) (i : Fin n) :
    ((runState uid wake (actTime uid wake hw i)).nodes i).active = false := by
  cases ht : actTime uid wake hw i with
  | zero => rfl
  | succ t =>
    cases ha : ((runState uid wake (t + 1)).nodes i).active
    · rfl
    · exact absurd ha (natMin_min _ (by omega : t < actTime uid wake hw i))

lemma active_iff_actTime_lt (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n) :
    ((runState uid wake t).nodes i).active = true ↔ actTime uid wake hw i < t := by
  constructor
  · intro h
    cases t with
    | zero => simp [initNode] at h
    | succ t =>
      have hle : actTime uid wake hw i ≤ t := natMin_le _ h
      omega
  · intro hlt
    exact runState_active_mono_le uid wake (by omega : actTime uid wake hw i + 1 ≤ t) i
      (actTime_spec uid wake hw i)

lemma actTime_ge_firstWake (hw : ∃ t i, wake t i = true) (i : Fin n) :
    firstWake wake hw ≤ actTime uid wake hw i := by
  by_contra hlt
  have hle : actTime uid wake hw i + 1 ≤ firstWake wake hw := by omega
  have hsleep := (initial_sleep_before_firstWake uid wake hw _ hle i).1
  have hact := actTime_spec uid wake hw i
  rw [hsleep] at hact
  simp [initNode] at hact

lemma actTime_le_firstWake_add_dist (hw : ∃ t i, wake t i = true)
    {a : Fin n} (ha : wake (firstWake wake hw) a = true) (i : Fin n) :
    actTime uid wake hw i ≤ firstWake wake hw + dist a i := by
  have hk := active_by_firstWake_add_k uid wake hw ha (dist a i)
  rw [advance_dist] at hk
  exact natMin_le _ hk

lemma actTime_lt_firstWake_add_n (hw : ∃ t i, wake t i = true) (i : Fin n) :
    actTime uid wake hw i < firstWake wake hw + n := by
  obtain ⟨a, ha⟩ := firstWake_spec wake hw
  have h1 := actTime_le_firstWake_add_dist uid wake hw ha i
  have h2 := dist_lt a i
  omega

lemma isFastOpt_sentMsg_iff_actTime (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n) :
    isFastOpt (sentMsg uid wake t i) = true ↔ t = actTime uid wake hw i := by
  rw [fast_send_iff_activate]
  constructor
  · rintro ⟨hF, hT⟩
    have h1 : actTime uid wake hw i < t + 1 := (active_iff_actTime_lt uid wake hw (t + 1) i).mp hT
    have h2 : ¬ actTime uid wake hw i < t := by
      intro hlt
      have := (active_iff_actTime_lt uid wake hw t i).mpr hlt
      simp [hF] at this
    omega
  · intro heq
    subst heq
    exact ⟨actTime_asleep uid wake hw i, actTime_spec uid wake hw i⟩

/-- No fast message is ever sent at or after round `firstWake + n`. -/
theorem no_fast_send_after_firstWake_add_n (hw : ∃ t i, wake t i = true)
    {t : Nat} (ht : firstWake wake hw + n ≤ t) (i : Fin n) :
    isFastOpt (sentMsg uid wake t i) = false := by
  cases hf : isFastOpt (sentMsg uid wake t i)
  · rfl
  · have heq := (isFastOpt_sentMsg_iff_actTime uid wake hw t i).mp hf
    have hlt := actTime_lt_firstWake_add_n uid wake hw i
    omega

/-- Exact fast total `n` by `firstWake + n` (and for every prefix `T ≥ firstWake + n`). -/
theorem exact_fast_sends_by_firstWake_add_n (hw : ∃ t i, wake t i = true)
    {T : Nat} (hT : firstWake wake hw + n ≤ T) :
    fastSendCount uid wake T = n := by
  unfold fastSendCount
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (Finset.range T).sum
        (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) = 1 := by
    intro i
    have hcongr : (Finset.range T).sum
        (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) =
        (Finset.range T).sum (fun t => if t = actTime uid wake hw i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      simp [isFastOpt_sentMsg_iff_actTime uid wake hw t i]
    rw [hcongr, finset_sum_ite_eq]
    have hmem : actTime uid wake hw i ∈ Finset.range T := by
      simp only [Finset.mem_range]
      have hlt := actTime_lt_firstWake_add_n uid wake hw i
      omega
    simp [hmem]
  calc
    (Finset.univ : Finset (Fin n)).sum
        (fun i => (Finset.range T).sum
          (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0))
      = (Finset.univ : Finset (Fin n)).sum (fun _ => (1 : Nat)) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
    _ = n := by simp; rfl

lemma actTime_advance_one_le (hw : ∃ t i, wake t i = true) (i : Fin n) :
    actTime uid wake hw (advance i 1) ≤ actTime uid wake hw i + 1 := by
  have hf : isFastOpt (sentMsg uid wake (actTime uid wake hw i) i) = true :=
    (isFastOpt_sentMsg_iff_actTime uid wake hw _ i).mpr rfl
  have hact : ((runState uid wake (actTime uid wake hw i + 1 + 1)).nodes (advance i 1)).active = true := by
    rw [runState_succ_nodes]
    unfold stepNode
    by_cases ha : ((runState uid wake (actTime uid wake hw i + 1)).nodes (advance i 1)).active = true
    · simp [ha, stepActive_active]
    · have hin : (runState uid wake (actTime uid wake hw i + 1)).inMsg (advance i 1) =
          sentMsg uid wake (actTime uid wake hw i) i :=
        runState_succ_inMsg_advance uid wake _ i
      cases hm : sentMsg uid wake (actTime uid wake hw i) i with
      | none => simp [hm, isFastOpt] at hf
      | some m =>
        rcases m with ⟨ml, mu⟩
        cases ml with
        | fast => simp [ha, hin, hm]
        | slow => simp [hm, isFastOpt] at hf
  exact natMin_le _ hact

/-- Ghost: final persistent starter status of node `i`. -/
noncomputable def isStarterFinal (hw : ∃ t i, wake t i = true) (i : Fin n) : Bool :=
  ((runState uid wake (actTime uid wake hw i + 1)).nodes i).isStarter

lemma isStarter_eq_final_of_gt (hw : ∃ t i, wake t i = true) {t : Nat} (i : Fin n)
    (ht : actTime uid wake hw i < t) :
    ((runState uid wake t).nodes i).isStarter = isStarterFinal uid wake hw i :=
  runState_isStarter_persistent_le uid wake (by omega : actTime uid wake hw i + 1 ≤ t) i
    (actTime_spec uid wake hw i)

/-- Every node's starter status is final by `firstWake + n`. -/
theorem starters_final_by_firstWake_add_n (hw : ∃ t i, wake t i = true)
    {t : Nat} (ht : firstWake wake hw + n ≤ t) (i : Fin n) :
    ((runState uid wake t).nodes i).isStarter = isStarterFinal uid wake hw i := by
  have hlt := actTime_lt_firstWake_add_n uid wake hw i
  exact isStarter_eq_final_of_gt uid wake hw i (by omega)

lemma isStarter_imp_final (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n)
    (hs : ((runState uid wake t).nodes i).isStarter = true) :
    isStarterFinal uid wake hw i = true := by
  have hact := runState_starter_imp_active uid wake t i hs
  have hlt := (active_iff_actTime_lt uid wake hw t i).mp hact
  rw [← isStarter_eq_final_of_gt uid wake hw i hlt]
  exact hs

lemma firstWake_node_isStarter (hw : ∃ t i, wake t i = true)
    {a : Fin n} (ha : wake (firstWake wake hw) a = true) :
    isStarterFinal uid wake hw a = true ∧ actTime uid wake hw a = firstWake wake hw := by
  have hge := actTime_ge_firstWake uid wake hw a
  have hle : actTime uid wake hw a ≤ firstWake wake hw := by
    have := actTime_le_firstWake_add_dist uid wake hw ha a
    simpa [dist_self] using this
  have heq : actTime uid wake hw a = firstWake wake hw := by omega
  refine ⟨?_, heq⟩
  unfold isStarterFinal
  rw [heq, runState_succ_nodes]
  have h0 := initial_sleep_before_firstWake uid wake hw (firstWake wake hw) (Nat.le_refl _) a
  rw [h0.1, h0.2, ha]
  rfl

lemma isStarterFinal_iff_actTime_le_prev (hw : ∃ t i, wake t i = true) (i : Fin n) :
    isStarterFinal uid wake hw i = true ↔
      actTime uid wake hw i ≤ actTime uid wake hw (prev i) := by
  set t := actTime uid wake hw i
  have hasleep : ((runState uid wake t).nodes i).active = false := actTime_asleep uid wake hw i
  have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hasleep]
  have hact1 : ((runState uid wake (t + 1)).nodes i).active = true := actTime_spec uid wake hw i
  have hlePrev : t ≤ actTime uid wake hw (prev i) + 1 := by
    have h := actTime_advance_one_le uid wake hw (prev i)
    rwa [advance_prev_one] at h
  have hinEq : (runState uid wake t).inMsg i = none ↔ t ≤ actTime uid wake hw (prev i) := by
    constructor
    · intro hnone
      by_contra hgt
      have hteq : t = actTime uid wake hw (prev i) + 1 := by omega
      rw [hteq, runState_succ_inMsg] at hnone
      have hf : isFastOpt (sentMsg uid wake (actTime uid wake hw (prev i)) (prev i)) = true :=
        (isFastOpt_sentMsg_iff_actTime uid wake hw _ (prev i)).mpr rfl
      rw [hnone] at hf
      simp [isFastOpt] at hf
    · intro hle
      cases ht0 : t with
      | zero => rfl
      | succ t' =>
        rw [runState_succ_inMsg]
        cases hm : sentMsg uid wake t' (prev i) with
        | none => rfl
        | some m =>
          rcases m with ⟨ml, mu⟩
          cases ml with
          | fast =>
            have hf : isFastOpt (sentMsg uid wake t' (prev i)) = true := by simp [hm, isFastOpt]
            have := (isFastOpt_sentMsg_iff_actTime uid wake hw t' (prev i)).mp hf
            omega
          | slow =>
            have hinSlow : (runState uid wake (t' + 1)).inMsg i = some { lane := Lane.slow, uid := mu } := by
              rw [runState_succ_inMsg, hm]
            have hactI := no_slow_arrival_at_asleep uid wake (t' + 1) i hinSlow rfl
            rw [← ht0] at hactI
            simp [hasleep] at hactI
  rw [← hinEq]
  unfold isStarterFinal
  change ((runState uid wake (t + 1)).nodes i).isStarter = true ↔ _
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT]
  cases hin : (runState uid wake t).inMsg i with
  | none =>
    simp only
    rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin] at hact1
    by_cases hwI : wake t i = true
    · simp [hwI]
    · simp [hwI, hasleep] at hact1
  | some m =>
    rcases m with ⟨ml, mu⟩
    cases ml <;> simp

lemma fast_arrival_eq_actTime_prev (hw : ∃ t i, wake t i = true) {t : Nat} {pos : Fin n} {u : Nat}
    (hin : (runState uid wake t).inMsg pos = some { lane := Lane.fast, uid := u }) :
    t = actTime uid wake hw (prev pos) + 1 := by
  cases t with
  | zero => simp at hin
  | succ t =>
    rw [runState_succ_inMsg] at hin
    have hf : isFastOpt (sentMsg uid wake t (prev pos)) = true := by simp [hin, isFastOpt]
    have heq := (isFastOpt_sentMsg_iff_actTime uid wake hw t (prev pos)).mp hf
    omega

lemma active_at_fast_arrival_iff_starter (hw : ∃ t i, wake t i = true) {t : Nat}
    {pos : Fin n} {u : Nat}
    (hin : (runState uid wake t).inMsg pos = some { lane := Lane.fast, uid := u }) :
    ((runState uid wake t).nodes pos).active = true ↔ isStarterFinal uid wake hw pos = true := by
  rw [active_iff_actTime_lt uid wake hw t pos,
      fast_arrival_eq_actTime_prev uid wake hw hin,
      isStarterFinal_iff_actTime_le_prev uid wake hw pos]
  omega

lemma starter_actTime_le_of_ne_first (hw : ∃ t i, wake t i = true)
    {a s : Fin n} (ha : wake (firstWake wake hw) a = true)
    (hs : isStarterFinal uid wake hw s = true) (hne : s ≠ a) :
    actTime uid wake hw s ≤ firstWake wake hw + dist a s - 1 := by
  have hdpos : 0 < dist a s := dist_pos (fun h => hne h.symm)
  have hdlt : dist a s < n := dist_lt a s
  have hprev : prev s = advance a (dist a s - 1) := by
    have h1 : advance a (dist a s - 1 + 1) = s := by
      rw [show dist a s - 1 + 1 = dist a s by omega, advance_dist]
    calc
      prev s = prev (advance a (dist a s - 1 + 1)) := congrArg prev h1.symm
      _ = advance a (dist a s - 1) := prev_forward a _
  have h1 : actTime uid wake hw s ≤ actTime uid wake hw (prev s) :=
    (isStarterFinal_iff_actTime_le_prev uid wake hw s).mp hs
  have h2 : actTime uid wake hw (prev s) ≤ firstWake wake hw + dist a (prev s) :=
    actTime_le_firstWake_add_dist uid wake hw ha (prev s)
  have h3 : dist a (prev s) = dist a s - 1 := by
    rw [hprev, dist_advance a (by omega)]
  omega

/-- Every UID appearing in any incoming link, pending slow buffer, or `minUid`
    register originates from an actual starter. -/
lemma uid_origin_starter (hw : ∃ t i, wake t i = true) (t : Nat) :
    (∀ i m, (runState uid wake t).inMsg i = some m →
      ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = m.uid) ∧
    (∀ i p, ((runState uid wake t).nodes i).pending = some p →
      ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = p.uid) ∧
    (∀ i c, ((runState uid wake t).nodes i).minUid = some c →
      ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = c) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i m hm; simp at hm
    · intro i p hp; simp [initNode] at hp
    · intro i c hc; simp [initNode] at hc
  | succ t ih =>
    obtain ⟨ihM, ihP, ihMin⟩ := ih
    have hstep : ∀ i,
        (∀ m, sentMsg uid wake t i = some m →
          ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = m.uid) ∧
        (∀ p, ((runState uid wake (t + 1)).nodes i).pending = some p →
          ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = p.uid) ∧
        (∀ c, ((runState uid wake (t + 1)).nodes i).minUid = some c →
          ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = c) := by
      intro i
      have hmy := runState_myUid uid wake t i
      rw [sentMsg_eq, runState_succ_nodes]
      by_cases hact : ((runState uid wake t).nodes i).active = true
      · simp only [stepNode, hact, ↓reduceIte]
        have htick :
            (∀ m, (tickPending ((runState uid wake t).nodes i)).2 = some m →
              ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = m.uid) ∧
            (∀ p, (tickPending ((runState uid wake t).nodes i)).1.pending = some p →
              ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = p.uid) ∧
            (∀ c, (tickPending ((runState uid wake t).nodes i)).1.minUid = some c →
              ∃ s, isStarterFinal uid wake hw s = true ∧ uid s = c) := by
          refine ⟨?_, ?_, ?_⟩
          · intro m hm
            have ⟨_, hp⟩ := tickPending_out_slow _ hm
            exact ihP i _ hp
          · intro p hp
            unfold tickPending at hp
            cases hstP : ((runState uid wake t).nodes i).pending with
            | none => simp [hstP] at hp
            | some q =>
              rcases q with ⟨qu, qw⟩
              cases qw with
              | zero => simp [hstP] at hp
              | succ w =>
                simp [hstP] at hp
                subst hp
                exact ihP i ⟨qu, w + 1⟩ hstP
          · intro c hc
            rw [tickPending_minUid] at hc
            exact ihMin i c hc
        unfold stepActive
        cases hin : (runState uid wake t).inMsg i with
        | none => exact htick
        | some m0 =>
          cases hmin : ((runState uid wake t).nodes i).minUid with
          | none =>
            refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
            · intro p hp; simp at hp; subst hp; exact ihM i m0 hin
            · intro c hc; simp at hc; subst hc; exact ihM i m0 hin
          | some cur =>
            by_cases h1 : ((runState uid wake t).nodes i).isStarter = true ∧
                m0.uid = ((runState uid wake t).nodes i).myUid ∧ m0.uid ≤ cur
            · simp only [ite_eq_left h1]
              refine ⟨fun m hm => by simp at hm, fun p hp => by simp at hp, ?_⟩
              intro c hc; exact ihMin i c (hmin.trans hc)
            · by_cases h2 : m0.uid < cur
              · simp only [h1, h2, ↓reduceIte]
                refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
                · intro p hp; simp at hp; subst hp; exact ihM i m0 hin
                · intro c hc; simp at hc; subst hc; exact ihM i m0 hin
              · simp only [h1, h2, ↓reduceIte]
                exact htick
      · simp only [stepNode, hact]
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hwI : wake t i = true
          · simp only [hwI, ↓reduceIte]
            have hsI : isStarterFinal uid wake hw i = true := by
              apply isStarter_imp_final uid wake hw (t + 1) i
              rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hact, hin, ite_eq_left hwI]
            refine ⟨?_, fun p hp => by simp at hp, ?_⟩
            · intro m hm; simp at hm; subst hm; exact ⟨i, hsI, hmy.symm⟩
            · intro c hc; simp at hc; subst hc; exact ⟨i, hsI, hmy.symm⟩
          · simp only [hwI]
            exact ⟨fun m hm => by simp at hm, ihP i, ihMin i⟩
        | some m0 =>
          rcases m0 with ⟨ml, mu⟩
          cases ml with
          | fast =>
            simp only []
            refine ⟨?_, fun p hp => by simp at hp, ?_⟩
            · intro m hm; simp at hm; subst hm; exact ihM i _ hin
            · intro c hc; simp at hc; subst hc; exact ihM i _ hin
          | slow =>
            simp only []
            refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
            · intro p hp; simp at hp; subst hp; exact ihM i _ hin
            · intro c hc; simp at hc; subst hc; exact ihM i _ hin
    refine ⟨?_, ?_, ?_⟩
    · intro i m hm
      rw [runState_succ_inMsg] at hm
      exact (hstep (prev i)).1 m hm
    · intro i p hp
      exact (hstep i).2.1 p hp
    · intro i c hc
      exact (hstep i).2.2 c hc

/-- Ghost: finite set of all actual starters. -/
noncomputable def starters (hw : ∃ t i, wake t i = true) : Finset (Fin n) :=
  Finset.univ.filter (fun i => isStarterFinal uid wake hw i = true)

lemma mem_starters_iff (hw : ∃ t i, wake t i = true) (i : Fin n) :
    i ∈ starters uid wake hw ↔ isStarterFinal uid wake hw i = true := by
  simp [starters]

lemma starters_nonempty (hw : ∃ t i, wake t i = true) :
    (starters uid wake hw).Nonempty := by
  obtain ⟨a, ha⟩ := firstWake_spec wake hw
  exact ⟨a, (mem_starters_iff uid wake hw a).mpr (firstWake_node_isStarter uid wake hw ha).1⟩

/-- Ghost: the unique actual starter with minimum UID among actual starters. -/
noncomputable def minStarter (hw : ∃ t i, wake t i = true) : Fin n :=
  Classical.choose
    (exists_min_on_finset (starters uid wake hw) (starters_nonempty uid wake hw) uid)

theorem minStarter_isStarter (hw : ∃ t i, wake t i = true) :
    isStarterFinal uid wake hw (minStarter uid wake hw) = true :=
  (mem_starters_iff uid wake hw _).mp
    (Classical.choose_spec
      (exists_min_on_finset (starters uid wake hw) (starters_nonempty uid wake hw) uid)).1

theorem minStarter_le_starter (hw : ∃ t i, wake t i = true) {s : Fin n}
    (hs : isStarterFinal uid wake hw s = true) :
    uid (minStarter uid wake hw) ≤ uid s :=
  (Classical.choose_spec
    (exists_min_on_finset (starters uid wake hw) (starters_nonempty uid wake hw) uid)).2
    s ((mem_starters_iff uid wake hw s).mpr hs)

/-- The minimum starter's UID is a lower bound on every node that ever becomes a starter. -/
theorem minStarter_final_min (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n)
    (hs : ((runState uid wake t).nodes i).isStarter = true) :
    uid (minStarter uid wake hw) ≤ uid i :=
  minStarter_le_starter uid wake hw (isStarter_imp_final uid wake hw t i hs)

lemma minStarter_le_inMsg (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n) {m : Msg}
    (hm : (runState uid wake t).inMsg i = some m) :
    uid (minStarter uid wake hw) ≤ m.uid := by
  obtain ⟨s, hs, hsu⟩ := (uid_origin_starter uid wake hw t).1 i m hm
  rw [← hsu]
  exact minStarter_le_starter uid wake hw hs

lemma minStarter_le_minUid (hw : ∃ t i, wake t i = true) (t : Nat) (i : Fin n) {c : Nat}
    (hc : ((runState uid wake t).nodes i).minUid = some c) :
    uid (minStarter uid wake hw) ≤ c := by
  obtain ⟨s, hs, hsu⟩ := (uid_origin_starter uid wake hw t).2.2 i c hc
  rw [← hsu]
  exact minStarter_le_starter uid wake hw hs

/-! ### Per-UID Unique Live Token Invariant -/

/-- Physical slow emissions carrying UID `u` over rounds `0, 1, ..., T - 1`. -/
def slowCount (u : Nat) (T : Nat) : Nat :=
  (Finset.range T).sum (fun t =>
    (Finset.univ : Finset (Fin n)).sum (fun i =>
      if sentMsg uid wake t i = some { lane := Lane.slow, uid := u } then 1 else 0))

lemma slowCount_zero (u : Nat) : slowCount uid wake u 0 = 0 := rfl

lemma slowCount_succ (u T : Nat) :
    slowCount uid wake u (T + 1) = slowCount uid wake u T +
      (Finset.univ : Finset (Fin n)).sum (fun i =>
        if sentMsg uid wake T i = some { lane := Lane.slow, uid := u } then 1 else 0) :=
  Finset.sum_range_succ _ T

lemma slowCount_succ_eq_of_none (u T : Nat)
    (h : ∀ i, sentMsg uid wake T i ≠ some { lane := Lane.slow, uid := u }) :
    slowCount uid wake u (T + 1) = slowCount uid wake u T := by
  rw [slowCount_succ]
  have hz : (Finset.univ : Finset (Fin n)).sum (fun i =>
      if sentMsg uid wake T i = some { lane := Lane.slow, uid := u } then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [h i]
  omega

lemma slowCount_succ_eq_add_one (u T : Nat) (pos : Fin n)
    (hpos : sentMsg uid wake T pos = some { lane := Lane.slow, uid := u })
    (hother : ∀ i ≠ pos, sentMsg uid wake T i ≠ some { lane := Lane.slow, uid := u }) :
    slowCount uid wake u (T + 1) = slowCount uid wake u T + 1 := by
  rw [slowCount_succ]
  have heq : (Finset.univ : Finset (Fin n)).sum (fun i =>
      if sentMsg uid wake T i = some { lane := Lane.slow, uid := u } then 1 else 0) =
      (Finset.univ : Finset (Fin n)).sum (fun i => if i = pos then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = pos
    · subst hi; simp [hpos]
    · simp [hi, hother i hi]
  rw [heq, finset_sum_ite_eq]
  simp

/-- Ghost status of a starter's token at boundary `t`. -/
inductive TokenStatus where
  | unborn
  | fast (h : Nat)
  | slowBuf (f h rem : Nat)
  | slowMsg (f h : Nat)
  | dead

/-- Per-starter token invariant at boundary `t`, tracking unique live position,
    exact hop count, countdown timing, visited/unvisited `minUid` coverage,
    fast-segment non-starter property, and exact cumulative slow count. -/
def TokenInv (hw : ∃ t i, wake t i = true) (s : Fin n) (t : Nat) : TokenStatus → Prop
  | .unborn =>
    let g := runState uid wake t
    let u := uid s
    t ≤ actTime uid wake hw s ∧
    (∀ i m, g.inMsg i = some m → m.uid ≠ u) ∧
    (∀ i p, (g.nodes i).pending = some p → p.uid ≠ u) ∧
    (∀ i c, (g.nodes i).minUid = some c → c ≠ u) ∧
    slowCount uid wake u t = 0
  | .fast h =>
    let g := runState uid wake t
    let u := uid s
    1 ≤ h ∧ h ≤ n ∧
    t = actTime uid wake hw s + h ∧
    g.inMsg (advance s h) = some { lane := Lane.fast, uid := u } ∧
    (∀ i m, i ≠ advance s h → g.inMsg i = some m → m.uid ≠ u) ∧
    (∀ i p, (g.nodes i).pending = some p → p.uid ≠ u) ∧
    (∀ k, k < h → ∃ c, (g.nodes (advance s k)).minUid = some c ∧ c ≤ u) ∧
    (∀ k, h ≤ k → k < n → (g.nodes (advance s k)).minUid ≠ some u) ∧
    (∀ k, 1 ≤ k → k < h → isStarterFinal uid wake hw (advance s k) = false) ∧
    slowCount uid wake u t = 0
  | .slowBuf f h rem =>
    let g := runState uid wake t
    let u := uid s
    1 ≤ f ∧ f ≤ h ∧ h < n ∧
    rem ≤ period u - 2 ∧
    t = actTime uid wake hw s + f + (h - f) * period u + (period u - 1 - rem) ∧
    (∀ i m, g.inMsg i = some m → m.uid ≠ u) ∧
    (g.nodes (advance s h)).pending = some { uid := u, waitLeft := rem } ∧
    (∀ i p, i ≠ advance s h → (g.nodes i).pending = some p → p.uid ≠ u) ∧
    (∀ k, k ≤ h → ∃ c, (g.nodes (advance s k)).minUid = some c ∧ c ≤ u) ∧
    (∀ k, h < k → k < n → (g.nodes (advance s k)).minUid ≠ some u) ∧
    (∀ k, 1 ≤ k → k < f → isStarterFinal uid wake hw (advance s k) = false) ∧
    slowCount uid wake u t = h - f
  | .slowMsg f h =>
    let g := runState uid wake t
    let u := uid s
    1 ≤ f ∧ f < h ∧ h ≤ n ∧
    t = actTime uid wake hw s + f + (h - f) * period u ∧
    g.inMsg (advance s h) = some { lane := Lane.slow, uid := u } ∧
    (∀ i m, i ≠ advance s h → g.inMsg i = some m → m.uid ≠ u) ∧
    (∀ i p, (g.nodes i).pending = some p → p.uid ≠ u) ∧
    (∀ k, k < h → ∃ c, (g.nodes (advance s k)).minUid = some c ∧ c ≤ u) ∧
    (∀ k, h ≤ k → k < n → (g.nodes (advance s k)).minUid ≠ some u) ∧
    (∀ k, 1 ≤ k → k < f → isStarterFinal uid wake hw (advance s k) = false) ∧
    slowCount uid wake u t = h - f
  | .dead =>
    let g := runState uid wake t
    let u := uid s
    actTime uid wake hw s < t ∧
    (∀ i m, g.inMsg i = some m → m.uid ≠ u) ∧
    (∀ i p, (g.nodes i).pending = some p → p.uid ≠ u)

/-- A node that neither starts with `uid s` nor holds `uid s` in `inMsg` or `pending`
    cannot emit, buffer, or newly adopt `uid s`. -/
lemma no_create_u (hinj : Function.Injective uid) (hw : ∃ t i, wake t i = true)
    (s j : Fin n) (t : Nat)
    (hjs : j ≠ s ∨ actTime uid wake hw s < t)
    (hM : ∀ m, (runState uid wake t).inMsg j = some m → m.uid ≠ uid s)
    (hP : ∀ p, ((runState uid wake t).nodes j).pending = some p → p.uid ≠ uid s) :
    (∀ m, sentMsg uid wake t j = some m → m.uid ≠ uid s) ∧
    (∀ p, ((runState uid wake (t + 1)).nodes j).pending = some p → p.uid ≠ uid s) ∧
    (((runState uid wake t).nodes j).minUid ≠ some (uid s) →
      ((runState uid wake (t + 1)).nodes j).minUid ≠ some (uid s)) := by
  have hmy := runState_myUid uid wake t j
  rw [sentMsg_eq, runState_succ_nodes]
  by_cases hact : ((runState uid wake t).nodes j).active = true
  · simp only [stepNode, hact, ↓reduceIte]
    have htick :
        (∀ m, (tickPending ((runState uid wake t).nodes j)).2 = some m → m.uid ≠ uid s) ∧
        (∀ p, (tickPending ((runState uid wake t).nodes j)).1.pending = some p → p.uid ≠ uid s) ∧
        (((runState uid wake t).nodes j).minUid ≠ some (uid s) →
          (tickPending ((runState uid wake t).nodes j)).1.minUid ≠ some (uid s)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        have ⟨_, hp⟩ := tickPending_out_slow _ hm
        exact hP _ hp
      · intro p hp
        unfold tickPending at hp
        cases hstP : ((runState uid wake t).nodes j).pending with
        | none => simp [hstP] at hp
        | some q =>
          rcases q with ⟨qu, qw⟩
          cases qw with
          | zero => simp [hstP] at hp
          | succ w =>
            simp [hstP] at hp
            subst hp
            exact hP ⟨qu, w + 1⟩ hstP
      · intro hmin
        rw [tickPending_minUid]
        exact hmin
    unfold stepActive
    cases hin : (runState uid wake t).inMsg j with
    | none => exact htick
    | some m0 =>
      have hm0 : m0.uid ≠ uid s := hM m0 hin
      cases hmin : ((runState uid wake t).nodes j).minUid with
      | none =>
        refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
        · intro p hp; simp at hp; subst hp; exact hm0
        · intro _ hEq; simp at hEq; exact hm0 hEq
      | some cur =>
        by_cases h1 : ((runState uid wake t).nodes j).isStarter = true ∧
            m0.uid = ((runState uid wake t).nodes j).myUid ∧ m0.uid ≤ cur
        · simp only [ite_eq_left h1]
          exact ⟨fun m hm => by simp at hm, fun p hp => by simp at hp, id⟩
        · by_cases h2 : m0.uid < cur
          · simp only [h1, h2, ↓reduceIte]
            refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
            · intro p hp; simp at hp; subst hp; exact hm0
            · intro _ hEq; simp at hEq; exact hm0 hEq
          · simp only [h1, h2, ↓reduceIte]
            simpa only [hmin] using htick
  · simp only [stepNode, hact]
    cases hin : (runState uid wake t).inMsg j with
    | none =>
      by_cases hwJ : wake t j = true
      · simp only [hwJ, ↓reduceIte]
        have hjne : j ≠ s := by
          rcases hjs with hne | hlt
          · exact hne
          · intro hEq
            subst hEq
            have := (active_iff_actTime_lt uid wake hw t j).mpr hlt
            exact hact this
        have huidne : uid j ≠ uid s := fun h => hjne (hinj h)
        refine ⟨?_, fun p hp => by simp at hp, ?_⟩
        · intro m hm; simp at hm; subst hm; rw [hmy]; exact huidne
        · intro _ hEq; simp at hEq; rw [hmy] at hEq; exact huidne hEq
      · simp only [hwJ]
        exact ⟨fun m hm => by simp at hm, hP, id⟩
    | some m0 =>
      have hm0 : m0.uid ≠ uid s := hM m0 hin
      rcases m0 with ⟨ml, mu⟩
      cases ml with
      | fast =>
        simp only []
        refine ⟨?_, fun p hp => by simp at hp, ?_⟩
        · intro m hm; simp at hm; subst hm; exact hm0
        · intro _ hEq; simp at hEq; exact hm0 hEq
      | slow =>
        simp only []
        refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
        · intro p hp; simp at hp; subst hp; exact hm0
        · intro _ hEq; simp at hEq; exact hm0 hEq

lemma elected_unchanged_of_inMsg_ne {t : Nat} {i : Fin n}
    (h : ∀ m, (runState uid wake t).inMsg i = some m → m.uid ≠ uid i) :
    ((runState uid wake (t + 1)).nodes i).elected = ((runState uid wake t).nodes i).elected := by
  have hmy := runState_myUid uid wake t i
  rw [runState_succ_nodes]
  unfold stepNode
  by_cases hact : ((runState uid wake t).nodes i).active = true
  · simp only [hact, ↓reduceIte]
    unfold stepActive
    cases hin : (runState uid wake t).inMsg i with
    | none => exact tickPending_elected _
    | some m =>
      have hne : m.uid ≠ uid i := h m hin
      cases hmin : ((runState uid wake t).nodes i).minUid with
      | none => rfl
      | some cur =>
        have hnot1 : ¬ (((runState uid wake t).nodes i).isStarter = true ∧
            m.uid = ((runState uid wake t).nodes i).myUid ∧ m.uid ≤ cur) := by
          intro h1
          rw [hmy] at h1
          exact hne h1.2.1
        simp only [hnot1, ↓reduceIte]
        by_cases h2 : m.uid < cur
        · simp [h2]
        · simp [h2, tickPending_elected]
  · simp only [hact]
    cases hin : (runState uid wake t).inMsg i with
    | none =>
      by_cases hw : wake t i = true <;> simp [hw]
    | some m =>
      rcases m with ⟨ml, mu⟩
      cases ml <;> simp

lemma tokenInv_zero (hw : ∃ t i, wake t i = true) (s : Fin n) :
    TokenInv uid wake hw s 0 .unborn := by
  refine ⟨Nat.zero_le _, ?_, ?_, ?_, rfl⟩
  · intro i m hm; simp at hm
  · intro i p hp; simp [initNode] at hp
  · intro i c hc; simp [initNode] at hc

lemma tokenInv_step_unborn (hinj : Function.Injective uid) (hw : ∃ t i, wake t i = true)
    {s : Fin n} (hs : isStarterFinal uid wake hw s = true) {t : Nat}
    (hinv : TokenInv uid wake hw s t .unborn) :
    (t < actTime uid wake hw s ∧ TokenInv uid wake hw s (t + 1) .unborn) ∨
    (t = actTime uid wake hw s ∧ TokenInv uid wake hw s (t + 1) (.fast 1)) := by
  obtain ⟨htle, hM, hP, hMin, hSC⟩ := hinv
  have hmyS := runState_myUid uid wake t s
  by_cases hlt : t < actTime uid wake hw s
  · left
    refine ⟨hlt, by omega, ?_, ?_, ?_, ?_⟩
    · intro i m hm
      rw [runState_succ_inMsg] at hm
      by_cases hps : prev i = s
      · rw [hps] at hm
        have hactF : ((runState uid wake t).nodes s).active = false := by
          cases ha : ((runState uid wake t).nodes s).active
          · rfl
          · have := (active_iff_actTime_lt uid wake hw t s).mp ha; omega
        have hact1F : ((runState uid wake (t + 1)).nodes s).active = false := by
          cases ha : ((runState uid wake (t + 1)).nodes s).active
          · rfl
          · have := (active_iff_actTime_lt uid wake hw (t + 1) s).mp ha; omega
        have hnotT : ¬ ((runState uid wake t).nodes s).active = true := by simp [hactF]
        rw [sentMsg_eq, stepNode.eq_def, ite_eq_right hnotT] at hm
        cases hin : (runState uid wake t).inMsg s with
        | none =>
          by_cases hwS : wake t s = true
          · have hact1T : ((runState uid wake (t + 1)).nodes s).active = true := by
              rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin, ite_eq_left hwS]
            simp [hact1F] at hact1T
          · simp [hin, hwS] at hm
        | some m0 =>
          have hact1T : ((runState uid wake (t + 1)).nodes s).active = true := by
            rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin]
            rcases m0 with ⟨ml, mu⟩
            cases ml <;> rfl
          simp [hact1F] at hact1T
      · exact (no_create_u uid wake hinj hw s (prev i) t (Or.inl hps) (hM _) (hP _)).1 m hm
    · intro i p hp
      by_cases his : i = s
      · subst his
        have hact1F : ((runState uid wake (t + 1)).nodes i).active = false := by
          cases ha : ((runState uid wake (t + 1)).nodes i).active
          · rfl
          · have := (active_iff_actTime_lt uid wake hw (t + 1) i).mp ha; omega
        have := (runState_asleep_fields uid wake (t + 1) i hact1F).2.2.1
        simp [this] at hp
      · exact (no_create_u uid wake hinj hw s i t (Or.inl his) (hM _) (hP _)).2.1 p hp
    · intro i c hc
      by_cases his : i = s
      · subst his
        have hact1F : ((runState uid wake (t + 1)).nodes i).active = false := by
          cases ha : ((runState uid wake (t + 1)).nodes i).active
          · rfl
          · have := (active_iff_actTime_lt uid wake hw (t + 1) i).mp ha; omega
        have := (runState_asleep_fields uid wake (t + 1) i hact1F).2.1
        simp [this] at hc
      · have hne : ((runState uid wake t).nodes i).minUid ≠ some (uid s) := by
          intro hEq; exact hMin i (uid s) hEq rfl
        have hne' := (no_create_u uid wake hinj hw s i t (Or.inl his) (hM _) (hP _)).2.2 hne
        intro hEq; subst hEq; exact hne' hc
    · rw [slowCount_succ_eq_of_none, hSC]
      intro i hm
      by_cases his : i = s
      · subst his
        have hactF : ((runState uid wake t).nodes i).active = false := by
          cases ha : ((runState uid wake t).nodes i).active
          · rfl
          · have := (active_iff_actTime_lt uid wake hw t i).mp ha; omega
        have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hactF]
        rw [sentMsg_eq, stepNode.eq_def, ite_eq_right hnotT] at hm
        cases hin : (runState uid wake t).inMsg i with
        | none =>
          by_cases hwI : wake t i = true
          · simp [hin, hwI] at hm
          · simp [hin, hwI] at hm
        | some m0 =>
          rcases m0 with ⟨ml, mu⟩
          cases ml <;> simp [hin] at hm
      · exact (no_create_u uid wake hinj hw s i t (Or.inl his) (hM _) (hP _)).1 _ hm rfl
  · right
    have hteq : t = actTime uid wake hw s := by omega
    have hactF : ((runState uid wake t).nodes s).active = false := by
      rw [hteq]; exact actTime_asleep uid wake hw s
    have hnotT : ¬ ((runState uid wake t).nodes s).active = true := by simp [hactF]
    have hstart1 : ((runState uid wake (t + 1)).nodes s).isStarter = true := by
      rw [hteq]; exact hs
    have hinNone : (runState uid wake t).inMsg s = none := by
      rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT] at hstart1
      cases hin : (runState uid wake t).inMsg s with
      | none => rfl
      | some m0 =>
        rcases m0 with ⟨ml, mu⟩
        cases ml <;> simp [hin] at hstart1
    have hwS : wake t s = true := by
      rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hinNone] at hstart1
      by_cases h : wake t s = true
      · exact h
      · simp [h, (runState_asleep_fields uid wake t s hactF).1] at hstart1
    have hsentS : sentMsg uid wake t s = some { lane := Lane.fast, uid := uid s } := by
      rw [sentMsg_eq, stepNode.eq_def, ite_eq_right hnotT, hinNone, ite_eq_left hwS, hmyS]
    have hnodeS : ((runState uid wake (t + 1)).nodes s).minUid = some (uid s) ∧
        ((runState uid wake (t + 1)).nodes s).pending = none := by
      rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hinNone, ite_eq_left hwS, hmyS]
      exact ⟨rfl, rfl⟩
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    refine ⟨hteq, Nat.le_refl _, hn, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [runState_succ_inMsg_advance, hsentS]
    · intro i m hne hm
      rw [runState_succ_inMsg] at hm
      have hps : prev i ≠ s := fun h => hne ((prev_eq_iff_advance_one i s).mp h)
      exact (no_create_u uid wake hinj hw s (prev i) t (Or.inl hps) (hM _) (hP _)).1 m hm
    · intro i p hp
      by_cases his : i = s
      · subst his; simp [hnodeS.2] at hp
      · exact (no_create_u uid wake hinj hw s i t (Or.inl his) (hM _) (hP _)).2.1 p hp
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [advance_zero]
      exact ⟨uid s, hnodeS.1, Nat.le_refl _⟩
    · intro k hk1 hkn
      have hne : advance s k ≠ s := before_lap_ne s (by omega) hkn
      have hminNe : ((runState uid wake t).nodes (advance s k)).minUid ≠ some (uid s) := by
        intro hEq; exact hMin _ (uid s) hEq rfl
      exact (no_create_u uid wake hinj hw s (advance s k) t (Or.inl hne) (hM _) (hP _)).2.2 hminNe
    · intro k hk1 hk2; omega
    · rw [slowCount_succ_eq_of_none, hSC]
      intro i hm
      by_cases his : i = s
      · subst his; simp [hsentS] at hm
      · exact (no_create_u uid wake hinj hw s i t (Or.inl his) (hM _) (hP _)).1 _ hm rfl

lemma tokenInv_step_fast (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true)
    {s : Fin n} {t h : Nat}
    (hinv : TokenInv uid wake hw s t (.fast h)) :
    (h = n ∧ TokenInv uid wake hw s (t + 1) .dead) ∨
    (h < n ∧ ((runState uid wake t).nodes (advance s h)).active = false ∧
      TokenInv uid wake hw s (t + 1) (.fast (h + 1))) ∨
    (h < n ∧ ((runState uid wake t).nodes (advance s h)).active = true ∧
      ∃ cur, ((runState uid wake t).nodes (advance s h)).minUid = some cur ∧
        ((uid s < cur ∧ TokenInv uid wake hw s (t + 1) (.slowBuf h h (period (uid s) - 2))) ∨
         (cur ≤ uid s ∧ TokenInv uid wake hw s (t + 1) .dead))) := by
  obtain ⟨h1, hle, ht, hinPos, hMOther, hP, hVis, hUnvis, hNS, hSC⟩ := hinv
  set pos := advance s h
  have hts : actTime uid wake hw s < t := by omega
  have hNoOther : ∀ j ≠ pos,
      (∀ m, sentMsg uid wake t j = some m → m.uid ≠ uid s) ∧
      (∀ p, ((runState uid wake (t + 1)).nodes j).pending = some p → p.uid ≠ uid s) ∧
      (((runState uid wake t).nodes j).minUid ≠ some (uid s) →
        ((runState uid wake (t + 1)).nodes j).minUid ≠ some (uid s)) := fun j hj =>
    no_create_u uid wake hinj hw s j t (Or.inr hts) (hMOther j · hj) (hP j)
  by_cases hhn : h = n
  · left
    refine ⟨hhn, by omega, ?_, ?_⟩
    · have hposS : pos = s := by simp [pos, hhn]
      have hactS : ((runState uid wake t).nodes pos).active = true := by
        rw [hposS]
        exact (active_iff_actTime_lt uid wake hw t s).mpr hts
      have hsentPos : ∀ m, sentMsg uid wake t pos = some m → m.uid ≠ uid s := by
        intro m hm
        rw [sentMsg_eq, stepNode.eq_def, ite_eq_left hactS] at hm
        have ⟨_, hp⟩ := stepActive_out_slow _ _ hm
        exact hP pos _ hp
      intro i m hm
      rw [runState_succ_inMsg] at hm
      by_cases hpi : prev i = pos
      · rw [hpi] at hm; exact hsentPos m hm
      · exact (hNoOther (prev i) hpi).1 m hm
    · have hposS : pos = s := by simp [pos, hhn]
      have hactS : ((runState uid wake t).nodes pos).active = true := by
        rw [hposS]
        exact (active_iff_actTime_lt uid wake hw t s).mpr hts
      have hpendPos : ∀ p, ((runState uid wake (t + 1)).nodes pos).pending = some p → p.uid ≠ uid s := by
        intro p hp
        obtain ⟨cur, hcur⟩ := runState_active_minUid uid wake t pos hactS
        have hcurLe : cur ≤ uid s := by
          rw [hposS] at hcur
          have h0 := hVis 0 (by omega)
          rw [advance_zero] at h0
          obtain ⟨c0, hc0, hc0le⟩ := h0
          rw [hcur] at hc0
          simp at hc0; omega
        rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left hactS] at hp
        unfold stepActive at hp
        rw [hinPos, hcur] at hp
        have hnotLt : ¬ uid s < cur := by omega
        by_cases h1 : ((runState uid wake t).nodes pos).isStarter = true ∧
            uid s = ((runState uid wake t).nodes pos).myUid ∧ uid s ≤ cur
        · simp only [ite_eq_left h1] at hp
          contradiction
        · simp only [h1, hnotLt, ↓reduceIte] at hp
          unfold tickPending at hp
          cases hstP : ((runState uid wake t).nodes pos).pending with
          | none => simp [hstP] at hp
          | some q =>
            rcases q with ⟨qu, qw⟩
            cases qw with
            | zero => simp [hstP] at hp
            | succ w =>
              simp [hstP] at hp
              subst hp
              exact hP pos ⟨qu, w + 1⟩ hstP
      intro i p hp
      by_cases hi : i = pos
      · subst hi; exact hpendPos p hp
      · exact (hNoOther i hi).2.1 p hp
  · have hltN : h < n := by omega
    have hposNeS : pos ≠ s := before_lap_ne s (by omega) hltN
    have hmyPos : ((runState uid wake t).nodes pos).myUid = uid pos :=
      runState_myUid uid wake t pos
    have huidNe : uid s ≠ uid pos := fun hEq => hposNeS (hinj hEq).symm
    by_cases hactPos : ((runState uid wake t).nodes pos).active = true
    · right; right
      obtain ⟨cur, hcur⟩ := runState_active_minUid uid wake t pos hactPos
      refine ⟨hltN, hactPos, cur, hcur, ?_⟩
      have hnotE : ¬ (((runState uid wake t).nodes pos).isStarter = true ∧
          uid s = ((runState uid wake t).nodes pos).myUid ∧ uid s ≤ cur) := by
        intro h1; rw [hmyPos] at h1; exact huidNe h1.2.1
      by_cases hltCur : uid s < cur
      · left
        refine ⟨hltCur, ?_⟩
        have hstepPos :
            ((runState uid wake (t + 1)).nodes pos).minUid = some (uid s) ∧
            ((runState uid wake (t + 1)).nodes pos).pending =
              some { uid := uid s, waitLeft := period (uid s) - 2 } ∧
            sentMsg uid wake t pos = none := by
          rw [runState_succ_nodes, sentMsg_eq, stepNode.eq_def, ite_eq_left hactPos]
          unfold stepActive
          simp only [hinPos, hcur, ite_eq_right hnotE, ite_eq_left hltCur]
          trivial
        have hp2 : 2 ≤ period (uid s) := period_ge_two (hpos s)
        refine ⟨h1, Nat.le_refl _, hltN, Nat.le_refl _, ?_, ?_, hstepPos.2.1, ?_, ?_, ?_, hNS, ?_⟩
        · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega
        · intro i m hm
          rw [runState_succ_inMsg] at hm
          by_cases hpi : prev i = pos
          · rw [hpi, hstepPos.2.2] at hm; simp at hm
          · exact (hNoOther (prev i) hpi).1 m hm
        · intro i p hne hp
          exact (hNoOther i hne).2.1 p hp
        · intro k hk
          by_cases hkh : k = h
          · subst hkh; exact ⟨uid s, hstepPos.1, Nat.le_refl _⟩
          · exact runState_minUid_le_step uid wake t (advance s k) (hVis k (by omega))
        · intro k hhk hkn
          have hne : advance s k ≠ pos := fun hEq =>
            (by omega : k ≠ h) (advance_injective_of_lt hkn hltN hEq)
          exact (hNoOther (advance s k) hne).2.2 (hUnvis k (by omega) hkn)
        · rw [slowCount_succ_eq_of_none, hSC, Nat.sub_self]
          intro i hm
          by_cases hi : i = pos
          · subst hi; simp [hstepPos.2.2] at hm
          · exact (hNoOther i hi).1 _ hm rfl
      · right
        have hgeCur : cur ≤ uid s := by omega
        refine ⟨hgeCur, by omega, ?_, ?_⟩
        · have hsentPos : ∀ m, sentMsg uid wake t pos = some m → m.uid ≠ uid s := by
            intro m hm
            rw [sentMsg_eq, stepNode.eq_def, ite_eq_left hactPos] at hm
            have ⟨_, hp⟩ := stepActive_out_slow _ _ hm
            exact hP pos _ hp
          intro i m hm
          rw [runState_succ_inMsg] at hm
          by_cases hpi : prev i = pos
          · rw [hpi] at hm; exact hsentPos m hm
          · exact (hNoOther (prev i) hpi).1 m hm
        · have hpendPos : ∀ p, ((runState uid wake (t + 1)).nodes pos).pending = some p → p.uid ≠ uid s := by
            intro p hp
            rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left hactPos] at hp
            unfold stepActive at hp
            simp only [hinPos, hcur, ite_eq_right hnotE, ite_eq_right hltCur] at hp
            unfold tickPending at hp
            cases hstP : ((runState uid wake t).nodes pos).pending with
            | none => simp [hstP] at hp
            | some q =>
              rcases q with ⟨qu, qw⟩
              cases qw with
              | zero => simp [hstP] at hp
              | succ w =>
                simp [hstP] at hp
                subst hp
                exact hP pos ⟨qu, w + 1⟩ hstP
          intro i p hp
          by_cases hi : i = pos
          · subst hi; exact hpendPos p hp
          · exact (hNoOther i hi).2.1 p hp
    · right; left
      have hactF : ((runState uid wake t).nodes pos).active = false := by
        cases ha : ((runState uid wake t).nodes pos).active
        · rfl
        · exact absurd ha hactPos
      have hstepPos :
          ((runState uid wake (t + 1)).nodes pos).minUid = some (uid s) ∧
          ((runState uid wake (t + 1)).nodes pos).pending = none ∧
          sentMsg uid wake t pos = some { lane := Lane.fast, uid := uid s } := by
        rw [runState_succ_nodes, sentMsg_eq, stepNode.eq_def, ite_eq_right hactPos, hinPos]
        exact ⟨rfl, rfl, rfl⟩
      have hposNS : isStarterFinal uid wake hw pos = false := by
        cases hsP : isStarterFinal uid wake hw pos
        · rfl
        · have := (active_at_fast_arrival_iff_starter uid wake hw hinPos).mpr hsP
          exact absurd this hactPos
      refine ⟨hltN, hactF, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [runState_succ_inMsg, prev_forward, hstepPos.2.2]
      · intro i m hne hm
        rw [runState_succ_inMsg] at hm
        have hpi : prev i ≠ pos := by
          intro hEq
          have hi : i = advance pos 1 := (prev_eq_iff_advance_one i pos).mp hEq
          rw [hi, advance_add] at hne
          exact hne rfl
        exact (hNoOther (prev i) hpi).1 m hm
      · intro i p hp
        by_cases hi : i = pos
        · subst hi; simp [hstepPos.2.1] at hp
        · exact (hNoOther i hi).2.1 p hp
      · intro k hk
        by_cases hkh : k = h
        · subst hkh; exact ⟨uid s, hstepPos.1, Nat.le_refl _⟩
        · exact runState_minUid_le_step uid wake t (advance s k) (hVis k (by omega))
      · intro k hhk hkn
        have hne : advance s k ≠ pos := fun hEq =>
          (by omega : k ≠ h) (advance_injective_of_lt hkn hltN hEq)
        exact (hNoOther (advance s k) hne).2.2 (hUnvis k (by omega) hkn)
      · intro k hk1 hkh
        by_cases heq : k = h
        · subst heq; exact hposNS
        · exact hNS k hk1 (by omega)
      · rw [slowCount_succ_eq_of_none, hSC]
        intro i hm
        by_cases hi : i = pos
        · subst hi; simp [hstepPos.2.2] at hm
        · exact (hNoOther i hi).1 _ hm rfl

lemma tokenInv_step_slowBuf (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true)
    {s : Fin n} {t f h rem : Nat}
    (hinv : TokenInv uid wake hw s t (.slowBuf f h rem)) :
    (TokenInv uid wake hw s (t + 1) .dead ∧
      ∃ m, (runState uid wake t).inMsg (advance s h) = some m ∧ m.uid < uid s) ∨
    (match rem with
     | 0 => TokenInv uid wake hw s (t + 1) (.slowMsg f (h + 1))
     | w + 1 => TokenInv uid wake hw s (t + 1) (.slowBuf f h w)) := by
  obtain ⟨hf1, hfh, hhn, hrem, ht, hM, hPPos, hPOther, hVis, hUnvis, hNS, hSC⟩ := hinv
  set pos := advance s h
  have hp2 : 2 ≤ period (uid s) := period_ge_two (hpos s)
  have hts : actTime uid wake hw s < t := by omega
  have hactPos : ((runState uid wake t).nodes pos).active = true :=
    (runState_pending_minUid uid wake t pos hPPos).1
  have hminPos : ((runState uid wake t).nodes pos).minUid = some (uid s) :=
    (runState_pending_minUid uid wake t pos hPPos).2
  have hposNeS : pos ≠ s := before_lap_ne s (by omega) hhn
  have hmyPos : ((runState uid wake t).nodes pos).myUid = uid pos :=
    runState_myUid uid wake t pos
  have huidNe : uid pos ≠ uid s := fun hEq => hposNeS (hinj hEq)
  have hNoOther : ∀ j ≠ pos,
      (∀ m, sentMsg uid wake t j = some m → m.uid ≠ uid s) ∧
      (∀ p, ((runState uid wake (t + 1)).nodes j).pending = some p → p.uid ≠ uid s) ∧
      (((runState uid wake t).nodes j).minUid ≠ some (uid s) →
        ((runState uid wake (t + 1)).nodes j).minUid ≠ some (uid s)) := fun j hj =>
    no_create_u uid wake hinj hw s j t (Or.inr hts) (hM j) (hPOther j · hj)
  -- Check whether an incoming message at `pos` cancels the pending token `uid s`.
  by_cases hcancel : ∃ m, (runState uid wake t).inMsg pos = some m ∧ m.uid < uid s
  · left
    obtain ⟨m, hinPos, hmLt⟩ := hcancel
    have hstepPos :
        sentMsg uid wake t pos = none ∧
        ∀ p, ((runState uid wake (t + 1)).nodes pos).pending = some p → p.uid ≠ uid s := by
      rw [sentMsg_eq, runState_succ_nodes, stepNode.eq_def, ite_eq_left hactPos]
      unfold stepActive
      rw [hinPos, hminPos]
      by_cases h1 : ((runState uid wake t).nodes pos).isStarter = true ∧
          m.uid = ((runState uid wake t).nodes pos).myUid ∧ m.uid ≤ uid s
      · simp only [ite_eq_left h1]
        exact ⟨True.intro, fun _ h => by contradiction⟩
      · simp only [ite_eq_right h1, ite_eq_left hmLt]
        refine ⟨True.intro, ?_⟩
        intro p hp
        simp at hp
        subst hp
        exact Nat.ne_of_lt hmLt
    refine ⟨⟨by omega, ?_, ?_⟩, m, hinPos, hmLt⟩
    · intro i msg hmsg
      rw [runState_succ_inMsg] at hmsg
      by_cases hpi : prev i = pos
      · rw [hpi, hstepPos.1] at hmsg; simp at hmsg
      · exact (hNoOther (prev i) hpi).1 msg hmsg
    · intro i p hp
      by_cases hi : i = pos
      · subst hi; exact hstepPos.2 p hp
      · exact (hNoOther i hi).2.1 p hp
  · right
    have htickEq :
        stepNode ((runState uid wake t).nodes pos) ((runState uid wake t).inMsg pos) (wake t pos) =
          tickPending ((runState uid wake t).nodes pos) := by
      rw [stepNode.eq_def, ite_eq_left hactPos]
      unfold stepActive
      cases hin : (runState uid wake t).inMsg pos with
      | none => rfl
      | some m =>
        rw [hminPos]
        have hmGe : uid s ≤ m.uid := by
          by_contra hlt
          exact hcancel ⟨m, hin, by omega⟩
        have hnotLt : ¬ m.uid < uid s := by omega
        have hnotE : ¬ (((runState uid wake t).nodes pos).isStarter = true ∧
            m.uid = ((runState uid wake t).nodes pos).myUid ∧ m.uid ≤ uid s) := by
          intro h1
          have hmeq : m.uid = uid s := by omega
          rw [hmyPos, hmeq] at h1
          exact huidNe h1.2.1.symm
        simp [hnotE, hnotLt]
    cases rem with
    | zero =>
      have hstepPos :
          ((runState uid wake (t + 1)).nodes pos).pending = none ∧
          sentMsg uid wake t pos = some { lane := Lane.slow, uid := uid s } := by
        rw [runState_succ_nodes, sentMsg_eq, htickEq]
        unfold tickPending
        rw [hPPos]
        exact ⟨rfl, rfl⟩
      have htime : t + 1 = actTime uid wake hw s + f + (h + 1 - f) * period (uid s) := by
        have hsub : h + 1 - f = (h - f) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨hf1, by omega, by omega, htime, ?_, ?_, ?_, ?_, ?_, hNS, ?_⟩
      · rw [runState_succ_inMsg, prev_forward, hstepPos.2]
      · intro i m hne hm
        rw [runState_succ_inMsg] at hm
        have hpi : prev i ≠ pos := by
          intro hEq
          have hi : i = advance pos 1 := (prev_eq_iff_advance_one i pos).mp hEq
          rw [hi, advance_add] at hne
          exact hne rfl
        exact (hNoOther (prev i) hpi).1 m hm
      · intro i p hp
        by_cases hi : i = pos
        · subst hi; simp [hstepPos.1] at hp
        · exact (hNoOther i hi).2.1 p hp
      · intro k hk
        exact runState_minUid_le_step uid wake t (advance s k) (hVis k (by omega))
      · intro k hhk hkn
        have hne : advance s k ≠ pos := fun hEq =>
          (by omega : k ≠ h) (advance_injective_of_lt hkn hhn hEq)
        exact (hNoOther (advance s k) hne).2.2 (hUnvis k (by omega) hkn)
      · rw [slowCount_succ_eq_add_one uid wake (uid s) t pos hstepPos.2]
        · omega
        · intro i hi hm
          exact (hNoOther i hi).1 _ hm rfl
    | succ w =>
      have hstepPos :
          ((runState uid wake (t + 1)).nodes pos).pending =
            some { uid := uid s, waitLeft := w } ∧
          sentMsg uid wake t pos = none := by
        rw [runState_succ_nodes, sentMsg_eq, htickEq]
        unfold tickPending
        rw [hPPos]
        exact ⟨rfl, rfl⟩
      refine ⟨hf1, hfh, hhn, by omega, by omega, ?_, hstepPos.1, ?_, ?_, ?_, hNS, ?_⟩
      · intro i m hm
        rw [runState_succ_inMsg] at hm
        by_cases hpi : prev i = pos
        · rw [hpi, hstepPos.2] at hm; simp at hm
        · exact (hNoOther (prev i) hpi).1 m hm
      · intro i p hne hp
        exact (hNoOther i hne).2.1 p hp
      · intro k hk
        exact runState_minUid_le_step uid wake t (advance s k) (hVis k hk)
      · intro k hhk hkn
        have hne : advance s k ≠ pos := fun hEq =>
          (by omega : k ≠ h) (advance_injective_of_lt hkn hhn hEq)
        exact (hNoOther (advance s k) hne).2.2 (hUnvis k hhk hkn)
      · rw [slowCount_succ_eq_of_none, hSC]
        intro i hm
        by_cases hi : i = pos
        · subst hi; simp [hstepPos.2] at hm
        · exact (hNoOther i hi).1 _ hm rfl

lemma tokenInv_step_slowMsg (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true)
    {s : Fin n} {t f h : Nat}
    (hinv : TokenInv uid wake hw s t (.slowMsg f h)) :
    (h = n ∧ TokenInv uid wake hw s (t + 1) .dead) ∨
    (h < n ∧ ∃ cur, ((runState uid wake t).nodes (advance s h)).minUid = some cur ∧
      ((uid s < cur ∧ TokenInv uid wake hw s (t + 1) (.slowBuf f h (period (uid s) - 2))) ∨
       (cur ≤ uid s ∧ TokenInv uid wake hw s (t + 1) .dead))) := by
  obtain ⟨hf1, hfh, hhn, ht, hinPos, hMOther, hP, hVis, hUnvis, hNS, hSC⟩ := hinv
  set pos := advance s h
  have hp2 : 2 ≤ period (uid s) := period_ge_two (hpos s)
  have hts : actTime uid wake hw s < t := by omega
  have hactPos : ((runState uid wake t).nodes pos).active = true :=
    no_slow_arrival_at_asleep uid wake t pos hinPos rfl
  obtain ⟨cur, hcur⟩ := runState_active_minUid uid wake t pos hactPos
  have hNoOther : ∀ j ≠ pos,
      (∀ m, sentMsg uid wake t j = some m → m.uid ≠ uid s) ∧
      (∀ p, ((runState uid wake (t + 1)).nodes j).pending = some p → p.uid ≠ uid s) ∧
      (((runState uid wake t).nodes j).minUid ≠ some (uid s) →
        ((runState uid wake (t + 1)).nodes j).minUid ≠ some (uid s)) := fun j hj =>
    no_create_u uid wake hinj hw s j t (Or.inr hts) (hMOther j · hj) (hP j)
  by_cases hheq : h = n
  · left
    have hposS : pos = s := by simp [pos, hheq]
    have hcurLe : cur ≤ uid s := by
      have h0 := hVis 0 (by omega)
      rw [advance_zero] at h0
      obtain ⟨c0, hc0, hc0le⟩ := h0
      rw [hposS] at hcur
      rw [hcur] at hc0
      simp at hc0; omega
    have hnotLt : ¬ uid s < cur := by omega
    refine ⟨hheq, by omega, ?_, ?_⟩
    · intro i m hm
      rw [runState_succ_inMsg] at hm
      by_cases hpi : prev i = pos
      · rw [hpi, sentMsg_eq, stepNode.eq_def, ite_eq_left hactPos] at hm
        have ⟨_, hp⟩ := stepActive_out_slow _ _ hm
        exact hP pos _ hp
      · exact (hNoOther (prev i) hpi).1 m hm
    · intro i p hp
      by_cases hi : i = pos
      · subst hi
        rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left hactPos] at hp
        unfold stepActive at hp
        rw [hinPos, hcur] at hp
        by_cases h1 : ((runState uid wake t).nodes pos).isStarter = true ∧
            uid s = ((runState uid wake t).nodes pos).myUid ∧ uid s ≤ cur
        · simp only [ite_eq_left h1] at hp
          contradiction
        · simp only [h1, hnotLt, ↓reduceIte] at hp
          unfold tickPending at hp
          cases hstP : ((runState uid wake t).nodes pos).pending with
          | none => simp [hstP] at hp
          | some q =>
            rcases q with ⟨qu, qw⟩
            cases qw with
            | zero => simp [hstP] at hp
            | succ w =>
              simp [hstP] at hp
              subst hp
              exact hP pos ⟨qu, w + 1⟩ hstP
      · exact (hNoOther i hi).2.1 p hp
  · right
    have hltN : h < n := by omega
    have hposNeS : pos ≠ s := before_lap_ne s (by omega) hltN
    have hmyPos : ((runState uid wake t).nodes pos).myUid = uid pos :=
      runState_myUid uid wake t pos
    have huidNe : uid s ≠ uid pos := fun hEq => hposNeS (hinj hEq).symm
    have hnotE : ¬ (((runState uid wake t).nodes pos).isStarter = true ∧
        uid s = ((runState uid wake t).nodes pos).myUid ∧ uid s ≤ cur) := by
      intro h1; rw [hmyPos] at h1; exact huidNe h1.2.1
    refine ⟨hltN, cur, hcur, ?_⟩
    by_cases hltCur : uid s < cur
    · left
      have hstepPos :
          ((runState uid wake (t + 1)).nodes pos).minUid = some (uid s) ∧
          ((runState uid wake (t + 1)).nodes pos).pending =
            some { uid := uid s, waitLeft := period (uid s) - 2 } ∧
          sentMsg uid wake t pos = none := by
        rw [runState_succ_nodes, sentMsg_eq, stepNode.eq_def, ite_eq_left hactPos]
        unfold stepActive
        simp only [hinPos, hcur, ite_eq_right hnotE, ite_eq_left hltCur]
        trivial
      refine ⟨hltCur, hf1, by omega, hltN, Nat.le_refl _, by omega, ?_, hstepPos.2.1, ?_, ?_, ?_, hNS, ?_⟩
      · intro i m hm
        rw [runState_succ_inMsg] at hm
        by_cases hpi : prev i = pos
        · rw [hpi, hstepPos.2.2] at hm; simp at hm
        · exact (hNoOther (prev i) hpi).1 m hm
      · intro i p hne hp
        exact (hNoOther i hne).2.1 p hp
      · intro k hk
        by_cases hkh : k = h
        · subst hkh; exact ⟨uid s, hstepPos.1, Nat.le_refl _⟩
        · exact runState_minUid_le_step uid wake t (advance s k) (hVis k (by omega))
      · intro k hhk hkn
        have hne : advance s k ≠ pos := fun hEq =>
          (by omega : k ≠ h) (advance_injective_of_lt hkn hltN hEq)
        exact (hNoOther (advance s k) hne).2.2 (hUnvis k (by omega) hkn)
      · rw [slowCount_succ_eq_of_none, hSC]
        intro i hm
        by_cases hi : i = pos
        · subst hi; simp [hstepPos.2.2] at hm
        · exact (hNoOther i hi).1 _ hm rfl
    · right
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro i m hm
        rw [runState_succ_inMsg] at hm
        by_cases hpi : prev i = pos
        · rw [hpi, sentMsg_eq, stepNode.eq_def, ite_eq_left hactPos] at hm
          have ⟨_, hp⟩ := stepActive_out_slow _ _ hm
          exact hP pos _ hp
        · exact (hNoOther (prev i) hpi).1 m hm
      · intro i p hp
        by_cases hi : i = pos
        · subst hi
          rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left hactPos] at hp
          unfold stepActive at hp
          simp only [hinPos, hcur, ite_eq_right hnotE, ite_eq_right hltCur] at hp
          unfold tickPending at hp
          cases hstP : ((runState uid wake t).nodes pos).pending with
          | none => simp [hstP] at hp
          | some q =>
            rcases q with ⟨qu, qw⟩
            cases qw with
            | zero => simp [hstP] at hp
            | succ w =>
              simp [hstP] at hp
              subst hp
              exact hP pos ⟨qu, w + 1⟩ hstP
        · exact (hNoOther i hi).2.1 p hp

lemma tokenInv_step_dead (hinj : Function.Injective uid) (hw : ∃ t i, wake t i = true)
    {s : Fin n} {t : Nat}
    (hinv : TokenInv uid wake hw s t .dead) :
    TokenInv uid wake hw s (t + 1) .dead := by
  obtain ⟨hts, hM, hP⟩ := hinv
  refine ⟨by omega, ?_, ?_⟩
  · intro i m hm
    rw [runState_succ_inMsg] at hm
    exact (no_create_u uid wake hinj hw s (prev i) t (Or.inr hts) (hM _) (hP _)).1 m hm
  · intro i p hp
    exact (no_create_u uid wake hinj hw s i t (Or.inr hts) (hM _) (hP _)).2.1 p hp

theorem tokenInv_exists (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {s : Fin n} (hs : isStarterFinal uid wake hw s = true)
    (t : Nat) : ∃ st, TokenInv uid wake hw s t st := by
  induction t with
  | zero => exact ⟨.unborn, tokenInv_zero uid wake hw s⟩
  | succ t ih =>
    obtain ⟨st, hinv⟩ := ih
    cases st with
    | unborn =>
      rcases tokenInv_step_unborn uid wake hinj hw hs hinv with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨.unborn, h⟩
      · exact ⟨.fast 1, h⟩
    | fast h =>
      rcases tokenInv_step_fast uid wake hpos hinj hw hinv with
        ⟨_, hd⟩ | ⟨_, _, hf⟩ | ⟨_, _, _, _, ⟨_, hb⟩ | ⟨_, hd⟩⟩
      · exact ⟨.dead, hd⟩
      · exact ⟨.fast (h + 1), hf⟩
      · exact ⟨.slowBuf h h (period (uid s) - 2), hb⟩
      · exact ⟨.dead, hd⟩
    | slowBuf f h rem =>
      rcases tokenInv_step_slowBuf uid wake hpos hinj hw hinv with ⟨hd, _⟩ | hstep
      · exact ⟨.dead, hd⟩
      · cases rem with
        | zero => exact ⟨.slowMsg f (h + 1), hstep⟩
        | succ w => exact ⟨.slowBuf f h w, hstep⟩
    | slowMsg f h =>
      rcases tokenInv_step_slowMsg uid wake hpos hinj hw hinv with
        ⟨_, hd⟩ | ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hd⟩⟩
      · exact ⟨.dead, hd⟩
      · exact ⟨.slowBuf f h (period (uid s) - 2), hb⟩
      · exact ⟨.dead, hd⟩
    | dead =>
      exact ⟨.dead, tokenInv_step_dead uid wake hinj hw hinv⟩

/-! ### Non-Minimum Starters Cannot Pass `minStarter` and Never Elect -/

def BelowMin (hw : ∃ t i, wake t i = true) (s : Fin n) : TokenStatus → Prop
  | .unborn => True
  | .fast h => h ≤ dist s (minStarter uid wake hw)
  | .slowBuf _ h _ => h < dist s (minStarter uid wake hw)
  | .slowMsg _ h => h ≤ dist s (minStarter uid wake hw)
  | .dead => True

lemma nonmin_below_minStarter (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {s : Fin n}
    (hs : isStarterFinal uid wake hw s = true) (hne : s ≠ minStarter uid wake hw)
    (t : Nat) :
    ∃ st, TokenInv uid wake hw s t st ∧ BelowMin uid wake hw s st := by
  set sMin := minStarter uid wake hw
  have hsMin : isStarterFinal uid wake hw sMin = true := minStarter_isStarter uid wake hw
  have hltUid : uid sMin < uid s := by
    have hle : uid sMin ≤ uid s := minStarter_le_starter uid wake hw hs
    have hneUid : uid sMin ≠ uid s := fun hEq => hne (hinj hEq).symm
    omega
  have hdPos : 0 < dist s sMin := dist_pos hne
  induction t with
  | zero => exact ⟨.unborn, tokenInv_zero uid wake hw s, trivial⟩
  | succ t ih =>
    obtain ⟨st, hinv, hbm⟩ := ih
    cases st with
    | unborn =>
      rcases tokenInv_step_unborn uid wake hinj hw hs hinv with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨.unborn, h, trivial⟩
      · exact ⟨.fast 1, h, by change 1 ≤ dist s sMin; omega⟩
    | fast h =>
      change h ≤ dist s sMin at hbm
      have hdmLt : dist s sMin < n := dist_lt s sMin
      rcases tokenInv_step_fast uid wake hpos hinj hw hinv with
        ⟨_, hd⟩ | ⟨_, hactF, hf⟩ | ⟨_, hactT, cur, hcur, ⟨hltCur, hb⟩ | ⟨_, hd⟩⟩
      · exact ⟨.dead, hd, trivial⟩
      · refine ⟨.fast (h + 1), hf, ?_⟩
        change h + 1 ≤ dist s sMin
        by_contra hgt
        have hEq : h = dist s sMin := by omega
        have hposEq : advance s h = sMin := by rw [hEq, advance_dist]
        have hinPos := hinv.2.2.2.1
        rw [hposEq] at hinPos hactF
        have hactT := (active_at_fast_arrival_iff_starter uid wake hw hinPos).mpr hsMin
        simp [hactF] at hactT
      · refine ⟨.slowBuf h h (period (uid s) - 2), hb, ?_⟩
        change h < dist s sMin
        by_contra hge
        have hEq : h = dist s sMin := by omega
        have hposEq : advance s h = sMin := by rw [hEq, advance_dist]
        rw [hposEq] at hcur hactT
        have hstMin : ((runState uid wake t).nodes sMin).isStarter = true := by
          have hltT := (active_iff_actTime_lt uid wake hw t sMin).mp hactT
          rw [isStarter_eq_final_of_gt uid wake hw sMin hltT]
          exact hsMin
        have hcurLe := runState_starter_minUid_le uid wake t sMin hstMin hcur
        omega
      · exact ⟨.dead, hd, trivial⟩
    | slowBuf f h rem =>
      change h < dist s sMin at hbm
      rcases tokenInv_step_slowBuf uid wake hpos hinj hw hinv with ⟨hd, _⟩ | hstep
      · exact ⟨.dead, hd, trivial⟩
      · cases rem with
        | zero => exact ⟨.slowMsg f (h + 1), hstep, by change h + 1 ≤ dist s sMin; omega⟩
        | succ w => exact ⟨.slowBuf f h w, hstep, hbm⟩
    | slowMsg f h =>
      change h ≤ dist s sMin at hbm
      rcases tokenInv_step_slowMsg uid wake hpos hinj hw hinv with
        ⟨_, hd⟩ | ⟨_, cur, hcur, ⟨hltCur, hb⟩ | ⟨_, hd⟩⟩
      · exact ⟨.dead, hd, trivial⟩
      · refine ⟨.slowBuf f h (period (uid s) - 2), hb, ?_⟩
        change h < dist s sMin
        by_contra hge
        have hEq : h = dist s sMin := by omega
        have hposEq : advance s h = sMin := by rw [hEq, advance_dist]
        have hinPos := hinv.2.2.2.2.1
        have hactT := no_slow_arrival_at_asleep uid wake t (advance s h) hinPos rfl
        rw [hposEq] at hcur hactT
        have hstMin : ((runState uid wake t).nodes sMin).isStarter = true := by
          have hltT := (active_iff_actTime_lt uid wake hw t sMin).mp hactT
          rw [isStarter_eq_final_of_gt uid wake hw sMin hltT]
          exact hsMin
        have hcurLe := runState_starter_minUid_le uid wake t sMin hstMin hcur
        omega
      · exact ⟨.dead, hd, trivial⟩
    | dead =>
      exact ⟨.dead, tokenInv_step_dead uid wake hinj hw hinv, trivial⟩

/-- No vertex other than `minStarter` can ever be elected. -/
theorem nonmin_never_elected (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {j : Fin n} (hne : j ≠ minStarter uid wake hw)
    (t : Nat) :
    ((runState uid wake t).nodes j).elected = false := by
  by_cases hj : isStarterFinal uid wake hw j = true
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [elected_unchanged_of_inMsg_ne, ih]
      intro m hm
      obtain ⟨st, hinv, hbm⟩ := nonmin_below_minStarter uid wake hpos hinj hw hj hne t
      cases st with
      | unborn => exact hinv.2.1 j m hm
      | fast h =>
        change h ≤ dist j (minStarter uid wake hw) at hbm
        have hltN : h < n := Nat.lt_of_le_of_lt hbm (dist_lt j _)
        have hnePos : j ≠ advance j h := (before_lap_ne j hinv.1 hltN).symm
        exact hinv.2.2.2.2.1 j m hnePos hm
      | slowBuf f h rem => exact hinv.2.2.2.2.2.1 j m hm
      | slowMsg f h =>
        change h ≤ dist j (minStarter uid wake hw) at hbm
        have hltN : h < n := Nat.lt_of_le_of_lt hbm (dist_lt j _)
        have hnePos : j ≠ advance j h := (before_lap_ne j (Nat.le_trans hinv.1 (Nat.le_of_lt hinv.2.1)) hltN).symm
        exact hinv.2.2.2.2.2.1 j m hnePos hm
      | dead => exact hinv.2.1 j m hm
  · apply nonstarter_never_elected uid wake t j
    cases hs : ((runState uid wake t).nodes j).isStarter
    · rfl
    · exact absurd (isStarter_imp_final uid wake hw t j hs) hj

/-! ### Minimum Starter Completes a Full Lap, Elects, Meets Deadline, and Silences Ring -/

lemma minStarter_unborn_until_actTime (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) :
    let sMin := minStarter uid wake hw
    ∀ t ≤ actTime uid wake hw sMin,
      TokenInv uid wake hw sMin t .unborn ∧
      ((runState uid wake t).nodes sMin).elected = false := by
  set sMin := minStarter uid wake hw
  have hsMin := minStarter_isStarter uid wake hw
  dsimp only
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨tokenInv_zero uid wake hw sMin, rfl⟩
  | succ t ih =>
    intro hle
    have ⟨hinv, hel⟩ := ih (by omega)
    have hel' : ((runState uid wake (t + 1)).nodes sMin).elected = false := by
      rw [elected_unchanged_of_inMsg_ne, hel]
      exact fun m hm => hinv.2.1 sMin m hm
    rcases tokenInv_step_unborn uid wake hinj hw hsMin hinv with ⟨_, hnext⟩ | ⟨heq, _⟩
    · exact ⟨hnext, hel'⟩
    · change t = actTime uid wake hw sMin at heq
      omega

lemma minStarter_fast_phase (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {f : Nat} (hf1 : 1 ≤ f) (hfn : f ≤ n)
    (hns : ∀ k, 1 ≤ k → k < f → isStarterFinal uid wake hw (advance (minStarter uid wake hw) k) = false) :
    let sMin := minStarter uid wake hw
    TokenInv uid wake hw sMin (actTime uid wake hw sMin + f) (.fast f) ∧
    ∀ t ≤ actTime uid wake hw sMin + f, ((runState uid wake t).nodes sMin).elected = false := by
  set sMin := minStarter uid wake hw
  have hsMin := minStarter_isStarter uid wake hw
  induction f with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ⟨hunb, helTs⟩ := minStarter_unborn_until_actTime uid wake hinj hw
        (actTime uid wake hw sMin) (Nat.le_refl _)
      have hfast1 : TokenInv uid wake hw sMin (actTime uid wake hw sMin + 1) (.fast 1) := by
        rcases tokenInv_step_unborn uid wake hinj hw hsMin hunb with ⟨hlt, _⟩ | ⟨_, hf1⟩
        · change actTime uid wake hw sMin < actTime uid wake hw sMin at hlt
          omega
        · exact hf1
      refine ⟨hfast1, ?_⟩
      intro t ht
      by_cases hle : t ≤ actTime uid wake hw sMin
      · exact (minStarter_unborn_until_actTime uid wake hinj hw t hle).2
      · have hteq : t = actTime uid wake hw sMin + 1 := by omega
        subst hteq
        rw [elected_unchanged_of_inMsg_ne, helTs]
        exact fun m hm => hunb.2.1 sMin m hm
    | succ k' =>
      set h := k' + 1
      have ⟨hinvH, helH⟩ := ih (by omega) (by omega) (fun r hr1 hrh => hns r hr1 (by omega))
      have hltN : h < n := by omega
      have hposNS : isStarterFinal uid wake hw (advance sMin h) = false := hns h (by omega) (by omega)
      have hinPos := hinvH.2.2.2.1
      have hactF : ((runState uid wake (actTime uid wake hw sMin + h)).nodes (advance sMin h)).active = false := by
        cases ha : ((runState uid wake (actTime uid wake hw sMin + h)).nodes (advance sMin h)).active
        · rfl
        · have := (active_at_fast_arrival_iff_starter uid wake hw hinPos).mp ha
          simp [hposNS] at this
      have hnext : TokenInv uid wake hw sMin (actTime uid wake hw sMin + (h + 1)) (.fast (h + 1)) := by
        have hstep := tokenInv_step_fast uid wake hpos hinj hw hinvH
        rcases hstep with ⟨heq, _⟩ | ⟨_, _, hf⟩ | ⟨_, hactT, _, _, _⟩
        · omega
        · simpa [Nat.add_assoc] using hf
        · simp [hactF] at hactT
      refine ⟨hnext, ?_⟩
      intro t ht
      by_cases hle : t ≤ actTime uid wake hw sMin + h
      · exact helH t hle
      · have hteq : t = actTime uid wake hw sMin + h + 1 := by omega
        subst hteq
        rw [elected_unchanged_of_inMsg_ne, helH _ (Nat.le_refl _)]
        intro m hm
        have hne : sMin ≠ advance sMin h := (before_lap_ne sMin (by omega) hltN).symm
        exact hinvH.2.2.2.2.1 sMin m hne hm

lemma minStarter_slow_hop (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {f h t₀ : Nat}
    (hinv0 : TokenInv uid wake hw (minStarter uid wake hw) t₀
      (.slowBuf f h (period (uid (minStarter uid wake hw)) - 2)))
    (hel0 : ((runState uid wake t₀).nodes (minStarter uid wake hw)).elected = false) :
    let sMin := minStarter uid wake hw
    let m := uid sMin
    TokenInv uid wake hw sMin (t₀ + period m - 1) (.slowMsg f (h + 1)) ∧
    ∀ t, t₀ ≤ t → t ≤ t₀ + period m - 1 → ((runState uid wake t).nodes sMin).elected = false := by
  set sMin := minStarter uid wake hw
  set m := uid sMin
  have hp2 : 2 ≤ period m := period_ge_two (hpos sMin)
  have hinner : ∀ d ≤ period m - 2,
      TokenInv uid wake hw sMin (t₀ + d) (.slowBuf f h (period m - 2 - d)) ∧
      ∀ t, t₀ ≤ t → t ≤ t₀ + d → ((runState uid wake t).nodes sMin).elected = false := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by simpa using hinv0, ?_⟩
      intro t h1 h2
      have : t = t₀ := by omega
      subst this; exact hel0
    | succ d ih =>
      intro hdle
      have ⟨hinvD, helD⟩ := ih (by omega)
      set w := period m - 2 - (d + 1)
      have hremEq : period m - 2 - d = w + 1 := by omega
      rw [hremEq] at hinvD
      have hnext : TokenInv uid wake hw sMin (t₀ + d + 1) (.slowBuf f h w) := by
        rcases tokenInv_step_slowBuf uid wake hpos hinj hw hinvD with ⟨_, msg, hmsg, hlt⟩ | hok
        · have hge : m ≤ msg.uid := minStarter_le_inMsg uid wake hw (t₀ + d) (advance sMin h) hmsg
          omega
        · exact hok
      refine ⟨by simpa [Nat.add_assoc] using hnext, ?_⟩
      intro t h1 h2
      by_cases hle : t ≤ t₀ + d
      · exact helD t h1 hle
      · have hteq : t = t₀ + d + 1 := by omega
        subst hteq
        rw [elected_unchanged_of_inMsg_ne, helD (t₀ + d) (by omega) (Nat.le_refl _)]
        exact fun msg hmsg => hinvD.2.2.2.2.2.1 sMin msg hmsg
  have ⟨hinvEnd, helEnd⟩ := hinner (period m - 2) (Nat.le_refl _)
  rw [Nat.sub_self] at hinvEnd
  have hmsg : TokenInv uid wake hw sMin (t₀ + (period m - 2) + 1) (.slowMsg f (h + 1)) := by
    rcases tokenInv_step_slowBuf uid wake hpos hinj hw hinvEnd with ⟨_, msg, hmsg, hlt⟩ | hok
    · have hge : m ≤ msg.uid := minStarter_le_inMsg uid wake hw _ (advance sMin h) hmsg
      omega
    · exact hok
  have htimeEq : t₀ + period m - 1 = t₀ + (period m - 2) + 1 := by omega
  dsimp only
  rw [htimeEq]
  refine ⟨hmsg, ?_⟩
  intro t h1 h2
  by_cases hle : t ≤ t₀ + (period m - 2)
  · exact helEnd t h1 hle
  · have hteq : t = t₀ + (period m - 2) + 1 := by omega
    subst hteq
    rw [elected_unchanged_of_inMsg_ne, helEnd _ (by omega) (Nat.le_refl _)]
    exact fun msg hmsg => hinvEnd.2.2.2.2.2.1 sMin msg hmsg

/-- `minStarter`'s token completes a full `n`-hop lap (fast if sole starter, or
    fast+slow otherwise), arrives back at `minStarter` at an exact boundary `t_arr`
    meeting the deadline bound, with no node elected prior to `t_arr + 1`. -/
theorem minStarter_reaches_lap (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) :
    let sMin := minStarter uid wake hw
    let w0 := firstWake wake hw
    ∃ t_arr,
      actTime uid wake hw sMin + n ≤ t_arr ∧
      w0 + n ≤ t_arr ∧
      t_arr + 1 ≤ w0 + n + n * period (uid sMin) ∧
      t_arr - w0 ≤ n + n * period (uid sMin) ∧
      (TokenInv uid wake hw sMin t_arr (.fast n) ∨
        ∃ f, TokenInv uid wake hw sMin t_arr (.slowMsg f n)) ∧
      (∀ t ≤ t_arr, ∀ i, ((runState uid wake t).nodes i).elected = false) := by
  set sMin := minStarter uid wake hw
  set w0 := firstWake wake hw
  set m := uid sMin
  have hsMin := minStarter_isStarter uid wake hw
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp2 : 2 ≤ period m := period_ge_two (hpos sMin)
  obtain ⟨a, ha⟩ := firstWake_spec wake hw
  have ⟨haStarter, haAct⟩ := firstWake_node_isStarter uid wake hw ha
  have hAllNotEl : ∀ t_arr,
      (∀ t ≤ t_arr, ((runState uid wake t).nodes sMin).elected = false) →
      (∀ t ≤ t_arr, ∀ i, ((runState uid wake t).nodes i).elected = false) := by
    intro t_arr hS t ht i
    by_cases hi : i = sMin
    · subst hi; exact hS t ht
    · exact nonmin_never_elected uid wake hpos hinj hw hi t
  by_cases hother : ∃ k, 1 ≤ k ∧ k < n ∧ isStarterFinal uid wake hw (advance sMin k) = true
  · -- Multiple starters: let `f` be the first clockwise starter after `sMin`.
    set f := natMin (fun k => 1 ≤ k ∧ k < n ∧ isStarterFinal uid wake hw (advance sMin k) = true) hother
    have ⟨hf1, hfn, hfStarter⟩ := natMin_spec hother
    have hfMin : ∀ k, 1 ≤ k → k < f → isStarterFinal uid wake hw (advance sMin k) = false := by
      intro k hk1 hkf
      cases h : isStarterFinal uid wake hw (advance sMin k)
      · rfl
      · exact absurd ⟨hk1, by omega, h⟩ (natMin_min hother hkf)
    have ⟨hfastF, helFast⟩ := minStarter_fast_phase uid wake hpos hinj hw hf1 (by omega) hfMin
    -- At hop `f`, `advance sMin f` is a starter and converts `fast m` to `slow m`.
    have hinPos := hfastF.2.2.2.1
    have hactF : ((runState uid wake (actTime uid wake hw sMin + f)).nodes (advance sMin f)).active = true :=
      (active_at_fast_arrival_iff_starter uid wake hw hinPos).mpr hfStarter
    have hbufF : TokenInv uid wake hw sMin (actTime uid wake hw sMin + f + 1)
        (.slowBuf f f (period m - 2)) := by
      rcases tokenInv_step_fast uid wake hpos hinj hw hfastF with
        ⟨heq, _⟩ | ⟨_, hactFalse, _⟩ | ⟨_, _, cur, hcur, ⟨_, hb⟩ | ⟨hcurLe, _⟩⟩
      · omega
      · exact absurd hactF (by simpa using hactFalse)
      · exact hb
      · exfalso
        have hmLe : m ≤ cur := minStarter_le_minUid uid wake hw _ (advance sMin f) hcur
        change cur ≤ m at hcurLe
        have hmEq : cur = m := Nat.le_antisymm hcurLe hmLe
        rw [hmEq] at hcur
        exact hfastF.2.2.2.2.2.2.2.1 f (Nat.le_refl f) hfn hcur
    have helBufF : ∀ t ≤ actTime uid wake hw sMin + f + 1,
        ((runState uid wake t).nodes sMin).elected = false := by
      intro t ht
      by_cases hle : t ≤ actTime uid wake hw sMin + f
      · exact helFast t hle
      · have hteq : t = actTime uid wake hw sMin + f + 1 := by omega
        subst hteq
        rw [elected_unchanged_of_inMsg_ne, helFast _ (Nat.le_refl _)]
        intro msg hmsg
        have hne : sMin ≠ advance sMin f := (before_lap_ne sMin hf1 hfn).symm
        exact hfastF.2.2.2.2.1 sMin msg hne hmsg
    -- Slow phase induction for `r` hops (`1 ≤ r ≤ n - f`), reaching `h = f + r`.
    have hslowInd : ∀ r, 1 ≤ r → f + r ≤ n →
        TokenInv uid wake hw sMin (actTime uid wake hw sMin + f + r * period m)
          (.slowMsg f (f + r)) ∧
        ∀ t ≤ actTime uid wake hw sMin + f + r * period m,
          ((runState uid wake t).nodes sMin).elected = false := by
      intro r
      induction r with
      | zero => intro h0; omega
      | succ r' ih =>
        intro _ hfr
        cases r' with
        | zero =>
          have ⟨hmsg1, hel1⟩ := minStarter_slow_hop uid wake hpos hinj hw hbufF
            (helBufF _ (Nat.le_refl _))
          have htime : actTime uid wake hw sMin + f + 1 + period m - 1 =
              actTime uid wake hw sMin + f + 1 * period m := by omega
          rw [htime] at hmsg1 hel1
          refine ⟨hmsg1, ?_⟩
          intro t ht
          by_cases hle : t ≤ actTime uid wake hw sMin + f + 1
          · exact helBufF t hle
          · exact hel1 t (by omega) ht
        | succ r'' =>
          set r1 := r'' + 1
          have ⟨hmsgR, helR⟩ := ih (by omega) (by omega)
          have hltN : f + r1 < n := by omega
          have hbufNext : TokenInv uid wake hw sMin
              (actTime uid wake hw sMin + f + r1 * period m + 1)
              (.slowBuf f (f + r1) (period m - 2)) := by
            rcases tokenInv_step_slowMsg uid wake hpos hinj hw hmsgR with
              ⟨heq, _⟩ | ⟨_, cur, hcur, ⟨_, hb⟩ | ⟨hcurLe, _⟩⟩
            · omega
            · exact hb
            · exfalso
              have hmLe : m ≤ cur := minStarter_le_minUid uid wake hw _ (advance sMin (f + r1)) hcur
              change cur ≤ m at hcurLe
              have hmEq : cur = m := Nat.le_antisymm hcurLe hmLe
              rw [hmEq] at hcur
              exact hmsgR.2.2.2.2.2.2.2.2.1 (f + r1) (Nat.le_refl _) hltN hcur
          have helBufNext : ∀ t ≤ actTime uid wake hw sMin + f + r1 * period m + 1,
              ((runState uid wake t).nodes sMin).elected = false := by
            intro t ht
            by_cases hle : t ≤ actTime uid wake hw sMin + f + r1 * period m
            · exact helR t hle
            · have hteq : t = actTime uid wake hw sMin + f + r1 * period m + 1 := by omega
              subst hteq
              rw [elected_unchanged_of_inMsg_ne, helR _ (Nat.le_refl _)]
              intro msg hmsg
              have hne : sMin ≠ advance sMin (f + r1) := (before_lap_ne sMin (by omega) hltN).symm
              exact hmsgR.2.2.2.2.2.1 sMin msg hne hmsg
          have ⟨hmsgNext, helNext⟩ := minStarter_slow_hop uid wake hpos hinj hw hbufNext
            (helBufNext _ (Nat.le_refl _))
          have htime : actTime uid wake hw sMin + f + r1 * period m + 1 + period m - 1 =
              actTime uid wake hw sMin + f + (r1 + 1) * period m := by
            rw [Nat.add_right_comm _ 1 (period m), Nat.add_sub_cancel,
              Nat.add_mul r1 1, Nat.one_mul, ← Nat.add_assoc]
          have hhop : f + r1 + 1 = f + (r1 + 1) := by omega
          rw [htime, hhop] at hmsgNext
          rw [htime] at helNext
          refine ⟨hmsgNext, ?_⟩
          intro t ht
          by_cases hle : t ≤ actTime uid wake hw sMin + f + r1 * period m + 1
          · exact helBufNext t hle
          · exact helNext t (by omega) ht
    have ⟨hmsgN, helN⟩ := hslowInd (n - f) (by omega) (by omega)
    rw [show f + (n - f) = n by omega] at hmsgN
    set t_arr := actTime uid wake hw sMin + f + (n - f) * period m
    -- Bound `actTime sMin + f ≤ w0 + n - 1`.
    have hactPlusF : actTime uid wake hw sMin + f ≤ w0 + n - 1 := by
      by_cases hsa : sMin = a
      · rw [hsa, haAct]; omega
      · have hactLe : actTime uid wake hw sMin ≤ w0 + dist a sMin - 1 :=
          starter_actTime_le_of_ne_first uid wake hw ha hsMin hsa
        have hdPos : 0 < dist sMin a := dist_pos hsa
        have hdLt : dist sMin a < n := dist_lt sMin a
        have hfLe : f ≤ dist sMin a := by
          apply natMin_le hother
          refine ⟨hdPos, hdLt, ?_⟩
          rw [advance_dist]; exact haStarter
        have hswap := dist_swap hsa
        omega
    have hgLe : (n - f) * period m ≤ (n - 1) * period m :=
      Nat.mul_le_mul_right (period m) (by omega)
    have hgLeN : (n - 1) * period m ≤ n * period m :=
      Nat.mul_le_mul_right (period m) (by omega)
    have hge1 : n - f ≤ (n - f) * period m := by
      calc n - f = (n - f) * 1 := (Nat.mul_one _).symm
        _ ≤ (n - f) * period m := Nat.mul_le_mul_left _ (by omega)
    have hactGeW0 : w0 ≤ actTime uid wake hw sMin := actTime_ge_firstWake uid wake hw sMin
    dsimp only
    refine ⟨t_arr, by omega, by omega, ?_, ?_, Or.inr ⟨f, hmsgN⟩, hAllNotEl t_arr helN⟩
    · change t_arr + 1 ≤ w0 + n + n * period m
      omega
    · change t_arr - w0 ≤ n + n * period m
      omega
  · -- Sole starter: `sMin` is the unique starter, so `sMin = a` and its token completes a fast lap.
    have hnsAll : ∀ k, 1 ≤ k → k < n → isStarterFinal uid wake hw (advance sMin k) = false := by
      intro k hk1 hkn
      cases h : isStarterFinal uid wake hw (advance sMin k)
      · rfl
      · exact absurd ⟨k, hk1, hkn, h⟩ hother
    have hsMinEqA : sMin = a := by
      by_contra hne
      have hdPos : 0 < dist sMin a := dist_pos hne
      have hdLt : dist sMin a < n := dist_lt sMin a
      have hfalse := hnsAll (dist sMin a) hdPos hdLt
      rw [advance_dist] at hfalse
      simp [haStarter] at hfalse
    have hactS : actTime uid wake hw sMin = w0 := by rw [hsMinEqA, haAct]
    have ⟨hfastN, helN⟩ := minStarter_fast_phase uid wake hpos hinj hw hn (Nat.le_refl n) hnsAll
    have hnp : 1 ≤ n * period m := by
      have : 1 * 2 ≤ n * period m := Nat.mul_le_mul hn hp2
      omega
    dsimp only
    refine ⟨actTime uid wake hw sMin + n, Nat.le_refl _, by omega, ?_, ?_,
      Or.inl hfastN, hAllNotEl _ helN⟩
    · change actTime uid wake hw sMin + n + 1 ≤ w0 + n + n * period m
      omega
    · change actTime uid wake hw sMin + n - w0 ≤ n + n * period m
      omega

/-- Given a lap-completion boundary `t_arr` for `minStarter`, `minStarter` is uniquely
    and persistently elected from `t_arr + 1` onward, and the entire ring is completely
    quiet from round `t_arr` onward (including at `t_arr` itself). -/
theorem minStarter_elected_and_quiet
    (hw : ∃ t i, wake t i = true) {t_arr : Nat}
    (hw0n : firstWake wake hw + n ≤ t_arr)
    (hlap : TokenInv uid wake hw (minStarter uid wake hw) t_arr (.fast n) ∨
      ∃ f, TokenInv uid wake hw (minStarter uid wake hw) t_arr (.slowMsg f n)) :
    let sMin := minStarter uid wake hw
    (∀ t ≥ t_arr + 1, ((runState uid wake t).nodes sMin).elected = true) ∧
    (∀ t ≥ t_arr, ∀ i, sentMsg uid wake t i = none) := by
  set sMin := minStarter uid wake hw
  set m := uid sMin
  have hsMin := minStarter_isStarter uid wake hw
  -- At `t_arr`, every node is active, has `minUid = some m`, and `pending = none`.
  have hallAct : ∀ i, ((runState uid wake t_arr).nodes i).active = true := fun i =>
    runState_active_mono_le uid wake hw0n i (all_active_by_firstWake_add_n uid wake hw i)
  have hallMin : ∀ i, ((runState uid wake t_arr).nodes i).minUid = some m := by
    intro i
    have hvis : ∃ c, ((runState uid wake t_arr).nodes (advance sMin (dist sMin i))).minUid = some c ∧ c ≤ m := by
      rcases hlap with hf | ⟨f, hs⟩
      · exact hf.2.2.2.2.2.2.1 (dist sMin i) (dist_lt sMin i)
      · exact hs.2.2.2.2.2.2.2.1 (dist sMin i) (dist_lt sMin i)
    rw [advance_dist] at hvis
    obtain ⟨c, hc, hcm⟩ := hvis
    have hmc : m ≤ c := minStarter_le_minUid uid wake hw t_arr i hc
    have hEq : c = m := by omega
    rw [hc, hEq]
  have hallPendNone : ∀ i, ((runState uid wake t_arr).nodes i).pending = none := by
    intro i
    cases hp : ((runState uid wake t_arr).nodes i).pending with
    | none => rfl
    | some p =>
      exfalso
      have ⟨_, hpmin⟩ := runState_pending_minUid uid wake t_arr i hp
      rw [hallMin i] at hpmin
      simp at hpmin
      rcases hlap with hf | ⟨f, hs⟩
      · exact hf.2.2.2.2.2.1 i p hp hpmin.symm
      · exact hs.2.2.2.2.2.2.1 i p hp hpmin.symm
  have hinSMin : ∃ lane, (runState uid wake t_arr).inMsg sMin = some { lane := lane, uid := m } := by
    rcases hlap with hf | ⟨f, hs⟩
    · refine ⟨Lane.fast, ?_⟩
      have h := hf.2.2.2.1
      rwa [advance_lap] at h
    · refine ⟨Lane.slow, ?_⟩
      have h := hs.2.2.2.2.1
      rwa [advance_lap] at h
  -- Step `t_arr`: `sMin` elects, every node emits `none` and keeps `pending = none` and `minUid = some m`.
  have hel1 : ((runState uid wake (t_arr + 1)).nodes sMin).elected = true := by
    obtain ⟨lane, hin⟩ := hinSMin
    have hst : ((runState uid wake t_arr).nodes sMin).isStarter = true := by
      rw [starters_final_by_firstWake_add_n uid wake hw hw0n sMin]
      exact hsMin
    have hmy := runState_myUid uid wake t_arr sMin
    rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left (hallAct sMin)]
    unfold stepActive
    rw [hin, hallMin sMin]
    have hcond : ((runState uid wake t_arr).nodes sMin).isStarter = true ∧
        m = ((runState uid wake t_arr).nodes sMin).myUid ∧ m ≤ m :=
      ⟨hst, hmy.symm, Nat.le_refl m⟩
    simp [hcond]
  have hstepArr : ∀ i,
      sentMsg uid wake t_arr i = none ∧
      ((runState uid wake (t_arr + 1)).nodes i).active = true ∧
      ((runState uid wake (t_arr + 1)).nodes i).minUid = some m ∧
      ((runState uid wake (t_arr + 1)).nodes i).pending = none := by
    intro i
    have hactI := hallAct i
    have hminI := hallMin i
    have hpendI := hallPendNone i
    rw [sentMsg_eq, runState_succ_nodes, stepNode.eq_def, ite_eq_left hactI]
    unfold stepActive
    cases hin : (runState uid wake t_arr).inMsg i with
    | none =>
      unfold tickPending
      rw [hpendI]
      exact ⟨rfl, hactI, hminI, hpendI⟩
    | some msg =>
      rw [hminI]
      have hmGe : m ≤ msg.uid := minStarter_le_inMsg uid wake hw t_arr i hin
      have hnotLt : ¬ msg.uid < m := by omega
      by_cases h1 : ((runState uid wake t_arr).nodes i).isStarter = true ∧
          msg.uid = ((runState uid wake t_arr).nodes i).myUid ∧ msg.uid ≤ m
      · simp only [ite_eq_left h1]
        exact ⟨True.intro, hactI, True.intro, True.intro⟩
      · simp only [h1, hnotLt, ↓reduceIte]
        unfold tickPending
        rw [hpendI]
        exact ⟨rfl, hactI, hminI, hpendI⟩
  -- Quietness propagates inductively from `t_arr + 1` forever.
  have hquietAfter : ∀ d,
      (∀ i, ((runState uid wake (t_arr + 1 + d)).nodes i).active = true ∧
            ((runState uid wake (t_arr + 1 + d)).nodes i).pending = none ∧
            (runState uid wake (t_arr + 1 + d)).inMsg i = none) ∧
      (∀ i, sentMsg uid wake (t_arr + 1 + d) i = none) := by
    intro d
    induction d with
    | zero =>
      have hst : ∀ i, ((runState uid wake (t_arr + 1)).nodes i).active = true ∧
            ((runState uid wake (t_arr + 1)).nodes i).pending = none ∧
            (runState uid wake (t_arr + 1)).inMsg i = none := by
        intro i
        refine ⟨(hstepArr i).2.1, (hstepArr i).2.2.2, ?_⟩
        rw [runState_succ_inMsg]
        exact (hstepArr (prev i)).1
      refine ⟨hst, ?_⟩
      intro i
      rw [sentMsg_eq, stepNode.eq_def, ite_eq_left (hst i).1]
      unfold stepActive
      rw [(hst i).2.2]
      unfold tickPending
      rw [(hst i).2.1]
    | succ d ih =>
      obtain ⟨ihSt, ihSent⟩ := ih
      have hst : ∀ i, ((runState uid wake (t_arr + 1 + (d + 1))).nodes i).active = true ∧
            ((runState uid wake (t_arr + 1 + (d + 1))).nodes i).pending = none ∧
            (runState uid wake (t_arr + 1 + (d + 1))).inMsg i = none := by
        intro i
        have hEq : t_arr + 1 + (d + 1) = (t_arr + 1 + d) + 1 := by omega
        rw [hEq]
        refine ⟨?_, ?_, ?_⟩
        · exact runState_active_mono uid wake _ i (ihSt i).1
        · rw [runState_succ_nodes, stepNode.eq_def, ite_eq_left (ihSt i).1]
          unfold stepActive
          simp only [(ihSt i).2.2, tickPending, (ihSt i).2.1]
        · rw [runState_succ_inMsg]
          exact ihSent (prev i)
      refine ⟨hst, ?_⟩
      intro i
      rw [sentMsg_eq, stepNode.eq_def, ite_eq_left (hst i).1]
      unfold stepActive
      rw [(hst i).2.2]
      unfold tickPending
      rw [(hst i).2.1]
  refine ⟨?_, ?_⟩
  · intro t ht
    exact runState_elected_mono_le uid wake ht sMin hel1
  · intro t ht i
    by_cases hteq : t = t_arr
    · subst hteq; exact (hstepArr i).1
    · have hsub : t = t_arr + 1 + (t - (t_arr + 1)) := by omega
      rw [hsub]
      exact (hquietAfter (t - (t_arr + 1))).2 i

/-- Main election, uniqueness, persistence, full-lap, deadline, and quietness theorem. -/
theorem election_unique_persistent_quiet (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) :
    let sMin := minStarter uid wake hw
    let w0 := firstWake wake hw
    ∃ t_arr,
      actTime uid wake hw sMin + n ≤ t_arr ∧
      t_arr + 1 ≤ w0 + n + n * period (uid sMin) ∧
      (∀ t ≤ t_arr, ∀ i, ((runState uid wake t).nodes i).elected = false) ∧
      (∀ t ≥ t_arr + 1,
        ((runState uid wake t).nodes sMin).elected = true ∧
        ∀ j ≠ sMin, ((runState uid wake t).nodes j).elected = false) ∧
      (∀ t ≥ t_arr, ∀ i, sentMsg uid wake t i = none) := by
  obtain ⟨t_arr, hlapTime, hw0n, hdead, _, hlap, hnotEl⟩ :=
    minStarter_reaches_lap uid wake hpos hinj hw
  obtain ⟨hel, hquiet⟩ := minStarter_elected_and_quiet uid wake hw hw0n hlap
  refine ⟨t_arr, hlapTime, hdead, hnotEl, ?_, hquiet⟩
  intro t ht
  exact ⟨hel t ht, fun j hj => nonmin_never_elected uid wake hpos hinj hw hj t⟩

/-- Quiet from election: at every boundary `t` where any node is elected, no
    messages are sent on any edge in round `t` (or any subsequent round). -/
theorem quiet_from_election (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {t : Nat}
    (he : ∃ i, ((runState uid wake t).nodes i).elected = true) :
    ∀ j, sentMsg uid wake t j = none := by
  obtain ⟨t_arr, _, _, hnotEl, _, hquiet⟩ :=
    election_unique_persistent_quiet uid wake hpos hinj hw
  obtain ⟨i, hi⟩ := he
  have hge : t_arr ≤ t := by
    by_contra hlt
    have := hnotEl t (by omega) i
    simp [this] at hi
  exact hquiet t hge

/-! ### Physical Message Complexity: Strictly Fewer Than `4 * n` Actual Sends -/

lemma slowCount_bound (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) {t_arr : Nat}
    (hquiet : ∀ t ≥ t_arr, ∀ i, sentMsg uid wake t i = none)
    {s : Fin n} (hs : isStarterFinal uid wake hw s = true) (T : Nat) :
    slowCount uid wake (uid s) T ≤ n ∧
    slowCount uid wake (uid s) T * period (uid s) ≤ t_arr - firstWake wake hw := by
  induction T with
  | zero =>
    simp [slowCount_zero]
  | succ T ih =>
    by_cases hnone : ∀ i, sentMsg uid wake T i ≠ some { lane := Lane.slow, uid := uid s }
    · rw [slowCount_succ_eq_of_none uid wake (uid s) T hnone]
      exact ih
    · have hex : ∃ i, sentMsg uid wake T i = some { lane := Lane.slow, uid := uid s } := by
        by_contra hall
        apply hnone
        intro i hi
        exact hall ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      -- Because a message is sent in round `T`, `T < t_arr`, hence `T + 1 ≤ t_arr`.
      have hTlt : T < t_arr := by
        by_contra hge
        have := hquiet T (by omega) i
        simp [this] at hi
      -- Inspect the token status of `s` at boundary `T`.
      obtain ⟨st, hinv⟩ := tokenInv_exists uid wake hpos hinj hw hs T
      cases st with
      | unborn =>
        exfalso
        rcases tokenInv_step_unborn uid wake hinj hw hs hinv with ⟨_, hnext⟩ | ⟨_, hnext⟩
        · have hsc0 : slowCount uid wake (uid s) (T + 1) = 0 := hnext.2.2.2.2
          rw [slowCount_succ] at hsc0
          have hge1 : 1 ≤ (Finset.univ : Finset (Fin n)).sum (fun j =>
              if sentMsg uid wake T j = some { lane := Lane.slow, uid := uid s } then 1 else 0) := by
            have hsub : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
            have := finset_sum_le_of_subset hsub (fun j =>
              if sentMsg uid wake T j = some { lane := Lane.slow, uid := uid s } then 1 else 0)
            simpa [hi] using this
          omega
        · have hsc0 : slowCount uid wake (uid s) (T + 1) = 0 := hnext.2.2.2.2.2.2.2.2.2
          rw [slowCount_succ] at hsc0
          have hge1 : 1 ≤ (Finset.univ : Finset (Fin n)).sum (fun j =>
              if sentMsg uid wake T j = some { lane := Lane.slow, uid := uid s } then 1 else 0) := by
            have hsub : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
            have := finset_sum_le_of_subset hsub (fun j =>
              if sentMsg uid wake T j = some { lane := Lane.slow, uid := uid s } then 1 else 0)
            simpa [hi] using this
          omega
      | fast h =>
        exfalso
        have hin1 : (runState uid wake (T + 1)).inMsg (advance i 1) =
            some { lane := Lane.slow, uid := uid s } := by
          rw [runState_succ_inMsg_advance, hi]
        rcases tokenInv_step_fast uid wake hpos hinj hw hinv with
          ⟨_, hd⟩ | ⟨_, _, hf⟩ | ⟨_, _, _, _, ⟨_, hb⟩ | ⟨_, hd⟩⟩
        · exact hd.2.1 (advance i 1) _ hin1 rfl
        · by_cases heq : advance i 1 = advance s (h + 1)
          · rw [heq] at hin1
            have := hf.2.2.2.1
            rw [hin1] at this
            simp at this
          · exact hf.2.2.2.2.1 (advance i 1) _ heq hin1 rfl
        · exact hb.2.2.2.2.2.1 (advance i 1) _ hin1 rfl
        · exact hd.2.1 (advance i 1) _ hin1 rfl
      | slowMsg f h =>
        exfalso
        have hin1 : (runState uid wake (T + 1)).inMsg (advance i 1) =
            some { lane := Lane.slow, uid := uid s } := by
          rw [runState_succ_inMsg_advance, hi]
        rcases tokenInv_step_slowMsg uid wake hpos hinj hw hinv with
          ⟨_, hd⟩ | ⟨_, _, _, ⟨_, hb⟩ | ⟨_, hd⟩⟩
        · exact hd.2.1 (advance i 1) _ hin1 rfl
        · exact hb.2.2.2.2.2.1 (advance i 1) _ hin1 rfl
        · exact hd.2.1 (advance i 1) _ hin1 rfl
      | dead =>
        exfalso
        have hin1 : (runState uid wake (T + 1)).inMsg (advance i 1) =
            some { lane := Lane.slow, uid := uid s } := by
          rw [runState_succ_inMsg_advance, hi]
        exact (tokenInv_step_dead uid wake hinj hw hinv).2.1 (advance i 1) _ hin1 rfl
      | slowBuf f h rem =>
        have hin1 : (runState uid wake (T + 1)).inMsg (advance i 1) =
            some { lane := Lane.slow, uid := uid s } := by
          rw [runState_succ_inMsg_advance, hi]
        rcases tokenInv_step_slowBuf uid wake hpos hinj hw hinv with ⟨hd, _⟩ | hstep
        · exfalso
          exact hd.2.1 (advance i 1) _ hin1 rfl
        · cases rem with
          | succ w =>
            exfalso
            exact hstep.2.2.2.2.2.1 (advance i 1) _ hin1 rfl
          | zero =>
            -- Token emitted `slow (uid s)` in round `T`, transitioning to `slowMsg f (h + 1)`.
            obtain ⟨hf1, hfh, hhn, htime, _, _, _, _, _, _, hsc⟩ := hstep
            have hactGe := actTime_ge_firstWake uid wake hw s
            refine ⟨by omega, ?_⟩
            rw [hsc]
            omega

lemma totalSendCount_eq_fast_add_slow (T : Nat) :
    totalSendCount uid wake T = fastSendCount uid wake T + slowSendCount uid wake T := by
  unfold totalSendCount fastSendCount slowSendCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases sentMsg uid wake t i with
  | none => rfl
  | some m =>
    rcases m with ⟨ml, mu⟩
    cases ml <;> rfl

lemma slowSendCount_eq_sum_starters (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) (T : Nat) :
    slowSendCount uid wake T =
      (starters uid wake hw).sum (fun s => slowCount uid wake (uid s) T) := by
  unfold slowSendCount slowCount
  rw [Finset.sum_comm (s := starters uid wake hw) (t := Finset.range T)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm (s := starters uid wake hw) (t := (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl
  intro i _
  cases hm : sentMsg uid wake t i with
  | none =>
    simp [isSlowOpt]
  | some m =>
    rcases m with ⟨ml, mu⟩
    cases ml with
    | fast =>
      simp [isSlowOpt]
    | slow =>
      have hin1 : (runState uid wake (t + 1)).inMsg (advance i 1) =
          some { lane := Lane.slow, uid := mu } := by
        rw [runState_succ_inMsg_advance, hm]
      obtain ⟨s₀, hs₀, hsu₀⟩ := (uid_origin_starter uid wake hw (t + 1)).1 (advance i 1) _ hin1
      have hs₀Mem : s₀ ∈ starters uid wake hw := (mem_starters_iff uid wake hw s₀).mpr hs₀
      have hcongr : (starters uid wake hw).sum (fun s =>
          if some ({ lane := Lane.slow, uid := mu } : Msg) = some { lane := Lane.slow, uid := uid s }
          then 1 else 0) =
          (starters uid wake hw).sum (fun s => if s = s₀ then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hss : s = s₀
        · subst hss; simp [hsu₀]
        · have hne : mu ≠ uid s := fun hEq => hss (hinj (hEq.symm.trans hsu₀.symm))
          simp [hss, hne]
      simp only [isSlowOpt, ↓reduceIte]
      rw [hcongr, finset_sum_ite_eq]
      simp [hs₀Mem]

/-- Main message complexity theorem: over every finite prefix `T` and every
    arbitrary wake schedule (even without assuming termination), the total
    number of physical fast and slow sends is strictly less than `4 * n`. -/
theorem totalSendCount_lt_four_mul_n (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (T : Nat) :
    totalSendCount uid wake T < 4 * n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hw : ∃ t i, wake t i = true
  · set sMin := minStarter uid wake hw
    set m := uid sMin
    set w0 := firstWake wake hw
    obtain ⟨t_arr, _, hw0n, _, hdiff, hlap, _⟩ :=
      minStarter_reaches_lap uid wake hpos hinj hw
    obtain ⟨_, hquiet⟩ := minStarter_elected_and_quiet uid wake hw hw0n hlap
    change t_arr - w0 ≤ n + n * period m at hdiff
    have hfast : fastSendCount uid wake T ≤ n := fastSendCount_le_n uid wake T
    have hslowEq := slowSendCount_eq_sum_starters uid wake hinj hw T
    have hsMinMem : sMin ∈ starters uid wake hw :=
      (mem_starters_iff uid wake hw sMin).mpr (minStarter_isStarter uid wake hw)
    have hsplit : slowSendCount uid wake T =
        slowCount uid wake m T +
          ((starters uid wake hw).erase sMin).sum (fun s => slowCount uid wake (uid s) T) := by
      rw [hslowEq]
      exact (Finset.add_sum_erase _ (fun s => slowCount uid wake (uid s) T) hsMinMem).symm
    have hwinSlow : slowCount uid wake m T ≤ n :=
      (slowCount_bound uid wake hpos hinj hw hquiet (minStarter_isStarter uid wake hw) T).1
    have hpM : 0 < period m := period_pos m
    have hpM2 : 2 ≤ period m := period_ge_two (hpos sMin)
    have hdiffBound : t_arr - w0 ≤ 2 * n * period m := by
      have h1 : n ≤ n * period m := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * period m := Nat.mul_le_mul_left n (by omega)
      have h2 : n + n * period m ≤ 2 * n * period m := by
        rw [Nat.mul_assoc, Nat.two_mul]; omega
      omega
    -- Bound each non-minimum starter `s` by `⌊(2 * n) / 2^(uid s - m)⌋`.
    have htermLe : ∀ s ∈ (starters uid wake hw).erase sMin,
        slowCount uid wake (uid s) T ≤ (2 * n) / 2 ^ (uid s - m) := by
      intro s hs
      simp only [Finset.mem_erase, mem_starters_iff] at hs
      obtain ⟨hne, hsStarter⟩ := hs
      have hmLe : m ≤ uid s := minStarter_le_starter uid wake hw hsStarter
      have hneUid : uid s ≠ m := fun hEq => hne (hinj hEq)
      have hmLt : m < uid s := by omega
      have hsc := (slowCount_bound uid wake hpos hinj hw hquiet hsStarter T).2
      have hper : period (uid s) = period m * 2 ^ (uid s - m) := by
        rw [← period_add m (uid s - m), show m + (uid s - m) = uid s by omega]
      have hmul : period m * (slowCount uid wake (uid s) T * 2 ^ (uid s - m)) ≤
          period m * (2 * n) := by
        have h1 : slowCount uid wake (uid s) T * period (uid s) ≤ 2 * n * period m :=
          Nat.le_trans hsc hdiffBound
        rw [hper] at h1
        have hL : period m * (slowCount uid wake (uid s) T * 2 ^ (uid s - m)) =
            slowCount uid wake (uid s) T * (period m * 2 ^ (uid s - m)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (period m), Nat.mul_assoc]
        have hR : period m * (2 * n) = 2 * n * period m := Nat.mul_comm _ _
        omega
      have hcancel : slowCount uid wake (uid s) T * 2 ^ (uid s - m) ≤ 2 * n :=
        Nat.le_of_mul_le_mul_left hmul hpM
      exact (Nat.le_div_iff_mul_le (period_pos (uid s - m))).mpr hcancel
    -- Map distinct non-minimum starters injectively to positive gaps `k = uid s - m`.
    let others := (starters uid wake hw).erase sMin
    let K : Finset Nat := others.image (fun s => uid s - m)
    have hKpos : ∀ k ∈ K, 1 ≤ k := by
      intro k hk
      simp only [K, others, Finset.mem_image, Finset.mem_erase, mem_starters_iff] at hk
      obtain ⟨s, ⟨hne, hsStarter⟩, rfl⟩ := hk
      have hmLe : m ≤ uid s := minStarter_le_starter uid wake hw hsStarter
      have hneUid : uid s ≠ m := fun hEq => hne (hinj hEq)
      omega
    have hsumLe : others.sum (fun s => slowCount uid wake (uid s) T) ≤
        K.sum (fun k => (2 * n) / 2 ^ k) := by
      calc others.sum (fun s => slowCount uid wake (uid s) T)
          ≤ others.sum (fun s => (2 * n) / 2 ^ (uid s - m)) :=
            Finset.sum_le_sum htermLe
        _ = K.sum (fun k => (2 * n) / 2 ^ k) := by
            dsimp only [K]
            rw [Finset.sum_image]
            intro x hx y hy hxy
            change x ∈ others at hx
            change y ∈ others at hy
            simp only [others, Finset.mem_erase, mem_starters_iff] at hx hy
            have hxLe : m ≤ uid x := minStarter_le_starter uid wake hw hx.2
            have hyLe : m ≤ uid y := minStarter_le_starter uid wake hw hy.2
            change uid x - m = uid y - m at hxy
            exact hinj (by omega)
    have hKlt : K.sum (fun k => (2 * n) / 2 ^ k) < 2 * n :=
      finset_sum_div_two_pow_lt K hKpos (2 * n) (by omega)
    have htot := totalSendCount_eq_fast_add_slow uid wake T
    change ((starters uid wake hw).erase sMin).sum (fun s => slowCount uid wake (uid s) T) ≤ _ at hsumLe
    omega
  · -- No wake signal ever occurs: total sends = 0 < 4 * n.
    have hno : ∀ t i, wake t i = false := by
      intro t i
      cases h : wake t i
      · rfl
      · exact absurd ⟨t, i, h⟩ hw
    have hz : totalSendCount uid wake T = 0 := by
      unfold totalSendCount
      apply Finset.sum_eq_zero
      intro t _
      apply Finset.sum_eq_zero
      intro i _
      have := (silence_of_no_wake uid wake hno t i).2
      simp [this]
    omega

/-- Complete bundled specification theorem on the actual executable evaluator. -/
theorem variable_start_election_correct (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) :
    let w0 := firstWake wake hw
    let sMin := minStarter uid wake hw
    -- 1. Initial sleep and silence before first wake
    (∀ t ≤ w0, ∀ i, (runState uid wake t).nodes i = initNode (uid i) ∧
      (runState uid wake t).inMsg i = none) ∧
    (∀ t < w0, ∀ i, sentMsg uid wake t i = none) ∧
    -- 2. Exact fast total `n` by `w0 + n` with at most one fast send per edge
    (∀ T ≥ w0 + n, fastSendCount uid wake T = n) ∧
    (∀ i t₁ t₂, isFastOpt (sentMsg uid wake t₁ i) = true →
      isFastOpt (sentMsg uid wake t₂ i) = true → t₁ = t₂) ∧
    -- 3. Minimum starter is final and persistent
    (∀ t ≥ w0 + n, ((runState uid wake t).nodes sMin).isStarter = true) ∧
    (∀ t i, ((runState uid wake t).nodes i).isStarter = true → uid sMin ≤ uid i) ∧
    -- 4-6. Unique persistent election after full lap, deadline bound, quiet from election
    (∃ t_arr,
      actTime uid wake hw sMin + n ≤ t_arr ∧
      t_arr + 1 ≤ w0 + n + n * period (uid sMin) ∧
      (∀ t ≤ t_arr, ∀ i, ((runState uid wake t).nodes i).elected = false) ∧
      (∀ t ≥ t_arr + 1,
        ((runState uid wake t).nodes sMin).elected = true ∧
        ∀ j ≠ sMin, ((runState uid wake t).nodes j).elected = false) ∧
      (∀ t ≥ t_arr, ∀ i, sentMsg uid wake t i = none)) ∧
    -- 7. Strictly fewer than `4 * n` physical sends over every finite prefix
    (∀ T, totalSendCount uid wake T < 4 * n) := by
  refine ⟨initial_sleep_before_firstWake uid wake hw,
    silence_before_firstWake uid wake hw,
    fun T hT => exact_fast_sends_by_firstWake_add_n uid wake hw hT,
    fun i t₁ t₂ h1 h2 => at_most_one_fast_send_per_edge uid wake i h1 h2,
    ?_,
    fun t i hs => minStarter_final_min uid wake hw t i hs,
    election_unique_persistent_quiet uid wake hpos hinj hw,
    fun T => totalSendCount_lt_four_mul_n uid wake hpos hinj T⟩
  intro t ht
  rw [starters_final_by_firstWake_add_n uid wake hw ht]
  exact minStarter_isStarter uid wake hw

end WithWake

end Analysis

/-! ## Section 6: Concrete Computable Examples (Singleton, Ties, Non-Starter Global Min, Late Signals) -/

section Examples

/-! ### Example 1: Singleton Ring (`n = 1`) with Delayed Wake and Late Signal

`uid 0 = 1`. Wake signal arrives at boundary `1` and again (late) at boundary `4`.
- Round `0`: asleep and silent.
- Round `1`: node `0` wakes as starter and injects `fast 1`.
- Round `2`: node `0` receives its own `fast 1` (fast lap completion, 0 slow sends!)
  and announces election (`elected = true` from boundary `3` onward).
- Round `4`: late external wake signal is ignored; ring stays quiet forever. -/

def singletonUid : Fin 1 → Nat := fun _ => 1

def singletonWake : Nat → Fin 1 → Bool := fun t _ => (t == 1) || (t == 4)

lemma singletonUid_pos : ∀ i : Fin 1, 0 < singletonUid i := fun _ => Nat.zero_lt_succ 0

lemma singletonUid_inj : Function.Injective singletonUid := fun a b _ => Subsingleton.elim a b

example :
    ((runState singletonUid singletonWake 0).nodes ⟨0, by omega⟩).active = false ∧
    sentMsg singletonUid singletonWake 0 ⟨0, by omega⟩ = none ∧
    sentMsg singletonUid singletonWake 1 ⟨0, by omega⟩ = some { lane := Lane.fast, uid := 1 } ∧
    sentMsg singletonUid singletonWake 2 ⟨0, by omega⟩ = none ∧
    ((runState singletonUid singletonWake 3).nodes ⟨0, by omega⟩).elected = true ∧
    sentMsg singletonUid singletonWake 4 ⟨0, by omega⟩ = none ∧
    ((runState singletonUid singletonWake 5).nodes ⟨0, by omega⟩).elected = true := by
  decide

example : ∀ T, totalSendCount singletonUid singletonWake T < 4 * 1 :=
  fun T => Analysis.totalSendCount_lt_four_mul_n singletonUid singletonWake
    singletonUid_pos singletonUid_inj T

/-! ### Example 2: 3-Node Ring with Simultaneous Tie, Same-Boundary Override at Global-Min Non-Starter, and Late Wake

`uid = [3, 2, 1]` on `Fin 3`.
- Boundary `0`: simultaneous tie! Both node `0` (`uid = 3`) and node `1` (`uid = 2`)
  wake simultaneously and become starters.
- Boundary `1`: `fast 2` from node `1` arrives at node `2` (`uid = 1`, the GLOBAL
  minimum UID!) on the exact same boundary as `wake 1 2 = true`. The incoming
  message takes precedence, so node `2` becomes a **non-starter** and relays `fast 2`.
- Boundary `2`: node `0` receives `fast 2`, converts it to `slow 2` (`period 2 = 4`).
- Round `5`: node `0` emits `slow 2` to node `1`.
- Boundary `6`: node `1` receives `slow 2` and announces election (`elected = true`
  from boundary `7` onward). Simultaneously, a late external wake `wake 6 2 = true`
  arrives at node `2` and is completely ignored.
- Winner is node `1` (`uid = 2`), the minimum among actual starters `{0, 1}`,
  **not** the global minimum node `2` (`uid = 1`). -/

def tieUid : Fin 3 → Nat
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

def tieWake : Nat → Fin 3 → Bool
  | 0, ⟨0, _⟩ => true   -- simultaneous starter 1 (uid 3)
  | 0, ⟨1, _⟩ => true   -- simultaneous starter 2 (uid 2)
  | 1, ⟨2, _⟩ => true   -- same-boundary collision with fast 2 at global-min node 2 (uid 1)
  | 6, ⟨2, _⟩ => true   -- late external wake signal at non-starter node 2
  | _, _      => false

lemma tieUid_pos : ∀ i : Fin 3, 0 < tieUid i := by
  intro i
  fin_cases i <;> decide

lemma tieUid_inj : Function.Injective tieUid := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [tieUid] at h ⊢

lemma tieWake_exists : ∃ (t : Nat) (i : Fin 3), tieWake t i = true :=
  ⟨0, ⟨0, by omega⟩, rfl⟩

/-- Observable tie, same-boundary override at global-min node `2`, slow conversion,
    election of starter `1` (uid `2`), and ignored late external signal at boundary `6`. -/
example :
    -- Both 0 and 1 start simultaneously at boundary 0
    ((runState tieUid tieWake 1).nodes ⟨0, by omega⟩).isStarter = true ∧
    ((runState tieUid tieWake 1).nodes ⟨1, by omega⟩).isStarter = true ∧
    -- Same-boundary incoming fast 2 overrides wake 1 2 = true at global-min node 2
    ((runState tieUid tieWake 2).nodes ⟨2, by omega⟩).active = true ∧
    ((runState tieUid tieWake 2).nodes ⟨2, by omega⟩).isStarter = false ∧
    -- Slow 2 is sent by node 0 in round 5 after waiting p(2) = 4 rounds (rounds 2, 3, 4, 5)
    sentMsg tieUid tieWake 5 ⟨0, by omega⟩ = some { lane := Lane.slow, uid := 2 } ∧
    -- Round 6: node 1 elects; late external wake at node 2 is ignored; all links quiet
    sentMsg tieUid tieWake 6 ⟨0, by omega⟩ = none ∧
    sentMsg tieUid tieWake 6 ⟨1, by omega⟩ = none ∧
    sentMsg tieUid tieWake 6 ⟨2, by omega⟩ = none ∧
    ((runState tieUid tieWake 7).nodes ⟨1, by omega⟩).elected = true ∧
    ((runState tieUid tieWake 7).nodes ⟨0, by omega⟩).elected = false ∧
    ((runState tieUid tieWake 7).nodes ⟨2, by omega⟩).elected = false ∧
    ((runState tieUid tieWake 7).nodes ⟨2, by omega⟩).isStarter = false := by
  decide

/-- All-time guarantees instantiated on the tie + non-starter + late-signal ring:
    node `1` (not global-min node `2`) stays uniquely elected forever from boundary `7`,
    node `2` stays a non-starter forever, fast sends total `3` from `T ≥ 3`, and total
    physical sends stay strictly below `12` over every finite prefix. -/
example :
    (∀ t ≥ 7,
      ((runState tieUid tieWake t).nodes ⟨1, by omega⟩).elected = true ∧
      ((runState tieUid tieWake t).nodes ⟨0, by omega⟩).elected = false ∧
      ((runState tieUid tieWake t).nodes ⟨2, by omega⟩).elected = false) ∧
    (∀ t ≥ 2, ((runState tieUid tieWake t).nodes ⟨2, by omega⟩).isStarter = false) ∧
    (∀ T ≥ 3, fastSendCount tieUid tieWake T = 3) ∧
    (∀ T, totalSendCount tieUid tieWake T < 12) := by
  have h1el7 : ((runState tieUid tieWake 7).nodes ⟨1, by omega⟩).elected = true := by decide
  have h2act2 : ((runState tieUid tieWake 2).nodes ⟨2, by omega⟩).active = true := by decide
  have h2ns2 : ((runState tieUid tieWake 2).nodes ⟨2, by omega⟩).isStarter = false := by decide
  have hw0 : Analysis.firstWake tieWake tieWake_exists = 0 := by
    have hle : Analysis.firstWake tieWake tieWake_exists ≤ 0 :=
      natMin_le tieWake_exists ⟨⟨0, by omega⟩, rfl⟩
    omega
  have hminIs1 : Analysis.minStarter tieUid tieWake tieWake_exists = ⟨1, by omega⟩ := by
    by_contra hne
    have hne' : (⟨1, by omega⟩ : Fin 3) ≠ Analysis.minStarter tieUid tieWake tieWake_exists :=
      fun h => hne h.symm
    have hfalse := Analysis.nonmin_never_elected tieUid tieWake tieUid_pos tieUid_inj
      tieWake_exists hne' 7
    rw [h1el7] at hfalse
    contradiction
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨runState_elected_mono_le tieUid tieWake ht ⟨1, by omega⟩ h1el7, ?_, ?_⟩
    · apply Analysis.nonmin_never_elected tieUid tieWake tieUid_pos tieUid_inj tieWake_exists
      rw [hminIs1]; decide
    · apply Analysis.nonmin_never_elected tieUid tieWake tieUid_pos tieUid_inj tieWake_exists
      rw [hminIs1]; decide
  · intro t ht
    exact no_retroactive_start tieUid tieWake ht ⟨2, by omega⟩ h2act2 h2ns2
  · intro T hT
    apply Analysis.exact_fast_sends_by_firstWake_add_n tieUid tieWake tieWake_exists
    rw [hw0]; omega
  · intro T
    exact Analysis.totalSendCount_lt_four_mul_n tieUid tieWake tieUid_pos tieUid_inj T

end Examples

end DistributedAlgorithms.VariableStartElection
