import Mathlib

/-!
# Eventual Distributed Clock (Crash-Stop)

Self-contained formalization of the eventual distributed clock protocol for crash-stop
processes in a discrete physical-time cut model (`Nat`), following:

* Nancy A. Lynch, *Distributed Algorithms*, §25.6.3, Theorem 25.25;
* Cynthia Dwork, Nancy Lynch, and Larry Stockmeyer, "Consensus in the Presence of
  Partial Synchrony", *JACM* 35(2), 1988, §5.

## Scope

This module formalizes only the crash-stop eventual distributed clock and its safety,
liveness, eventual additive skew, and global-maximum rate properties, intended as the
clock foundation for the subsequent real-time round simulation.

## Design Overview

1. **Local protocol** (`Msg`, `LocalState`, `protocolStep`):
   Purely local and deterministic, parameterized only by system size `n` and quorum size
   `q` (instantiated with `q = n - f`). It never inspects the survivor set, `gst`, timing
   bounds, or global clock.
2. **Discrete-cut crash-stop execution model** (`Execution`):
   At each cut `t : Nat`, processes arbitrarily service or stutter; simultaneous services
   are allowed; a surviving service broadcasts its **prior** local clock to every
   recipient (including itself); a crashing service stops permanently and may send with an
   arbitrary directed mask; deliveries have strictly positive delay (`t_s < t_d`), come
   only from actual earlier sends (no spontaneous values), allow arbitrarily delayed old
   messages, and are consumed at the receiver's first service at or after delivery.
3. **Scheduling and transport timing** (`EventualTiming`):
   Assumes only eventual bounded survivor service (`procBound`) and post-GST bounded
   positive-delay delivery (`msgBound`) over actual sends to surviving recipients.
4. **Main results**:
   * All-cut inductive invariants: clock monotonicity, global-max upper bound (including
     stopped clocks), global-max slope `≤ 1` per cut, and all-cut survivor support
     (`0 < globalMax t → ∃ s, survives s ∧ globalMax t - 1 ≤ clock t s`).
   * Post-GST liveness: bounded survivor-minimum advance, unbounded clocks, eventual
     additive skew relative to `globalMax` (and hence all clocks, including stopped ones),
     and a linear lower rate for `globalMax`, bundled in `eventual_clock`.
-/

namespace DistributedAlgorithms.IOA.EventualDistributedClock

/-! ### Auxiliary Finite-Set and Natural-Number Helpers -/

private lemma nat_bot_eq_zero : (⊥ : Nat) = 0 :=
  le_antisymm (bot_le : (⊥ : Nat) ≤ 0) (Nat.zero_le ⊥)

private lemma nat_finset_sup_pos {α : Type*} (s : Finset α) (f : α → Nat)
    (h : 0 < s.sup f) : ∃ a ∈ s, s.sup f = f a := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h0
    rw [Finset.sup_empty, nat_bot_eq_zero] at h0
    omega
  · intro a s _ha ih hpos
    rw [Finset.sup_insert] at hpos ⊢
    by_cases hle : s.sup f ≤ f a
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      exact sup_eq_left.mpr hle
    · have hlt : f a < s.sup f := by omega
      have hspos : 0 < s.sup f := by omega
      obtain ⟨b, hb, hbeq⟩ := ih hspos
      refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
      rw [sup_eq_right.mpr (Nat.le_of_lt hlt), hbeq]

private lemma finset_inter_nonempty_of_card_add_gt {n : Nat} (A B : Finset (Fin n))
    (h : n < A.card + B.card) : (A ∩ B).Nonempty := by
  have hunion : (A ∪ B).card ≤ n := by
    calc
      (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  have hEq := Finset.card_union_add_card_inter A B
  have hpos : 0 < (A ∩ B).card := by omega
  exact Finset.card_pos.mp hpos

private lemma exists_least_ge (P : Nat → Prop) (a : Nat) :
    ∀ b, a ≤ b → P b →
      ∃ c, a ≤ c ∧ c ≤ b ∧ P c ∧ ∀ x, a ≤ x → x < c → ¬ P x := by
  classical
  intro b
  refine Nat.strongRecOn (motive := fun b =>
    a ≤ b → P b → ∃ c, a ≤ c ∧ c ≤ b ∧ P c ∧ ∀ x, a ≤ x → x < c → ¬ P x) b ?_
  intro b ih hab hb
  by_cases h : ∃ x, a ≤ x ∧ x < b ∧ P x
  · obtain ⟨x, hax, hxb, hx⟩ := h
    obtain ⟨c, hac, hcx, hc, hmin⟩ := ih x hxb hax hx
    exact ⟨c, hac, le_trans hcx (Nat.le_of_lt hxb), hc, hmin⟩
  · refine ⟨b, hab, le_rfl, hb, ?_⟩
    intro x hax hxb hx
    exact h ⟨x, hax, hxb, hx⟩

/-! ### Local Clock Protocol Specification -/

/-- Clock advertisement message carrying the sender identifier and advertised clock value. -/
structure Msg (n : Nat) where
  sender : Fin n
  val : Nat
deriving DecidableEq, Repr

/-- Local state of a process: its monotone local clock and per-sender high watermarks. -/
structure LocalState (n : Nat) where
  clock : Nat
  watermark : Fin n → Option Nat

/-- Initial local state: clock `0` and no sender observations yet. -/
def initState (n : Nat) : LocalState n where
  clock := 0
  watermark := fun _ => none

/-- Update a single sender's high watermark with a newly observed value. -/
def mergeWatermark (cur : Option Nat) (v : Nat) : Option Nat :=
  match cur with
  | none => some v
  | some old => some (max old v)

/-- Predicate stating that a watermark records an actual observation of value at least `k`. -/
def hasAtLeast (w : Option Nat) (k : Nat) : Prop :=
  match w with
  | none => False
  | some v => k ≤ v

instance (w : Option Nat) (k : Nat) : Decidable (hasAtLeast w k) :=
  match w with
  | none => isFalse id
  | some v => inferInstanceAs (Decidable (k ≤ v))

/-- Numeric value of a watermark (`0` if unobserved), used to bound the finite search range. -/
def watermarkVal (w : Option Nat) : Nat :=
  match w with
  | none => 0
  | some v => v

/-- Maximum advertised clock value recorded in a local watermark table (`0` if empty). -/
def maxWatermark {n : Nat} (wm : Fin n → Option Nat) : Nat :=
  (Finset.univ : Finset (Fin n)).sup (fun p => watermarkVal (wm p))

/-- Set of distinct senders observed to have advertised at least `k`. -/
def supportSet {n : Nat} (wm : Fin n → Option Nat) (k : Nat) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun p => hasAtLeast (wm p) k)

/-- Whether at least `q` distinct senders have been observed advertising at least `k`. -/
def hasQuorum {n : Nat} (wm : Fin n → Option Nat) (q k : Nat) : Prop :=
  q ≤ (supportSet wm k).card

instance {n : Nat} (wm : Fin n → Option Nat) (q k : Nat) : Decidable (hasQuorum wm q k) :=
  inferInstanceAs (Decidable (q ≤ (supportSet wm k).card))

/-- Finite candidate thresholds `k ≤ maxWatermark wm` that have quorum support. -/
def quorumCandidates {n : Nat} (wm : Fin n → Option Nat) (q : Nat) : Finset Nat :=
  (Finset.range (maxWatermark wm + 1)).filter (fun k => hasQuorum wm q k)

/-- Deterministic quorum-derived successor clock: `max {k + 1 | hasQuorum wm q k}` (`0` if none). -/
def quorumNext {n : Nat} (wm : Fin n → Option Nat) (q : Nat) : Nat :=
  (quorumCandidates wm q).sup (fun k => k + 1)

/-- Incorporate one received message into the local per-sender watermark table. -/
def applyMsg {n : Nat} (wm : Fin n → Option Nat) (m : Msg n) : Fin n → Option Nat :=
  fun p => if p = m.sender then mergeWatermark (wm p) m.val else wm p

/-- Incorporate a finite batch of consumed messages into the watermark table. -/
def applyMsgs {n : Nat} (wm : Fin n → Option Nat) (msgs : List (Msg n)) : Fin n → Option Nat :=
  msgs.foldl applyMsg wm

/-- Purely local service transition of the clock protocol for quorum threshold `q`. -/
def protocolStep {n : Nat} (q : Nat) (st : LocalState n) (msgs : List (Msg n)) : LocalState n :=
  let wm' := applyMsgs st.watermark msgs
  let obsMax := maxWatermark wm'
  let qNext := quorumNext wm' q
  { clock := max st.clock (max obsMax qNext)
    watermark := wm' }

@[simp] lemma protocolStep_watermark {n : Nat} (q : Nat) (st : LocalState n)
    (msgs : List (Msg n)) :
    (protocolStep q st msgs).watermark = applyMsgs st.watermark msgs := rfl

@[simp] lemma protocolStep_clock {n : Nat} (q : Nat) (st : LocalState n)
    (msgs : List (Msg n)) :
    (protocolStep q st msgs).clock =
      max st.clock (max (maxWatermark (applyMsgs st.watermark msgs))
        (quorumNext (applyMsgs st.watermark msgs) q)) := rfl

/-! ### Local Protocol Lemmas -/

lemma hasAtLeast_of_le {w : Option Nat} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (h : hasAtLeast w k₂) : hasAtLeast w k₁ := by
  cases w with
  | none => exact h
  | some v => exact le_trans hle h

lemma le_watermarkVal_of_hasAtLeast {w : Option Nat} {k : Nat}
    (h : hasAtLeast w k) : k ≤ watermarkVal w := by
  cases w with
  | none => exact False.elim h
  | some v => exact h

lemma le_maxWatermark_of_hasAtLeast {n : Nat} (wm : Fin n → Option Nat)
    {p : Fin n} {k : Nat} (h : hasAtLeast (wm p) k) : k ≤ maxWatermark wm :=
  le_trans (le_watermarkVal_of_hasAtLeast h)
    (Finset.le_sup (f := fun r => watermarkVal (wm r)) (Finset.mem_univ p))

lemma supportSet_subset_of_le {n : Nat} (wm : Fin n → Option Nat) {k₁ k₂ : Nat}
    (h : k₁ ≤ k₂) : supportSet wm k₂ ⊆ supportSet wm k₁ := by
  intro p hp
  rw [supportSet, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hasAtLeast_of_le h hp.2⟩

lemma hasQuorum_of_le {n : Nat} (wm : Fin n → Option Nat) {q k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) (h : hasQuorum wm q k₂) : hasQuorum wm q k₁ :=
  le_trans h (Finset.card_le_card (supportSet_subset_of_le wm hle))

/-- Introduction lemma for `quorumNext`: quorum support for `k` (with `1 ≤ q`) yields `k + 1 ≤ quorumNext`. -/
lemma le_quorumNext {n : Nat} (wm : Fin n → Option Nat) {q k : Nat}
    (hq : 1 ≤ q) (h : hasQuorum wm q k) : k + 1 ≤ quorumNext wm q := by
  have hpos : 0 < (supportSet wm k).card := by
    unfold hasQuorum at h
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hp' : hasAtLeast (wm p) k := (Finset.mem_filter.mp hp).2
  have hk : k ≤ maxWatermark wm := le_maxWatermark_of_hasAtLeast wm hp'
  have hmem : k ∈ quorumCandidates wm q := by
    rw [quorumCandidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hk, h⟩
  exact Finset.le_sup (f := fun j => j + 1) hmem

/-- Upper bound lemma for `quorumNext`. -/
lemma quorumNext_le {n : Nat} (wm : Fin n → Option Nat) {q b : Nat}
    (h : ∀ k, hasQuorum wm q k → k + 1 ≤ b) : quorumNext wm q ≤ b := by
  unfold quorumNext
  apply Finset.sup_le
  intro k hk
  exact h k (Finset.mem_filter.mp hk).2

/-- Elimination lemma for `quorumNext`: `m + 1 ≤ quorumNext wm q` requires a quorum supporting `m`. -/
lemma hasQuorum_of_succ_le_quorumNext {n : Nat} (wm : Fin n → Option Nat) {q m : Nat}
    (h : m + 1 ≤ quorumNext wm q) : hasQuorum wm q m := by
  have hpos : 0 < quorumNext wm q := by omega
  obtain ⟨k, hkmem, hkeq⟩ := nat_finset_sup_pos (quorumCandidates wm q) (fun j => j + 1) hpos
  have hqk : hasQuorum wm q k := (Finset.mem_filter.mp hkmem).2
  change quorumNext wm q = k + 1 at hkeq
  have hmk : m ≤ k := by omega
  exact hasQuorum_of_le wm hmk hqk

lemma quorumNext_none {n q : Nat} (hq : 1 ≤ q) :
    quorumNext (fun (_ : Fin n) => (none : Option Nat)) q = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply quorumNext_le
  intro k hk
  have hsupp : supportSet (fun (_ : Fin n) => (none : Option Nat)) k = ∅ := by
    ext p
    constructor
    · intro hp
      have impossible : False := (Finset.mem_filter.mp hp).2
      exact impossible.elim
    · simp
  have hcard : (supportSet (fun (_ : Fin n) => (none : Option Nat)) k).card = 0 := by
    rw [hsupp, Finset.card_empty]
  unfold hasQuorum at hk
  omega

lemma quorumNext_le_maxWatermark_succ {n : Nat} (wm : Fin n → Option Nat) (q : Nat) :
    quorumNext wm q ≤ maxWatermark wm + 1 := by
  unfold quorumNext
  apply Finset.sup_le
  intro k hk
  have hlt : k < maxWatermark wm + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  omega

lemma hasAtLeast_applyMsg_mono {n : Nat} (wm : Fin n → Option Nat) (m : Msg n)
    (p : Fin n) (k : Nat) (h : hasAtLeast (wm p) k) :
    hasAtLeast (applyMsg wm m p) k := by
  unfold applyMsg
  by_cases hp : p = m.sender
  · rw [ite_eq_left hp]
    cases hw : wm p with
    | none =>
      rw [hw] at h
      exact False.elim h
    | some old =>
      rw [hw] at h
      exact le_trans h (le_max_left old m.val)
  · rw [ite_eq_right hp]
    exact h

lemma hasAtLeast_applyMsg_self {n : Nat} (wm : Fin n → Option Nat) (m : Msg n) :
    hasAtLeast (applyMsg wm m m.sender) m.val := by
  unfold applyMsg
  rw [ite_eq_left rfl]
  cases wm m.sender with
  | none => exact le_rfl
  | some old => exact le_max_right old m.val

lemma applyMsg_eq_some_elim {n : Nat} (wm : Fin n → Option Nat) (m : Msg n)
    (p : Fin n) (v : Nat) (h : applyMsg wm m p = some v) :
    wm p = some v ∨ (p = m.sender ∧ m.val = v) := by
  unfold applyMsg at h
  by_cases hp : p = m.sender
  · rw [ite_eq_left hp] at h
    cases hw : wm p with
    | none =>
      rw [hw] at h
      simp only [mergeWatermark, Option.some.injEq] at h
      exact Or.inr ⟨hp, h⟩
    | some old =>
      rw [hw] at h
      simp only [mergeWatermark, Option.some.injEq] at h
      rcases le_total old m.val with hle | hle
      · rw [max_eq_right hle] at h
        exact Or.inr ⟨hp, h⟩
      · rw [max_eq_left hle] at h
        exact Or.inl (by rw [h])
  · rw [ite_eq_right hp] at h
    exact Or.inl h

lemma hasAtLeast_applyMsgs_mono {n : Nat} (msgs : List (Msg n))
    (wm : Fin n → Option Nat) (p : Fin n) (k : Nat)
    (h : hasAtLeast (wm p) k) :
    hasAtLeast (applyMsgs wm msgs p) k := by
  induction msgs generalizing wm with
  | nil => exact h
  | cons m ms ih =>
    exact ih (applyMsg wm m) (hasAtLeast_applyMsg_mono wm m p k h)

lemma hasAtLeast_applyMsgs_of_mem {n : Nat} (msgs : List (Msg n))
    (wm : Fin n → Option Nat) {m : Msg n} (hm : m ∈ msgs) :
    hasAtLeast (applyMsgs wm msgs m.sender) m.val := by
  induction msgs generalizing wm with
  | nil => cases hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact hasAtLeast_applyMsgs_mono tl (applyMsg wm m) m.sender m.val
        (hasAtLeast_applyMsg_self wm m)
    · exact ih (applyMsg wm hd) htl

lemma applyMsgs_eq_some_elim {n : Nat} (msgs : List (Msg n))
    (wm : Fin n → Option Nat) (p : Fin n) (v : Nat)
    (h : applyMsgs wm msgs p = some v) :
    wm p = some v ∨ ∃ m ∈ msgs, m.sender = p ∧ m.val = v := by
  induction msgs generalizing wm with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    rcases ih (applyMsg wm hd) h with h1 | ⟨m, hm, hsender, hval⟩
    · rcases applyMsg_eq_some_elim wm hd p v h1 with hwm | ⟨hp, hv⟩
      · exact Or.inl hwm
      · exact Or.inr ⟨hd, List.mem_cons.mpr (Or.inl rfl), hp.symm, hv⟩
    · exact Or.inr ⟨m, List.mem_cons.mpr (Or.inr hm), hsender, hval⟩

lemma le_protocolStep_clock_of_mem {n : Nat} (q : Nat) (st : LocalState n)
    (msgs : List (Msg n)) {m : Msg n} (hm : m ∈ msgs) :
    m.val ≤ (protocolStep q st msgs).clock := by
  have hwm : hasAtLeast (applyMsgs st.watermark msgs m.sender) m.val :=
    hasAtLeast_applyMsgs_of_mem msgs st.watermark hm
  have hobs : m.val ≤ maxWatermark (applyMsgs st.watermark msgs) :=
    le_maxWatermark_of_hasAtLeast _ hwm
  rw [protocolStep_clock]
  exact le_trans hobs (le_trans (le_max_left _ _) (le_max_right _ _))

/-! ### Discrete Physical-Time Cut Execution Model (Crash-Stop) -/

/-- A discrete physical-time cut execution of the crash-stop distributed clock protocol
    with `n` processes and at most `f` crash-stop failures. -/
structure Execution (n f : Nat) where
  /-- Local state of each process at each physical-time cut. -/
  state : Nat → Fin n → LocalState n
  /-- `alive t p` holds iff process `p` has not stopped prior to cut `t`. -/
  alive : Nat → Fin n → Prop
  /-- `service t p` holds iff process `p` services during cut `t`. -/
  service : Nat → Fin n → Prop
  /-- `sent t p q` holds iff process `p` sends its prior clock `(state t p).clock` to `q` at cut `t`. -/
  sent : Nat → Fin n → Fin n → Prop
  /-- `delivered t_s t_d p q` holds iff the send from `p` to `q` at `t_s` arrives at `q` at cut `t_d`. -/
  delivered : Nat → Nat → Fin n → Fin n → Prop
  /-- Messages consumed by `p` during cut `t`. -/
  consumed : Nat → Fin n → List (Msg n)
  /-- All processes start in the initial local state at cut `0`. -/
  init : ∀ p, state 0 p = initState n
  /-- Crash-stop permanence: once a process stops, it remains stopped forever. -/
  alive_anti : ∀ t p, alive (t + 1) p → alive t p
  /-- Stopped processes never service. -/
  service_alive : ∀ t p, service t p → alive t p
  /-- Only servicing processes can send. -/
  sent_of_service : ∀ t p q, sent t p q → service t p
  /-- A surviving service broadcasts to every recipient (including itself); a crashing service
      (`service t p ∧ ¬ alive (t + 1) p`) may have an arbitrary directed send mask. -/
  surviving_broadcast : ∀ t p, service t p → alive (t + 1) p → ∀ q, sent t p q
  /-- Every delivery corresponds to an actual earlier send with strictly positive delay. -/
  delivered_valid : ∀ t_s t_d p q, delivered t_s t_d p q → sent t_s p q ∧ t_s < t_d
  /-- Every consumed message comes from an actual delivery at or before the consumption cut,
      carrying the sender's prior advertised clock (no spontaneous values; old delayed messages allowed). -/
  consumed_sound : ∀ t_c q m, m ∈ consumed t_c q →
    ∃ t_s t_d, delivered t_s t_d m.sender q ∧ t_d ≤ t_c ∧
      m.val = (state t_s m.sender).clock
  /-- Explicit arrival-buffer consumption: any message delivered to `q` at `t_d` is consumed at
      `q`'s first service cut `t_c ≥ t_d`. -/
  delivered_consumed : ∀ t_s t_d t_c p q,
    delivered t_s t_d p q →
    t_d ≤ t_c →
    service t_c q →
    (∀ t', t_d ≤ t' → t' < t_c → ¬ service t' q) →
    Msg.mk p (state t_s p).clock ∈ consumed t_c q
  /-- Nonservicing processes do not change local state. -/
  stutter : ∀ t p, ¬ service t p → state (t + 1) p = state t p
  /-- Surviving services update local state via the protocol on consumed messages. -/
  surviving_step : ∀ t p, service t p → alive (t + 1) p →
    state (t + 1) p = protocolStep (n - f) (state t p) (consumed t p)
  /-- A crashing service either freezes its local state or completes the protocol update. -/
  crashing_step : ∀ t p, service t p → ¬ alive (t + 1) p →
    state (t + 1) p = state t p ∨
    state (t + 1) p = protocolStep (n - f) (state t p) (consumed t p)
  /-- Crash-stop fault bound: at most `f` processes ever stop. -/
  fault_bound : ∀ F : Finset (Fin n), (∀ p ∈ F, ¬ ∀ t, alive t p) → F.card ≤ f

/-- Local clock of process `p` at physical-time cut `t`. -/
def Execution.clock {n f : Nat} (E : Execution n f) (t : Nat) (p : Fin n) : Nat :=
  (E.state t p).clock

/-- A process survives iff it remains alive at every physical-time cut. -/
def Execution.survives {n f : Nat} (E : Execution n f) (p : Fin n) : Prop :=
  ∀ t, E.alive t p

/-- Global maximum clock across all processes (both surviving and stopped) at cut `t`. -/
def Execution.globalMax {n f : Nat} (E : Execution n f) (t : Nat) : Nat :=
  (Finset.univ : Finset (Fin n)).sup (fun p => E.clock t p)

lemma Execution.step_cases {n f : Nat} (E : Execution n f) (t : Nat) (p : Fin n) :
    E.state (t + 1) p = E.state t p ∨
    E.state (t + 1) p = protocolStep (n - f) (E.state t p) (E.consumed t p) := by
  classical
  by_cases hs : E.service t p
  · by_cases ha : E.alive (t + 1) p
    · exact Or.inr (E.surviving_step t p hs ha)
    · exact E.crashing_step t p hs ha
  · exact Or.inl (E.stutter t p hs)

lemma exists_survivor_set {n f : Nat} (E : Execution n f) :
    ∃ S : Finset (Fin n), n - f ≤ S.card ∧ ∀ p ∈ S, E.survives p := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun p => E.survives p)
  let F : Finset (Fin n) := Finset.univ.filter (fun p => ¬ E.survives p)
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]
    intro p hpS hpF
    exact (Finset.mem_filter.mp hpF).2 (Finset.mem_filter.mp hpS).2
  have hunion : S ∪ F = Finset.univ := by
    ext p
    simp only [S, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em (E.survives p))
  have hsum : S.card + F.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hF : F.card ≤ f := by
    apply E.fault_bound F
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  refine ⟨S, by omega, ?_⟩
  intro p hp
  exact (Finset.mem_filter.mp hp).2

lemma exists_survivor {n f : Nat} (E : Execution n f) (hQuorum : 2 * f < n) :
    ∃ s : Fin n, E.survives s := by
  obtain ⟨S, hScard, hS⟩ := exists_survivor_set E
  have hpos : 0 < S.card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨s, hS s hs⟩

/-! ### All-Cut Inductive Safety Invariants -/

theorem Execution.clock_step_le {n f : Nat} (E : Execution n f) (t : Nat) (p : Fin n) :
    E.clock t p ≤ E.clock (t + 1) p := by
  rcases E.step_cases t p with hst | hstep
  · change E.clock t p ≤ (E.state (t + 1) p).clock
    rw [hst]
    exact le_rfl
  · change E.clock t p ≤ (E.state (t + 1) p).clock
    rw [hstep, protocolStep_clock]
    exact le_max_left _ _

theorem Execution.clock_mono {n f : Nat} (E : Execution n f) (p : Fin n)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) : E.clock t₁ p ≤ E.clock t₂ p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans ih (E.clock_step_le (t₁ + d) p)

theorem Execution.watermark_step_mono {n f : Nat} (E : Execution n f)
    (t : Nat) (p s : Fin n) {k : Nat}
    (h : hasAtLeast ((E.state t p).watermark s) k) :
    hasAtLeast ((E.state (t + 1) p).watermark s) k := by
  rcases E.step_cases t p with hst | hstep
  · rw [hst]
    exact h
  · rw [hstep, protocolStep_watermark]
    exact hasAtLeast_applyMsgs_mono (E.consumed t p) (E.state t p).watermark s k h

theorem Execution.watermark_mono {n f : Nat} (E : Execution n f)
    (p s : Fin n) {t₁ t₂ k : Nat} (hle : t₁ ≤ t₂)
    (h : hasAtLeast ((E.state t₁ p).watermark s) k) :
    hasAtLeast ((E.state t₂ p).watermark s) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ d ih => exact E.watermark_step_mono (t₁ + d) p s ih

/-- Every watermark entry recorded at cut `t` originates from an earlier cut's actual local clock. -/
theorem Execution.watermark_sound {n f : Nat} (E : Execution n f) :
    ∀ t r s v, (E.state t r).watermark s = some v →
      ∃ t_s, t_s < t ∧ E.clock t_s s = v := by
  intro t
  induction t with
  | zero =>
    intro r s v h
    rw [E.init r] at h
    simp [initState] at h
  | succ t ih =>
    intro r s v h
    rcases E.step_cases t r with hst | hstep
    · rw [hst] at h
      obtain ⟨t_s, hlt, heq⟩ := ih r s v h
      exact ⟨t_s, by omega, heq⟩
    · rw [hstep, protocolStep_watermark] at h
      rcases applyMsgs_eq_some_elim (E.consumed t r) (E.state t r).watermark s v h with
        hold | ⟨m, hm, hsender, hval⟩
      · obtain ⟨t_s, hlt, heq⟩ := ih r s v hold
        exact ⟨t_s, by omega, heq⟩
      · obtain ⟨t_s, t_d, hdel, hdtc, hmval⟩ := E.consumed_sound t r m hm
        have hlt : t_s < t_d := (E.delivered_valid t_s t_d m.sender r hdel).2
        refine ⟨t_s, by omega, ?_⟩
        unfold Execution.clock
        rw [← hsender, ← hmval]
        exact hval

lemma Execution.applyMsgs_consumed_sound {n f : Nat} (E : Execution n f)
    (t : Nat) (r s : Fin n) (v : Nat)
    (h : applyMsgs (E.state t r).watermark (E.consumed t r) s = some v) :
    ∃ t_s, t_s < t ∧ E.clock t_s s = v := by
  rcases applyMsgs_eq_some_elim (E.consumed t r) (E.state t r).watermark s v h with
    hold | ⟨m, hm, hsender, hval⟩
  · exact E.watermark_sound t r s v hold
  · obtain ⟨t_s, t_d, hdel, hdtc, hmval⟩ := E.consumed_sound t r m hm
    have hlt : t_s < t_d := (E.delivered_valid t_s t_d m.sender r hdel).2
    refine ⟨t_s, by omega, ?_⟩
    unfold Execution.clock
    rw [← hsender, ← hmval]
    exact hval

lemma Execution.applyMsgs_consumed_le_clock {n f : Nat} (E : Execution n f)
    (t : Nat) (r s : Fin n) (v : Nat)
    (h : applyMsgs (E.state t r).watermark (E.consumed t r) s = some v) :
    v ≤ E.clock t s := by
  obtain ⟨t_s, hlt, heq⟩ := E.applyMsgs_consumed_sound t r s v h
  rw [← heq]
  exact E.clock_mono s (Nat.le_of_lt hlt)

theorem Execution.clock_le_globalMax {n f : Nat} (E : Execution n f) (t : Nat) (p : Fin n) :
    E.clock t p ≤ E.globalMax t :=
  Finset.le_sup (f := fun r => E.clock t r) (Finset.mem_univ p)

theorem Execution.globalMax_zero {n f : Nat} (E : Execution n f) :
    E.globalMax 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold Execution.globalMax
  apply Finset.sup_le
  intro p _
  unfold Execution.clock
  rw [E.init p]
  exact le_rfl

theorem Execution.globalMax_mono {n f : Nat} (E : Execution n f)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    E.globalMax t₁ ≤ E.globalMax t₂ := by
  unfold Execution.globalMax
  apply Finset.sup_le
  intro p _
  exact le_trans (E.clock_mono p h) (E.clock_le_globalMax t₂ p)

lemma Execution.maxWatermark_applyMsgs_le_globalMax {n f : Nat} (E : Execution n f)
    (t : Nat) (r : Fin n) :
    maxWatermark (applyMsgs (E.state t r).watermark (E.consumed t r)) ≤ E.globalMax t := by
  unfold maxWatermark
  apply Finset.sup_le
  intro s _
  cases hw : applyMsgs (E.state t r).watermark (E.consumed t r) s with
  | none =>
    exact Nat.zero_le _
  | some v =>
    exact le_trans (E.applyMsgs_consumed_le_clock t r s v hw) (E.clock_le_globalMax t s)

/-- Global maximum advances by at most `1` per cut. -/
theorem Execution.globalMax_step_le {n f : Nat} (E : Execution n f) (t : Nat) :
    E.globalMax (t + 1) ≤ E.globalMax t + 1 := by
  unfold Execution.globalMax
  apply Finset.sup_le
  intro r _
  rcases E.step_cases t r with hst | hstep
  · unfold Execution.clock
    rw [hst]
    exact Nat.le_succ_of_le (E.clock_le_globalMax t r)
  · unfold Execution.clock
    rw [hstep, protocolStep_clock]
    have h1 : E.clock t r ≤ E.globalMax t + 1 :=
      Nat.le_succ_of_le (E.clock_le_globalMax t r)
    have h2 : maxWatermark (applyMsgs (E.state t r).watermark (E.consumed t r)) ≤
        E.globalMax t :=
      E.maxWatermark_applyMsgs_le_globalMax t r
    have h3 : quorumNext (applyMsgs (E.state t r).watermark (E.consumed t r)) (n - f) ≤
        E.globalMax t + 1 :=
      le_trans (quorumNext_le_maxWatermark_succ _ (n - f)) (Nat.add_le_add_right h2 1)
    exact max_le h1 (max_le (Nat.le_succ_of_le h2) h3)

theorem Execution.globalMax_add_le {n f : Nat} (E : Execution n f) (t k : Nat) :
    E.globalMax (t + k) ≤ E.globalMax t + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := E.globalMax_step_le (t + k)
    change E.globalMax (t + k + 1) ≤ E.globalMax t + k + 1
    omega

theorem Execution.globalMax_upper_rate {n f : Nat} (E : Execution n f)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    E.globalMax t₂ ≤ E.globalMax t₁ + (t₂ - t₁) := by
  have hadd := E.globalMax_add_le t₁ (t₂ - t₁)
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [heq] at hadd
  exact hadd

/-- Local clock always dominates the quorum-derived successor of its current watermark table. -/
theorem Execution.quorumNext_le_clock {n f : Nat} (E : Execution n f)
    (h1 : 1 ≤ n - f) :
    ∀ t p, quorumNext (E.state t p).watermark (n - f) ≤ E.clock t p := by
  intro t
  induction t with
  | zero =>
    intro p
    change quorumNext (E.state 0 p).watermark (n - f) ≤ (E.state 0 p).clock
    rw [E.init p]
    change quorumNext (fun (_ : Fin n) => (none : Option Nat)) (n - f) ≤ 0
    rw [quorumNext_none h1]
  | succ t ih =>
    intro p
    rcases E.step_cases t p with hst | hstep
    · change quorumNext (E.state (t + 1) p).watermark (n - f) ≤ (E.state (t + 1) p).clock
      rw [hst]
      exact ih p
    · change quorumNext (E.state (t + 1) p).watermark (n - f) ≤ (E.state (t + 1) p).clock
      rw [hstep, protocolStep_watermark, protocolStep_clock]
      exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- All-cut quorum support invariant: if `m + 1 ≤ globalMax t`, then some survivor has clock `≥ m`. -/
theorem Execution.globalMax_survivor_support_succ {n f : Nat} (E : Execution n f)
    (hQuorum : 2 * f < n) :
    ∀ t m, m + 1 ≤ E.globalMax t → ∃ s, E.survives s ∧ m ≤ E.clock t s := by
  intro t
  induction t with
  | zero =>
    intro m hm
    rw [E.globalMax_zero] at hm
    omega
  | succ t ih =>
    intro m hm
    have hpos : 0 < E.globalMax (t + 1) := by omega
    obtain ⟨r, _, hreq⟩ := nat_finset_sup_pos (Finset.univ : Finset (Fin n))
      (fun p => E.clock (t + 1) p) hpos
    change E.globalMax (t + 1) = E.clock (t + 1) r at hreq
    have hr := hreq ▸ hm
    rcases E.step_cases t r with hst | hstep
    · have hprev : m + 1 ≤ E.globalMax t := by
        unfold Execution.clock at hr
        rw [hst] at hr
        exact le_trans hr (E.clock_le_globalMax t r)
      obtain ⟨s, hs_surv, hs_clk⟩ := ih m hprev
      exact ⟨s, hs_surv, le_trans hs_clk (E.clock_step_le t s)⟩
    · unfold Execution.clock at hr
      rw [hstep, protocolStep_clock] at hr
      rcases le_max_iff.mp hr with hclk | hrest
      · have hprev : m + 1 ≤ E.globalMax t :=
          le_trans hclk (E.clock_le_globalMax t r)
        obtain ⟨s, hs_surv, hs_clk⟩ := ih m hprev
        exact ⟨s, hs_surv, le_trans hs_clk (E.clock_step_le t s)⟩
      · rcases le_max_iff.mp hrest with hobs | hq
        · have hprev : m + 1 ≤ E.globalMax t :=
            le_trans hobs (E.maxWatermark_applyMsgs_le_globalMax t r)
          obtain ⟨s, hs_surv, hs_clk⟩ := ih m hprev
          exact ⟨s, hs_surv, le_trans hs_clk (E.clock_step_le t s)⟩
        · have hquor :=
            hasQuorum_of_succ_le_quorumNext
              (applyMsgs (E.state t r).watermark (E.consumed t r)) hq
          obtain ⟨S, hScard, hS⟩ := exists_survivor_set E
          have hgt :
              n < (supportSet (applyMsgs (E.state t r).watermark (E.consumed t r)) m).card +
                S.card := by
            unfold hasQuorum at hquor
            omega
          obtain ⟨s, hs⟩ := finset_inter_nonempty_of_card_add_gt _ S hgt
          have hs_supp :
              s ∈ supportSet (applyMsgs (E.state t r).watermark (E.consumed t r)) m :=
            (Finset.mem_inter.mp hs).1
          have hs_S : s ∈ S := (Finset.mem_inter.mp hs).2
          have hs_has :
              hasAtLeast (applyMsgs (E.state t r).watermark (E.consumed t r) s) m :=
            (Finset.mem_filter.mp hs_supp).2
          cases hw : applyMsgs (E.state t r).watermark (E.consumed t r) s with
          | none =>
            rw [hw] at hs_has
            exact False.elim hs_has
          | some v =>
            rw [hw] at hs_has
            have hv_le : v ≤ E.clock t s := E.applyMsgs_consumed_le_clock t r s v hw
            have hm_le : m ≤ E.clock (t + 1) s :=
              le_trans hs_has (le_trans hv_le (E.clock_step_le t s))
            exact ⟨s, hS s hs_S, hm_le⟩

/-- All-cut support: whenever `globalMax t > 0`, some survivor has clock at least `globalMax t - 1`. -/
theorem Execution.globalMax_survivor_support {n f : Nat} (E : Execution n f)
    (hQuorum : 2 * f < n) (t : Nat) (hpos : 0 < E.globalMax t) :
    ∃ s, E.survives s ∧ E.globalMax t - 1 ≤ E.clock t s := by
  have h : (E.globalMax t - 1) + 1 ≤ E.globalMax t := by omega
  exact E.globalMax_survivor_support_succ hQuorum t (E.globalMax t - 1) h

theorem Execution.globalMax_survivor_support_uncond {n f : Nat} (E : Execution n f)
    (hQuorum : 2 * f < n) (t : Nat) :
    ∃ s, E.survives s ∧ E.globalMax t - 1 ≤ E.clock t s := by
  by_cases hpos : 0 < E.globalMax t
  · exact E.globalMax_survivor_support hQuorum t hpos
  · obtain ⟨s, hs⟩ := exists_survivor E hQuorum
    exact ⟨s, hs, by omega⟩

/-! ### Eventual Scheduling and Transport Timing Specification -/

/-- Eventual partial-synchrony timing assumptions on scheduling and transport only.
    No constraint is placed on messages sent before `gst`, and old delayed messages
    may still arrive arbitrarily late after `gst`. -/
structure EventualTiming {n f : Nat} (E : Execution n f) where
  gst : Nat
  procBound : Nat
  msgBound : Nat
  procBound_pos : 0 < procBound
  msgBound_pos : 0 < msgBound
  /-- After `gst`, every survivor services within every window of length `procBound`. -/
  survivor_service :
    ∀ t p, gst ≤ t → E.survives p →
      ∃ t', t ≤ t' ∧ t' < t + procBound ∧ E.service t' p
  /-- Every actual send at or after `gst` to a surviving recipient is delivered with
      positive delay at most `msgBound`. -/
  post_gst_delivery :
    ∀ t_s p q, gst ≤ t_s → E.sent t_s p q → E.survives q →
      ∃ t_d, t_s < t_d ∧ t_d ≤ t_s + msgBound ∧ E.delivered t_s t_d p q

/-- One end-to-end survivor-to-survivor advertisement, delivery, and processing window. -/
def EventualTiming.roundBound {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) : Nat :=
  2 * T.procBound + T.msgBound

lemma EventualTiming.roundBound_pos {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) : 0 < T.roundBound := by
  have hp := T.procBound_pos
  have hm := T.msgBound_pos
  unfold EventualTiming.roundBound
  omega

/-! ### Post-GST Transport, Observation, Liveness, Skew, and Rate Theorems -/

/-- Post-GST actual send to a survivor is delivered and consumed within `msgBound + procBound`. -/
theorem post_gst_send_processed {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) {t_s : Nat} {p q : Fin n}
    (hgst : T.gst ≤ t_s) (hsent : E.sent t_s p q) (hq : E.survives q) :
    ∃ t_c, t_s < t_c ∧ t_c < t_s + T.msgBound + T.procBound ∧
      E.service t_c q ∧ Msg.mk p (E.clock t_s p) ∈ E.consumed t_c q := by
  obtain ⟨t_d, hts_td, htd_le, hdel⟩ := T.post_gst_delivery t_s p q hgst hsent hq
  have hgst_td : T.gst ≤ t_d := by omega
  obtain ⟨t_r, htd_tr, htr_lt, hserv_r⟩ := T.survivor_service t_d q hgst_td hq
  obtain ⟨t_c, htd_tc, htc_tr, hserv_c, hleast⟩ :=
    exists_least_ge (fun t => E.service t q) t_d t_r htd_tr hserv_r
  have hmem := E.delivered_consumed t_s t_d t_c p q hdel htd_tc hserv_c hleast
  exact ⟨t_c, by omega, by omega, hserv_c, hmem⟩

/-- Within `T.roundBound` after any post-GST cut `t`, every survivor `q` has processed a
    clock advertisement from every survivor `p` (including `p = q`) of value at least `clock t p`. -/
theorem survivor_observes_survivor {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) {t : Nat} {p q : Fin n}
    (hgst : T.gst ≤ t) (hp : E.survives p) (hq : E.survives q) :
    hasAtLeast ((E.state (t + T.roundBound) q).watermark p) (E.clock t p) ∧
    E.clock t p ≤ E.clock (t + T.roundBound) q := by
  obtain ⟨t_s, ht_ts, hts_lt, hserv_p⟩ := T.survivor_service t p hgst hp
  have hsent : E.sent t_s p q := E.surviving_broadcast t_s p hserv_p (hp (t_s + 1)) q
  obtain ⟨t_c, hts_tc, htc_lt, hserv_q, hmem⟩ :=
    post_gst_send_processed T (by omega) hsent hq
  have hstep : E.state (t_c + 1) q =
      protocolStep (n - f) (E.state t_c q) (E.consumed t_c q) :=
    E.surviving_step t_c q hserv_q (hq (t_c + 1))
  have hclk_le : E.clock t p ≤ E.clock t_s p := E.clock_mono p ht_ts
  have hwm_tc : hasAtLeast ((E.state (t_c + 1) q).watermark p) (E.clock t_s p) := by
    rw [hstep, protocolStep_watermark]
    exact hasAtLeast_applyMsgs_of_mem (E.consumed t_c q) (E.state t_c q).watermark hmem
  have hwm_tc' : hasAtLeast ((E.state (t_c + 1) q).watermark p) (E.clock t p) :=
    hasAtLeast_of_le hclk_le hwm_tc
  have hclk_tc : E.clock t_s p ≤ E.clock (t_c + 1) q := by
    change E.clock t_s p ≤ (E.state (t_c + 1) q).clock
    rw [hstep]
    exact le_protocolStep_clock_of_mem (n - f) (E.state t_c q) (E.consumed t_c q) hmem
  have hbound : t_c + 1 ≤ t + T.roundBound := by
    unfold EventualTiming.roundBound
    omega
  refine ⟨E.watermark_mono q p hbound hwm_tc', ?_⟩
  exact le_trans hclk_le (le_trans hclk_tc (E.clock_mono q hbound))

/-- One-step survivor-minimum progress after `gst`. -/
theorem survivor_advance_one {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t j : Nat}
    (hgst : T.gst ≤ t) (hall : ∀ p, E.survives p → j ≤ E.clock t p) :
    ∀ q, E.survives q → j + 1 ≤ E.clock (t + T.roundBound) q := by
  intro q hq
  obtain ⟨S, hScard, hS⟩ := exists_survivor_set E
  have hsub : S ⊆ supportSet (E.state (t + T.roundBound) q).watermark j := by
    intro p hp
    rw [supportSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ p, ?_⟩
    have hp_surv := hS p hp
    have hobs := (survivor_observes_survivor T hgst hp_surv hq).1
    exact hasAtLeast_of_le (hall p hp_surv) hobs
  have hquor : hasQuorum (E.state (t + T.roundBound) q).watermark (n - f) j :=
    le_trans hScard (Finset.card_le_card hsub)
  have h1 : 1 ≤ n - f := by omega
  exact le_trans (le_quorumNext _ h1 hquor)
    (E.quorumNext_le_clock h1 (t + T.roundBound) q)

/-- Bounded multi-step advance of the survivor clock minimum after `gst`. -/
theorem survivor_advance_many {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t j : Nat}
    (hgst : T.gst ≤ t) (hall : ∀ p, E.survives p → j ≤ E.clock t p) :
    ∀ k q, E.survives q → j + k ≤ E.clock (t + k * T.roundBound) q := by
  intro k
  induction k with
  | zero =>
    intro q hq
    simpa using hall q hq
  | succ k ih =>
    intro q hq
    have hstep := survivor_advance_one T hQuorum
      (t := t + k * T.roundBound) (j := j + k) (by omega) ih q hq
    have heq : t + k * T.roundBound + T.roundBound = t + (k + 1) * T.roundBound := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [heq] at hstep
    exact hstep

/-- Survivor clocks grow without bound. -/
theorem clocks_unbounded {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) (C : Nat) :
    ∃ t, ∀ q, E.survives q → C ≤ E.clock t q := by
  refine ⟨T.gst + C * T.roundBound, ?_⟩
  intro q hq
  have h := survivor_advance_many T hQuorum (t := T.gst) (j := 0)
    le_rfl (fun _ _ => Nat.zero_le _) C q hq
  simpa using h

/-- Eventual additive skew relative to `globalMax` (for every survivor after `gst + roundBound`). -/
theorem eventual_skew_globalMax {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t : Nat} {q : Fin n}
    (ht : T.gst + T.roundBound ≤ t) (hq : E.survives q) :
    E.globalMax t ≤ E.clock t q + (T.roundBound + 1) := by
  let t0 := t - T.roundBound
  have ht0_gst : T.gst ≤ t0 := by omega
  have ht_eq : t0 + T.roundBound = t := by omega
  obtain ⟨s, hs_surv, hs_clk⟩ := E.globalMax_survivor_support_uncond hQuorum t0
  have hobs : E.clock t0 s ≤ E.clock (t0 + T.roundBound) q :=
    (survivor_observes_survivor T ht0_gst hs_surv hq).2
  have hslope : E.globalMax (t0 + T.roundBound) ≤ E.globalMax t0 + T.roundBound :=
    E.globalMax_add_le t0 T.roundBound
  rw [ht_eq] at hobs hslope
  omega

/-- Eventual additive skew against every local clock, including stopped processes. -/
theorem eventual_skew_all_clocks {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t : Nat} {p q : Fin n}
    (ht : T.gst + T.roundBound ≤ t) (hq : E.survives q) :
    E.clock t p ≤ E.clock t q + (T.roundBound + 1) :=
  le_trans (E.clock_le_globalMax t p) (eventual_skew_globalMax T hQuorum ht hq)

/-- One guaranteed increase of `globalMax` within `3 * roundBound` after any post-GST cut
    (one catch-up window plus two common survivor advances). -/
theorem globalMax_step_advance {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t : Nat}
    (hgst : T.gst ≤ t) :
    E.globalMax t + 1 ≤ E.globalMax (t + 3 * T.roundBound) := by
  obtain ⟨s, hs_surv, hs_clk⟩ := E.globalMax_survivor_support_uncond hQuorum t
  have hcatch : ∀ q, E.survives q → E.globalMax t - 1 ≤ E.clock (t + T.roundBound) q := by
    intro q hq
    exact le_trans hs_clk (survivor_observes_survivor T hgst hs_surv hq).2
  have htwo := survivor_advance_many T hQuorum (t := t + T.roundBound)
    (j := E.globalMax t - 1) (by omega) hcatch 2
  obtain ⟨q, hq⟩ := exists_survivor E hQuorum
  have hqclk := htwo q hq
  have htime : t + T.roundBound + 2 * T.roundBound = t + 3 * T.roundBound := by omega
  rw [htime] at hqclk
  have hle := E.clock_le_globalMax (t + 3 * T.roundBound) q
  omega

theorem globalMax_advance_mul {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t : Nat}
    (hgst : T.gst ≤ t) :
    ∀ m, E.globalMax t + m ≤ E.globalMax (t + m * (3 * T.roundBound)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := globalMax_step_advance T hQuorum (t := t + m * (3 * T.roundBound)) (by omega)
    have htime : t + m * (3 * T.roundBound) + 3 * T.roundBound =
        t + (m + 1) * (3 * T.roundBound) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [htime] at hstep
    omega

/-- Linear lower rate for `globalMax` after `gst` (quotient form). -/
theorem globalMax_lower_rate {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t₁ t₂ : Nat}
    (hgst : T.gst ≤ t₁) (hle : t₁ ≤ t₂) :
    E.globalMax t₁ + (t₂ - t₁) / (3 * T.roundBound) ≤ E.globalMax t₂ := by
  let q := (t₂ - t₁) / (3 * T.roundBound)
  have hmul : q * (3 * T.roundBound) ≤ t₂ - t₁ :=
    Nat.div_mul_le_self (t₂ - t₁) (3 * T.roundBound)
  have htime : t₁ + q * (3 * T.roundBound) ≤ t₂ := by omega
  exact le_trans (globalMax_advance_mul T hQuorum hgst q) (E.globalMax_mono htime)

/-- Linear lower rate for `globalMax` after `gst` (division-free form with cut-endpoint slack). -/
theorem globalMax_lower_rate_mul {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t₁ t₂ : Nat}
    (hgst : T.gst ≤ t₁) (hle : t₁ ≤ t₂) :
    t₂ - t₁ ≤ (E.globalMax t₂ - E.globalMax t₁ + 1) * (3 * T.roundBound) := by
  have hrate := globalMax_lower_rate T hQuorum hgst hle
  have hDpos : 0 < 3 * T.roundBound := by
    have hrb := T.roundBound_pos
    omega
  have hq : (t₂ - t₁) / (3 * T.roundBound) ≤ E.globalMax t₂ - E.globalMax t₁ := by omega
  have hmul : ((t₂ - t₁) / (3 * T.roundBound)) * (3 * T.roundBound) ≤
      (E.globalMax t₂ - E.globalMax t₁) * (3 * T.roundBound) :=
    Nat.mul_le_mul_right (3 * T.roundBound) hq
  have hrem : (t₂ - t₁) % (3 * T.roundBound) < 3 * T.roundBound :=
    Nat.mod_lt (t₂ - t₁) hDpos
  have hdiv : (3 * T.roundBound) * ((t₂ - t₁) / (3 * T.roundBound)) +
      (t₂ - t₁) % (3 * T.roundBound) = t₂ - t₁ :=
    Nat.div_add_mod (t₂ - t₁) (3 * T.roundBound)
  rw [Nat.mul_comm (3 * T.roundBound) ((t₂ - t₁) / (3 * T.roundBound))] at hdiv
  rw [Nat.succ_mul]
  omega

/-! ### Bundled Eventual Distributed Clock Specification (Lynch §25.6.3, Theorem 25.25) -/

/-- Bundled safety, skew, rate, and liveness properties of the crash-stop eventual distributed
    clock, ready for the subsequent round-window construction. -/
structure EventualClockSpec {n f : Nat} (E : Execution n f)
    (tStable skewBound slowPeriod : Nat) : Prop where
  slowPeriod_pos : 0 < slowPeriod
  clock_mono : ∀ p t₁ t₂, t₁ ≤ t₂ → E.clock t₁ p ≤ E.clock t₂ p
  clock_le_globalMax : ∀ t p, E.clock t p ≤ E.globalMax t
  globalMax_upper_rate : ∀ t₁ t₂, t₁ ≤ t₂ →
    E.globalMax t₂ ≤ E.globalMax t₁ + (t₂ - t₁)
  globalMax_survivor_support : ∀ t, 0 < E.globalMax t →
    ∃ s, E.survives s ∧ E.globalMax t - 1 ≤ E.clock t s
  eventual_skew_globalMax : ∀ t q, tStable ≤ t → E.survives q →
    E.globalMax t ≤ E.clock t q + skewBound
  eventual_skew_all : ∀ t p q, tStable ≤ t → E.survives q →
    E.clock t p ≤ E.clock t q + skewBound
  eventual_globalMax_lower_rate : ∀ t₁ t₂, tStable ≤ t₁ → t₁ ≤ t₂ →
    E.globalMax t₁ + (t₂ - t₁) / slowPeriod ≤ E.globalMax t₂
  eventual_globalMax_lower_rate_mul : ∀ t₁ t₂, tStable ≤ t₁ → t₁ ≤ t₂ →
    t₂ - t₁ ≤ (E.globalMax t₂ - E.globalMax t₁ + 1) * slowPeriod
  clocks_unbounded : ∀ C, ∃ t, ∀ q, E.survives q → C ≤ E.clock t q

/-- Main theorem for the crash-stop eventual distributed clock protocol. -/
theorem eventual_clock {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) :
    EventualClockSpec E
      (T.gst + T.roundBound)
      (T.roundBound + 1)
      (3 * T.roundBound) where
  slowPeriod_pos := by
    have hrb := T.roundBound_pos
    omega
  clock_mono := fun p _ _ h => E.clock_mono p h
  clock_le_globalMax := fun t p => E.clock_le_globalMax t p
  globalMax_upper_rate := fun _ _ h => E.globalMax_upper_rate h
  globalMax_survivor_support := fun t hpos => E.globalMax_survivor_support hQuorum t hpos
  eventual_skew_globalMax := fun _ _ ht hq => eventual_skew_globalMax T hQuorum ht hq
  eventual_skew_all := fun _ _ _ ht hq => eventual_skew_all_clocks T hQuorum ht hq
  eventual_globalMax_lower_rate := fun _ _ ht hle =>
    globalMax_lower_rate T hQuorum (by omega) hle
  eventual_globalMax_lower_rate_mul := fun _ _ ht hle =>
    globalMax_lower_rate_mul T hQuorum (by omega) hle
  clocks_unbounded := fun C => clocks_unbounded T hQuorum C

end DistributedAlgorithms.IOA.EventualDistributedClock
