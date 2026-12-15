import DistributedAlgorithms.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Intervals

namespace DistributedAlgorithms.VariableSpeedElection

open DistributedAlgorithms.Ring

/-!
# Simultaneous-Start Variable-Speed Leader Election on a Unidirectional Ring

All processes start simultaneously holding their own UID token and remembering their
own UID as their smallest seen UID. A token of UID `u` waits `period u = 2 ^ u`
rounds before its first send and before every relay.

A round indexed `r` sends from boundary `r` and delivers at boundary `r + 1`.
Simultaneous send and receive are handled by applying the local send transition first
(`afterSend`) and then processing the incoming optional UID slot from the predecessor
(`receiveMsg`). None of the local rules reference the ring size, process position,
global UID assignment, or global minimum.
-/

/-! ## 1. Local Protocol API -/

/-- Waiting period for a token carrying UID `u`: `p(u) = 2 ^ u`. -/
def period (u : Nat) : Nat :=
  2 ^ u

/-- A token currently buffered at a node together with its remaining silent rounds before send. -/
structure Pending where
  token : Nat
  countdown : Nat
  deriving DecidableEq, Repr

/-- Purely local state of a ring process. -/
structure NodeState where
  ownUid : Nat
  minSeen : Nat
  pending : Option Pending
  elected : Bool
  deriving DecidableEq, Repr

/-- Initial local state of a process with UID `u`. -/
def initNode (u : Nat) : NodeState :=
  { ownUid := u
    minSeen := u
    pending := some { token := u, countdown := period u - 1 }
    elected := false }

/-- Local send rule: emit the pending token when its countdown reaches `0`. -/
def sendMsg (st : NodeState) : Option Nat :=
  match st.pending with
  | some { token := u, countdown := 0 } => some u
  | _ => none

/-- Local post-send state update applied before processing the incoming slot. -/
def afterSend (st : NodeState) : NodeState :=
  let nextPending :=
    match st.pending with
    | some { token := _, countdown := 0 } => none
    | some { token := u, countdown := w + 1 } => some { token := u, countdown := w }
    | none => none
  { st with pending := nextPending }

/-- Local inbox rule applied after `afterSend`. -/
def receiveMsg (st : NodeState) (msg : Option Nat) : NodeState :=
  match msg with
  | none => st
  | some v =>
    if v < st.minSeen then
      { st with
        minSeen := v
        pending := some { token := v, countdown := period v - 1 } }
    else if v = st.ownUid then
      { st with elected := true }
    else
      st

/-- One local synchronous round transition: send first, then process the inbox. -/
def localStep (st : NodeState) (inbox : Option Nat) : NodeState :=
  receiveMsg (afterSend st) inbox

/-! ### Local Transition Lemmas -/

@[simp] theorem afterSend_ownUid (st : NodeState) :
    (afterSend st).ownUid = st.ownUid := rfl

@[simp] theorem afterSend_minSeen (st : NodeState) :
    (afterSend st).minSeen = st.minSeen := rfl

@[simp] theorem afterSend_elected (st : NodeState) :
    (afterSend st).elected = st.elected := rfl

theorem afterSend_pending_none {st : NodeState} (h : st.pending = none) :
    (afterSend st).pending = none := by
  simp [afterSend, h]

theorem afterSend_pending_zero {st : NodeState} {u : Nat}
    (h : st.pending = some { token := u, countdown := 0 }) :
    (afterSend st).pending = none := by
  simp [afterSend, h]

theorem afterSend_pending_succ {st : NodeState} {u w : Nat}
    (h : st.pending = some { token := u, countdown := w + 1 }) :
    (afterSend st).pending = some { token := u, countdown := w } := by
  simp [afterSend, h]

theorem afterSend_pending_some_inv {st : NodeState} {v w : Nat}
    (h : (afterSend st).pending = some { token := v, countdown := w }) :
    st.pending = some { token := v, countdown := w + 1 } := by
  unfold afterSend at h
  cases hp : st.pending with
  | none => simp [hp] at h
  | some p =>
    cases p with
    | mk tok cnt =>
      cases cnt with
      | zero => simp [hp] at h
      | succ k =>
        simp [hp] at h
        rcases h with ⟨rfl, rfl⟩
        rfl

theorem sendMsg_eq_some_iff {st : NodeState} {v : Nat} :
    sendMsg st = some v ↔ st.pending = some { token := v, countdown := 0 } := by
  unfold sendMsg
  cases hp : st.pending with
  | none => simp
  | some p =>
    cases p with
    | mk tok cnt =>
      cases cnt with
      | zero => simp
      | succ w => simp

theorem sendMsg_eq_none_of_pending_none {st : NodeState} (h : st.pending = none) :
    sendMsg st = none := by
  simp [sendMsg, h]

theorem receiveMsg_ownUid (st : NodeState) (msg : Option Nat) :
    (receiveMsg st msg).ownUid = st.ownUid := by
  cases msg with
  | none => rfl
  | some v =>
    by_cases hlt : v < st.minSeen
    · simp [receiveMsg, hlt]
    · simp only [receiveMsg, ite_eq_right hlt]
      split <;> rfl

theorem receiveMsg_minSeen_le (st : NodeState) (msg : Option Nat) :
    (receiveMsg st msg).minSeen ≤ st.minSeen := by
  cases msg with
  | none => exact Nat.le_refl _
  | some v =>
    by_cases hlt : v < st.minSeen
    · simpa [receiveMsg, hlt] using Nat.le_of_lt hlt
    · simp only [receiveMsg, ite_eq_right hlt]
      split <;> exact Nat.le_refl _

theorem receiveMsg_elected_of_true (st : NodeState) (msg : Option Nat)
    (h : st.elected = true) :
    (receiveMsg st msg).elected = true := by
  cases msg with
  | none => exact h
  | some v =>
    by_cases hlt : v < st.minSeen
    · simp [receiveMsg, hlt, h]
    · simp only [receiveMsg, ite_eq_right hlt]
      split <;> simp [h]

theorem receiveMsg_of_lt_minSeen {st : NodeState} {v : Nat} (hlt : v < st.minSeen) :
    receiveMsg st (some v) =
      { st with
        minSeen := v
        pending := some { token := v, countdown := period v - 1 } } := by
  simp [receiveMsg, hlt]

theorem receiveMsg_of_le_minSeen {st : NodeState} {v : Nat} (hle : st.minSeen ≤ v) :
    receiveMsg st (some v) =
      if v = st.ownUid then { st with elected := true } else st := by
  simp [receiveMsg, Nat.not_lt.mpr hle]

theorem receiveMsg_pending_eq_of_no_lt {st : NodeState} {msg : Option Nat}
    (h : ∀ v, msg = some v → st.minSeen ≤ v) :
    (receiveMsg st msg).pending = st.pending := by
  cases msg with
  | none => rfl
  | some v =>
    rw [receiveMsg_of_le_minSeen (h v rfl)]
    by_cases hown : v = st.ownUid <;> simp [hown]

theorem receiveMsg_minSeen_eq_of_no_lt {st : NodeState} {msg : Option Nat}
    (h : ∀ v, msg = some v → st.minSeen ≤ v) :
    (receiveMsg st msg).minSeen = st.minSeen := by
  cases msg with
  | none => rfl
  | some v =>
    rw [receiveMsg_of_le_minSeen (h v rfl)]
    by_cases hown : v = st.ownUid <;> simp [hown]

theorem receiveMsg_elected_true_inv {st : NodeState} {msg : Option Nat}
    (hfalse : st.elected = false) (htrue : (receiveMsg st msg).elected = true) :
    msg = some st.ownUid := by
  cases msg with
  | none => simp [receiveMsg, hfalse] at htrue
  | some v =>
    by_cases hown : v = st.ownUid
    · simp [hown]
    · by_cases hlt : v < st.minSeen <;> simp [receiveMsg, hlt, hown, hfalse] at htrue

theorem receiveMsg_minSeen_changed_inv {st : NodeState} {msg : Option Nat} {u : Nat}
    (hne : st.minSeen ≠ u) (heq : (receiveMsg st msg).minSeen = u) :
    msg = some u ∧ u < st.minSeen := by
  cases msg with
  | none => exact absurd heq hne
  | some v =>
    by_cases hlt : v < st.minSeen
    · rw [receiveMsg_of_lt_minSeen hlt] at heq
      change v = u at heq
      exact ⟨congrArg some heq, heq ▸ hlt⟩
    · rw [receiveMsg_of_le_minSeen (Nat.le_of_not_lt hlt)] at heq
      by_cases hown : v = st.ownUid <;> simp [hown, hne] at heq

theorem receiveMsg_pending_some_cases {st : NodeState} {msg : Option Nat} {v w : Nat}
    (h : (receiveMsg st msg).pending = some { token := v, countdown := w }) :
    (msg = some v ∧ v < st.minSeen ∧ w = period v - 1) ∨
      st.pending = some { token := v, countdown := w } := by
  cases msg with
  | none => exact Or.inr h
  | some u =>
    by_cases hlt : u < st.minSeen
    · rw [receiveMsg_of_lt_minSeen hlt] at h
      have hu : u = v := congrArg Pending.token (Option.some.inj h)
      have hw : period u - 1 = w := congrArg Pending.countdown (Option.some.inj h)
      exact Or.inl ⟨congrArg some hu, hu ▸ hlt, hu ▸ hw.symm⟩
    · rw [receiveMsg_of_le_minSeen (Nat.le_of_not_lt hlt)] at h
      by_cases hown : u = st.ownUid <;> exact Or.inr (by simpa [hown] using h)

/-! ## 2. Synchronous Unidirectional Ring Evaluator -/

/-- Global network configuration of `n` ring processes. -/
abbrev Config (n : Nat) := Fin n → NodeState

/-- Initial synchronous configuration with simultaneous start. -/
def initConfig {n : Nat} (uid : Fin n → Nat) : Config n :=
  fun i => initNode (uid i)

/-- Optional UID slot sent by process `i` from configuration `cfg`. -/
def roundSend {n : Nat} (cfg : Config n) (i : Fin n) : Option Nat :=
  sendMsg (cfg i)

/-- Optional UID slot delivered to process `i` from its predecessor `prev i`. -/
def roundInbox {n : Nat} [NeZero n] (cfg : Config n) (i : Fin n) : Option Nat :=
  roundSend cfg (prev i)

/-- One synchronous round step across the unidirectional ring. -/
def stepConfig {n : Nat} [NeZero n] (cfg : Config n) : Config n :=
  fun i => localStep (cfg i) (roundInbox cfg i)

/-- Configuration at round boundary `t` (after `t` completed rounds). -/
def run {n : Nat} [NeZero n] (uid : Fin n → Nat) : Nat → Config n
  | 0 => initConfig uid
  | t + 1 => stepConfig (run uid t)

/-- Optional UID slot emitted by process `i` in round `r` (boundary `r` to `r + 1`). -/
def sentAt {n : Nat} [NeZero n] (uid : Fin n → Nat) (r : Nat) (i : Fin n) : Option Nat :=
  roundSend (run uid r) i

/-- Optional UID slot received by process `i` in round `r` (delivered at boundary `r + 1`). -/
def inboxAt {n : Nat} [NeZero n] (uid : Fin n → Nat) (r : Nat) (i : Fin n) : Option Nat :=
  roundInbox (run uid r) i

/-- Valid ring instance with `n > 0` and distinct positive natural UIDs. -/
structure RingInstance (n : Nat) [NeZero n] where
  uid : Fin n → Nat
  uid_pos : ∀ i, 0 < uid i
  uid_inj : Function.Injective uid

/-! ## 3. Ring Geometry and Arithmetic Helpers -/

theorem advance_prev_one {n : Nat} [NeZero n] (i : Fin n) :
    advance (prev i) 1 = i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]

theorem advance_inj_lt {n : Nat} [NeZero n] (i : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n) (h : advance i a = advance i b) : a = b := by
  by_cases hlt : a < b
  · exfalso
    have hstep : advance (advance i a) (b - a) = advance i a := by
      rw [advance_add, show a + (b - a) = b by omega, ← h]
    exact before_lap_ne (advance i a) (by omega) (by omega) hstep
  · by_cases hgt : b < a
    · exfalso
      have hstep : advance (advance i b) (a - b) = advance i b := by
        rw [advance_add, show b + (a - b) = a by omega, h]
      exact before_lap_ne (advance i b) (by omega) (by omega) hstep
    · omega

theorem exists_offset_lt {n : Nat} [NeZero n] (i j : Fin n) :
    ∃ k < n, advance i k = j := by
  by_cases h : j = i
  · exact ⟨0, Nat.pos_of_ne_zero (NeZero.ne n), by rw [advance_zero, h]⟩
  · obtain ⟨k, _, hlt, hk⟩ := reaches_before_lap i j h
    exact ⟨k, hlt, hk⟩

theorem period_pos (u : Nat) : 0 < period u := by
  unfold period
  exact Nat.pow_pos (by decide)

theorem nat_div_eq_of_le_of_lt {a b k : Nat} (hb : 0 < b)
    (h1 : k * b ≤ a) (h2 : a < (k + 1) * b) : a / b = k := by
  have hdecomp : a = b * k + (a - k * b) := by
    rw [Nat.mul_comm]
    omega
  have hlt : a - k * b < b := by
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  rw [hdecomp, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem div_period_eq {n uMin u : Nat} (hle : uMin ≤ u) :
    (n * period uMin) / period u = n / 2 ^ (u - uMin) := by
  have hpMin : 0 < period uMin := period_pos uMin
  have hpow : period u = 2 ^ (u - uMin) * period uMin := by
    unfold period
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  rw [hpow, Nat.mul_div_mul_right _ _ hpMin]

private theorem exists_min_on_fin {n : Nat} (f : Fin n → Nat) :
    ∀ m (_hm : m < n), ∃ i : Fin n, i.val ≤ m ∧ ∀ j : Fin n, j.val ≤ m → f i ≤ f j
  | 0, hm =>
    ⟨⟨0, hm⟩, Nat.le_refl 0, fun j hj => by
      have : j = ⟨0, hm⟩ := Fin.ext (by change j.val = 0; omega)
      rw [this]⟩
  | m + 1, _hm => by
    obtain ⟨i, hi_le, hi_min⟩ := exists_min_on_fin f m (by omega)
    let cur : Fin n := ⟨m + 1, _hm⟩
    by_cases h : f cur ≤ f i
    · refine ⟨cur, Nat.le_refl _, fun j hj => ?_⟩
      by_cases hjm : j.val ≤ m
      · exact Nat.le_trans h (hi_min j hjm)
      · have : j = cur := Fin.ext (by change j.val = m + 1; omega)
        rw [this]
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases hjm : j.val ≤ m
      · exact hi_min j hjm
      · have : j = cur := Fin.ext (by change j.val = m + 1; omega)
        rw [this]
        omega

theorem exists_min_owner {n : Nat} [NeZero n] (uid : Fin n → Nat) :
    ∃ iMin : Fin n, ∀ j : Fin n, uid iMin ≤ uid j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨iMin, _, hmin⟩ := exists_min_on_fin uid (n - 1) (by omega)
  exact ⟨iMin, fun j => hmin j (by omega)⟩

theorem min_owner_unique {n : Nat} {uid : Fin n → Nat} (hinj : Function.Injective uid)
    {i₁ i₂ : Fin n} (h₁ : ∀ j, uid i₁ ≤ uid j) (h₂ : ∀ j, uid i₂ ≤ uid j) :
    i₁ = i₂ :=
  hinj (Nat.le_antisymm (h₁ i₂) (h₂ i₁))

/-! ## 4. Finite Prefix Counting and Discrete Geometric Bound -/

/-- `1` if a round slot is occupied by a token, `0` if silent. -/
def slotOccupied (m : Option Nat) : Nat :=
  if m.isSome then 1 else 0

/-- Total occupied slots across all processes in round `r`. -/
def roundMessageCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (r : Nat) : Nat :=
  ∑ i : Fin n, slotOccupied (sentAt uid r i)

/-- Exact finite-prefix count of occupied slots across rounds `0, ..., T - 1` and all processes. -/
def prefixMessageCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (T : Nat) : Nat :=
  ∑ r ∈ Finset.range T, roundMessageCount uid r

/-- Finset of occupied `(round, process)` pairs in the prefix `0, ..., T - 1`. -/
def occupiedSlots {n : Nat} [NeZero n] (uid : Fin n → Nat) (T : Nat) :
    Finset (Nat × Fin n) :=
  (Finset.range T ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => (sentAt uid p.1 p.2).isSome = true)

theorem card_occupiedSlots_eq_prefixMessageCount {n : Nat} [NeZero n]
    (uid : Fin n → Nat) (T : Nat) :
    (occupiedSlots uid T).card = prefixMessageCount uid T := by
  unfold occupiedSlots prefixMessageCount roundMessageCount slotOccupied
  rw [Finset.card_filter, Finset.sum_product]

/-- Indicator that process `i` sends token `v` in round `r`. -/
def sentOfUid {n : Nat} [NeZero n] (uid : Fin n → Nat) (v : Nat) (r : Nat) (i : Fin n) : Nat :=
  if sentAt uid r i = some v then 1 else 0

/-- Total number of sends carrying token `v` during rounds `0, ..., T - 1`. -/
def uidSendCount {n : Nat} [NeZero n] (uid : Fin n → Nat) (T : Nat) (v : Nat) : Nat :=
  ∑ r ∈ Finset.range T, ∑ i : Fin n, sentOfUid uid v r i

private theorem nat_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Nat)
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private theorem nat_le_sum {α : Type*} [DecidableEq α] {s : Finset α} {f : α → Nat}
    {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  have hnot : a ∉ s.erase a := fun h => (Finset.mem_erase.mp h).1 rfl
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.sum_insert hnot]
  omega

private theorem nat_sum_le_sum_of_inj_mapsTo {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (g : α → β) (f : β → Nat)
    (hg_inj : Function.Injective g)
    (hg_mem : ∀ a ∈ s, g a ∈ t) :
    ∑ a ∈ s, f (g a) ≤ ∑ b ∈ t, f b := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hga : g a ∈ t := hg_mem a (Finset.mem_insert_self a s)
    have hnot : g a ∉ t.erase (g a) := fun h => (Finset.mem_erase.mp h).1 rfl
    have hsplit : ∑ b ∈ t, f b = f (g a) + ∑ b ∈ t.erase (g a), f b := by
      conv_lhs => rw [← Finset.insert_erase hga]
      rw [Finset.sum_insert hnot]
    rw [hsplit]
    have hsub : ∀ x ∈ s, g x ∈ t.erase (g a) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hg_mem x (Finset.mem_insert_of_mem hx)⟩
      intro heq
      exact ha (hg_inj heq ▸ hx)
    have hle := ih (t.erase (g a)) hsub
    omega

private theorem sum_ite_eq_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) :
    ∑ x ∈ s, (if x = a then 1 else 0) = 1 := by
  have hnot : a ∉ s.erase a := fun h => (Finset.mem_erase.mp h).1 rfl
  conv_lhs => rw [← Finset.insert_erase ha]
  rw [Finset.sum_insert hnot, ite_eq_left rfl]
  have hzero : ∑ x ∈ s.erase a, (if x = a then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    rw [ite_eq_right hne]
  omega

private theorem sum_range_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    ∑ r ∈ Finset.range a, f r ≤ ∑ r ∈ Finset.range b, f r := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ m ih =>
    by_cases hle : a ≤ m
    · have hnot : m ∉ Finset.range m := fun hm => Nat.lt_irrefl m (Finset.mem_range.mp hm)
      rw [Finset.range_add_one, Finset.sum_insert hnot]
      have := ih hle
      omega
    · have ha : a = m + 1 := by omega
      rw [ha]

private theorem sum_range_eq_of_zero_above (f : Nat → Nat) {E T : Nat}
    (hge : E ≤ T) (hzero : ∀ r, E ≤ r → f r = 0) :
    ∑ r ∈ Finset.range T, f r = ∑ r ∈ Finset.range E, f r := by
  induction T with
  | zero =>
    have hE : E = 0 := by omega
    rw [hE]
  | succ m ih =>
    by_cases hle : E ≤ m
    · have hnot : m ∉ Finset.range m := fun hm => Nat.lt_irrefl m (Finset.mem_range.mp hm)
      rw [Finset.range_add_one, Finset.sum_insert hnot, hzero m hle, Nat.zero_add, ih hle]
    · have hE : E = m + 1 := by omega
      rw [hE]

theorem sum_range_dvd_succ (p E : Nat) (hp : 0 < p) :
    ∑ r ∈ Finset.range E, (if p ∣ (r + 1) then 1 else 0) = E / p := by
  induction E with
  | zero => simp
  | succ m ih =>
    have hnot : m ∉ Finset.range m := fun hm => Nat.lt_irrefl m (Finset.mem_range.mp hm)
    rw [Finset.range_add_one, Finset.sum_insert hnot, ih]
    have hmod : m % p < p := Nat.mod_lt m hp
    have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
    by_cases h : m % p + 1 = p
    · have hmul : m + 1 = p * (m / p + 1) := by
        calc m + 1 = p * (m / p) + m % p + 1 := by omega
        _ = p * (m / p) + p := by omega
        _ = p * (m / p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hdvd : p ∣ (m + 1) := ⟨m / p + 1, hmul⟩
      rw [ite_eq_left hdvd, hmul, Nat.mul_div_cancel_left _ hp]
      omega
    · have hlt : m % p + 1 < p := by omega
      have heq : m + 1 = p * (m / p) + (m % p + 1) := by omega
      have hndvd : ¬ (p ∣ (m + 1)) := by
        intro hdvd
        have hrem : (m + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hrem2 : (m + 1) % p = m % p + 1 := by
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        omega
      have hdiv : (m + 1) / p = m / p := by
        rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt]
        omega
      rw [ite_eq_right hndvd, hdiv]
      omega

private theorem sum_range_succ' (f : Nat → Nat) (M : Nat) :
    ∑ k ∈ Finset.range (M + 1), f k = f 0 + ∑ k ∈ Finset.range M, f (k + 1) := by
  induction M with
  | zero =>
    simp [Finset.range_add_one]
  | succ m ih =>
    have hnot1 : m + 1 ∉ Finset.range (m + 1) :=
      fun h => Nat.lt_irrefl (m + 1) (Finset.mem_range.mp h)
    have hnot2 : m ∉ Finset.range m :=
      fun h => Nat.lt_irrefl m (Finset.mem_range.mp h)
    rw [Finset.range_add_one, Finset.sum_insert hnot1, ih]
    rw [Finset.range_add_one, Finset.sum_insert hnot2]
    omega

/-- Discrete geometric bound by induction and halving: `∑_{k < M} ⌊n / 2^k⌋ ≤ 2n - 1`. -/
theorem geometric_div_two_pow_le (M n : Nat) :
    ∑ k ∈ Finset.range M, n / 2 ^ k ≤ 2 * n - 1 := by
  induction M generalizing n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact Nat.zero_le _
  | succ m ih =>
    rw [sum_range_succ']
    have h0 : n / 2 ^ 0 = n := by
      rw [Nat.pow_zero, Nat.div_one]
    have hshift :
        ∑ k ∈ Finset.range m, n / 2 ^ (k + 1) =
          ∑ k ∈ Finset.range m, (n / 2) / 2 ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [h0, hshift]
    have hih := ih (n / 2)
    omega

/-- Strict discrete geometric bound for positive `n`: `∑_{k < M} ⌊n / 2^k⌋ < 2n`. -/
theorem geometric_div_two_pow_lt {n : Nat} (hn : 0 < n) (M : Nat) :
    ∑ k ∈ Finset.range M, n / 2 ^ k < 2 * n := by
  have hle := geometric_div_two_pow_le M n
  omega

/-! ## 5. Basic Invariants and Pending / Send Provenance -/

theorem run_ownUid {n : Nat} [NeZero n] (uid : Fin n → Nat) :
    ∀ t (i : Fin n), (run uid t i).ownUid = uid i
  | 0, _ => rfl
  | t + 1, i => by
    change (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).ownUid = uid i
    rw [receiveMsg_ownUid, afterSend_ownUid]
    exact run_ownUid uid t i

theorem run_minSeen_step {n : Nat} [NeZero n] (uid : Fin n → Nat) (t : Nat) (i : Fin n) :
    (run uid (t + 1) i).minSeen ≤ (run uid t i).minSeen := by
  change (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).minSeen ≤ (run uid t i).minSeen
  have h := receiveMsg_minSeen_le (afterSend (run uid t i)) (inboxAt uid t i)
  rw [afterSend_minSeen] at h
  exact h

theorem run_minSeen_antitone {n : Nat} [NeZero n] (uid : Fin n → Nat)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (i : Fin n) :
    (run uid t₂ i).minSeen ≤ (run uid t₁ i).minSeen := by
  induction t₂ with
  | zero =>
    have ht : t₁ = 0 := by omega
    rw [ht]
  | succ m ih =>
    by_cases hle : t₁ ≤ m
    · exact Nat.le_trans (run_minSeen_step uid m i) (ih hle)
    · have ht : t₁ = m + 1 := by omega
      rw [ht]

theorem run_minSeen_le_ownUid {n : Nat} [NeZero n] (uid : Fin n → Nat) (t : Nat) (i : Fin n) :
    (run uid t i).minSeen ≤ uid i :=
  run_minSeen_antitone uid (Nat.zero_le t) i

theorem run_elected_step {n : Nat} [NeZero n] (uid : Fin n → Nat) (t : Nat) (i : Fin n)
    (h : (run uid t i).elected = true) :
    (run uid (t + 1) i).elected = true := by
  change (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).elected = true
  apply receiveMsg_elected_of_true
  rw [afterSend_elected]
  exact h

theorem run_elected_mono {n : Nat} [NeZero n] (uid : Fin n → Nat)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (i : Fin n)
    (he : (run uid t₁ i).elected = true) :
    (run uid t₂ i).elected = true := by
  induction t₂ with
  | zero =>
    have ht : t₁ = 0 := by omega
    rw [ht] at he
    exact he
  | succ m ih =>
    by_cases hle : t₁ ≤ m
    · exact run_elected_step uid m i (ih hle)
    · have ht : t₁ = m + 1 := by omega
      rw [ht] at he
      exact he

/--
Pending token provenance and timing invariant:
every pending token `{ token := v, countdown := w }` at boundary `t` and process `i`
belongs to some owner `j` with `uid j = v`, sits at the unique hop offset `k = t / period v < n`
(`i = advance j k`), and satisfies the exact schedule equation `t + w + 1 = (k + 1) * period v`.
-/
theorem pending_invariant {n : Nat} [NeZero n] (uid : Fin n → Nat) :
    ∀ t (i : Fin n) v w,
      (run uid t i).pending = some { token := v, countdown := w } →
        ∃ j : Fin n, uid j = v ∧
          i = advance j (t / period v) ∧
          t + w + 1 = (t / period v + 1) * period v ∧
          t / period v < n
  | 0, i, v, w, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    simp only [run, initConfig, initNode] at h
    have hv : v = uid i := (congrArg Pending.token (Option.some.inj h)).symm
    have hw : w = period (uid i) - 1 := (congrArg Pending.countdown (Option.some.inj h)).symm
    subst hv
    subst hw
    have hp : 0 < period (uid i) := period_pos (uid i)
    refine ⟨i, rfl, ?_, ?_, ?_⟩
    · rw [Nat.zero_div, advance_zero]
    · rw [Nat.zero_div, Nat.zero_add, Nat.one_mul]
      omega
    · rw [Nat.zero_div]
      exact hn
  | t + 1, i, v, w, h => by
    change (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).pending =
      some { token := v, countdown := w } at h
    rcases receiveMsg_pending_some_cases h with ⟨hinbox, hlt, hw⟩ | hkept
    · have hsend : sentAt uid t (prev i) = some v := hinbox
      have hpend : (run uid t (prev i)).pending = some { token := v, countdown := 0 } :=
        sendMsg_eq_some_iff.mp hsend
      obtain ⟨j, hj, hloc, htime, hklt⟩ := pending_invariant uid t (prev i) v 0 hpend
      set k := t / period v
      have hp : 0 < period v := period_pos v
      have ht1 : t + 1 = (k + 1) * period v := by omega
      have hdiv : (t + 1) / period v = k + 1 := by
        rw [ht1, Nat.mul_div_cancel _ hp]
      have hi : i = advance j (k + 1) := by
        calc i = advance (prev i) 1 := (advance_prev_one i).symm
        _ = advance (advance j k) 1 := by rw [hloc]
        _ = advance j (k + 1) := advance_add j k 1
      have hk1_lt : k + 1 < n := by
        by_cases heq : k + 1 = n
        · exfalso
          have hij : i = j := by rw [hi, heq, advance_lap]
          have hms : (afterSend (run uid t i)).minSeen ≤ uid i := by
            rw [afterSend_minSeen]
            exact run_minSeen_le_ownUid uid t i
          have hv_eq : uid i = v := by rw [hij, hj]
          omega
        · omega
      refine ⟨j, hj, ?_, ?_, ?_⟩
      · rw [hdiv]
        exact hi
      · rw [hdiv, ht1, hw]
        have hmul : (k + 1 + 1) * period v = (k + 1) * period v + period v := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [hdiv]
        exact hk1_lt
    · have hpend : (run uid t i).pending = some { token := v, countdown := w + 1 } :=
        afterSend_pending_some_inv hkept
      obtain ⟨j, hj, hloc, htime, hklt⟩ := pending_invariant uid t i v (w + 1) hpend
      set k := t / period v with hk_def
      have hp : 0 < period v := period_pos v
      have hdm : period v * k + t % period v = t := by
        rw [hk_def]
        exact Nat.div_add_mod t (period v)
      have hle : k * period v ≤ t + 1 := by
        have : k * period v = period v * k := Nat.mul_comm _ _
        omega
      have hlt' : t + 1 < (k + 1) * period v := by omega
      have hdiv : (t + 1) / period v = k :=
        nat_div_eq_of_le_of_lt hp hle hlt'
      refine ⟨j, hj, ?_, ?_, ?_⟩
      · rw [hdiv]
        exact hloc
      · rw [hdiv]
        omega
      · rw [hdiv]
        exact hklt

/-- Send provenance: any token `v` sent at round `r` by `i` satisfies exact periodic timing and offset. -/
theorem sentAt_provenance {n : Nat} [NeZero n] (uid : Fin n → Nat)
    {r : Nat} {i : Fin n} {v : Nat} (hs : sentAt uid r i = some v) :
    ∃ j : Fin n, uid j = v ∧
      i = advance j (r / period v) ∧
      r + 1 = (r / period v + 1) * period v ∧
      r / period v < n := by
  have hpend : (run uid r i).pending = some { token := v, countdown := 0 } :=
    sendMsg_eq_some_iff.mp hs
  obtain ⟨j, hj, hloc, htime, hklt⟩ := pending_invariant uid r i v 0 hpend
  exact ⟨j, hj, hloc, by omega, hklt⟩

/-- Receive provenance: any token `v` delivered to `i` at round `r` arrives at offset `r / period v + 1`. -/
theorem inboxAt_provenance {n : Nat} [NeZero n] (uid : Fin n → Nat)
    {r : Nat} {i : Fin n} {v : Nat} (hr : inboxAt uid r i = some v) :
    ∃ j : Fin n, uid j = v ∧
      i = advance j (r / period v + 1) ∧
      r + 1 = (r / period v + 1) * period v ∧
      r / period v < n := by
  obtain ⟨j, hj, hloc, htime, hklt⟩ := sentAt_provenance uid hr
  refine ⟨j, hj, ?_, htime, hklt⟩
  calc i = advance (prev i) 1 := (advance_prev_one i).symm
  _ = advance (advance j (r / period v)) 1 := by rw [hloc]
  _ = advance j (r / period v + 1) := advance_add j (r / period v) 1

theorem sentAt_ge_min {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {r : Nat} {i : Fin n} {v : Nat} (hs : sentAt uid r i = some v) :
    uid iMin ≤ v := by
  obtain ⟨j, hj, _, _, _⟩ := sentAt_provenance uid hs
  rw [← hj]
  exact hmin j

theorem inboxAt_ge_min {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {r : Nat} {i : Fin n} {v : Nat} (hr : inboxAt uid r i = some v) :
    uid iMin ≤ v :=
  sentAt_ge_min hmin hr

theorem run_minSeen_ge_min {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ t (i : Fin n), uid iMin ≤ (run uid t i).minSeen
  | 0, i => hmin i
  | t + 1, i => by
    change uid iMin ≤ (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).minSeen
    cases hm : inboxAt uid t i with
    | none => exact run_minSeen_ge_min hmin t i
    | some v =>
      by_cases hlt : v < (afterSend (run uid t i)).minSeen
      · rw [receiveMsg_of_lt_minSeen hlt]
        exact inboxAt_ge_min hmin hm
      · rw [receiveMsg_of_le_minSeen (Nat.le_of_not_lt hlt)]
        split <;> exact run_minSeen_ge_min hmin t i

theorem run_minSeen_at_min {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) (t : Nat) :
    (run uid t iMin).minSeen = uid iMin :=
  Nat.le_antisymm (run_minSeen_le_ownUid uid t iMin) (run_minSeen_ge_min hmin t iMin)

theorem pending_none_persists_of_minSeen {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {t : Nat} {i : Fin n}
    (hms : (run uid t i).minSeen = uid iMin)
    (hp : (run uid t i).pending = none) :
    ∀ d, (run uid (t + d) i).pending = none
  | 0 => hp
  | d + 1 => by
    have hp_prev : (run uid (t + d) i).pending = none :=
      pending_none_persists_of_minSeen hmin hms hp d
    have hms_prev : (run uid (t + d) i).minSeen = uid iMin :=
      Nat.le_antisymm
        (Nat.le_trans (run_minSeen_antitone uid (Nat.le_add_right t d) i) (by rw [hms]))
        (run_minSeen_ge_min hmin (t + d) i)
    have hafter_p : (afterSend (run uid (t + d) i)).pending = none :=
      afterSend_pending_none hp_prev
    have hafter_m : (afterSend (run uid (t + d) i)).minSeen = uid iMin := by
      rw [afterSend_minSeen]
      exact hms_prev
    have hno_lt : ∀ v, inboxAt uid (t + d) i = some v →
        (afterSend (run uid (t + d) i)).minSeen ≤ v := by
      intro v hv
      rw [hafter_m]
      exact inboxAt_ge_min hmin hv
    change (receiveMsg (afterSend (run uid (t + d) i)) (inboxAt uid (t + d) i)).pending = none
    rw [receiveMsg_pending_eq_of_no_lt hno_lt, hafter_p]

/-! ## 6. Safety: Non-Minimum Tokens Cannot Complete a Lap and No Premature Election -/

/-- A non-minimum token `uid j` can never pass through `iMin`, so its hop offset stays strictly below `d`. -/
theorem non_min_pending_lt_dist {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin j : Fin n} (hmin : ∀ k, uid iMin ≤ uid k)
    {d : Nat} (hd0 : 0 < d) (hdlt : d < n) (hd : advance j d = iMin) :
    ∀ t (i : Fin n) w,
      (run uid t i).pending = some { token := uid j, countdown := w } →
        t / period (uid j) < d
  | 0, _, _, _ => by
    rw [Nat.zero_div]
    exact hd0
  | t + 1, i, w, h => by
    change (receiveMsg (afterSend (run uid t i)) (inboxAt uid t i)).pending =
      some { token := uid j, countdown := w } at h
    rcases receiveMsg_pending_some_cases h with ⟨hinbox, hlt, _⟩ | hkept
    · have hsend : sentAt uid t (prev i) = some (uid j) := hinbox
      have hpend : (run uid t (prev i)).pending = some { token := uid j, countdown := 0 } :=
        sendMsg_eq_some_iff.mp hsend
      have hk_lt_d : t / period (uid j) < d :=
        non_min_pending_lt_dist hinj hmin hd0 hdlt hd t (prev i) 0 hpend
      obtain ⟨j', hj', hloc, htime, _⟩ := sentAt_provenance uid hsend
      have hjj : j' = j := hinj hj'
      subst j'
      set k := t / period (uid j)
      have hp : 0 < period (uid j) := period_pos (uid j)
      have hdiv : (t + 1) / period (uid j) = k + 1 := by
        rw [htime, Nat.mul_div_cancel _ hp]
      have hi : i = advance j (k + 1) := by
        calc i = advance (prev i) 1 := (advance_prev_one i).symm
        _ = advance (advance j k) 1 := by rw [hloc]
        _ = advance j (k + 1) := advance_add j k 1
      rw [hdiv]
      by_cases hkd : k + 1 = d
      · exfalso
        have hiMin : i = iMin := by rw [hi, hkd, hd]
        have hms : (afterSend (run uid t i)).minSeen = uid iMin := by
          rw [afterSend_minSeen, hiMin]
          exact run_minSeen_at_min hmin t
        have hge : uid iMin ≤ uid j := hmin j
        omega
      · omega
    · have hpend : (run uid t i).pending = some { token := uid j, countdown := w + 1 } :=
        afterSend_pending_some_inv hkept
      have hk_lt_d : t / period (uid j) < d :=
        non_min_pending_lt_dist hinj hmin hd0 hdlt hd t i (w + 1) hpend
      obtain ⟨_, _, _, htime, _⟩ := pending_invariant uid t i (uid j) (w + 1) hpend
      set k := t / period (uid j) with hk_def
      have hp : 0 < period (uid j) := period_pos (uid j)
      have hdm : period (uid j) * k + t % period (uid j) = t := by
        rw [hk_def]
        exact Nat.div_add_mod t (period (uid j))
      have hle : k * period (uid j) ≤ t + 1 := by
        have : k * period (uid j) = period (uid j) * k := Nat.mul_comm _ _
        omega
      have hlt' : t + 1 < (k + 1) * period (uid j) := by omega
      have hdiv : (t + 1) / period (uid j) = k :=
        nat_div_eq_of_le_of_lt hp hle hlt'
      rw [hdiv]
      exact hk_lt_d

/-- No non-minimum process ever sets its elected bit. -/
theorem non_min_never_elected {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {j : Fin n} (hne : j ≠ iMin) :
    ∀ t, (run uid t j).elected = false
  | 0 => rfl
  | t + 1 => by
    have hprev : (run uid t j).elected = false :=
      non_min_never_elected hinj hmin hne t
    by_cases he : (run uid (t + 1) j).elected = true
    · exfalso
      have hafter : (afterSend (run uid t j)).elected = false := by
        rw [afterSend_elected]
        exact hprev
      change (receiveMsg (afterSend (run uid t j)) (inboxAt uid t j)).elected = true at he
      have hinbox : inboxAt uid t j = some (uid j) := by
        have h := receiveMsg_elected_true_inv hafter he
        rw [afterSend_ownUid, run_ownUid] at h
        exact h
      have hsend : sentAt uid t (prev j) = some (uid j) := hinbox
      have hpend : (run uid t (prev j)).pending = some { token := uid j, countdown := 0 } :=
        sendMsg_eq_some_iff.mp hsend
      obtain ⟨d, hd0, hdlt, hd⟩ := reaches_before_lap j iMin hne.symm
      have hk_lt_d : t / period (uid j) < d :=
        non_min_pending_lt_dist hinj hmin hd0 hdlt hd t (prev j) 0 hpend
      obtain ⟨j', hj', hloc, _, hklt⟩ := sentAt_provenance uid hsend
      have hjj : j' = j := hinj hj'
      subst j'
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hprev_eq : advance j (n - 1) = advance j (t / period (uid j)) := hloc
      have hk_eq : n - 1 = t / period (uid j) :=
        advance_inj_lt j (by omega) hklt hprev_eq
      omega
    · cases hval : (run uid (t + 1) j).elected with
      | false => rfl
      | true => exact absurd hval he

/-- The minimum owner is not elected strictly before boundary `n * period (uid iMin)`. -/
theorem min_owner_not_elected_before {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ t < n * period (uid iMin), (run uid t iMin).elected = false
  | 0, _ => rfl
  | t + 1, ht => by
    have hprev : (run uid t iMin).elected = false :=
      min_owner_not_elected_before hinj hmin t (by omega)
    by_cases he : (run uid (t + 1) iMin).elected = true
    · exfalso
      have hafter : (afterSend (run uid t iMin)).elected = false := by
        rw [afterSend_elected]
        exact hprev
      change (receiveMsg (afterSend (run uid t iMin)) (inboxAt uid t iMin)).elected = true at he
      have hinbox : inboxAt uid t iMin = some (uid iMin) := by
        have h := receiveMsg_elected_true_inv hafter he
        rw [afterSend_ownUid, run_ownUid] at h
        exact h
      obtain ⟨j, hj, hloc, htime, hklt⟩ := inboxAt_provenance uid hinbox
      have hji : j = iMin := hinj hj
      subst j
      set k := t / period (uid iMin)
      have hk1_eq : k + 1 = n := by
        by_cases hlt : k + 1 < n
        · exfalso
          exact before_lap_ne iMin (Nat.succ_pos k) hlt hloc.symm
        · omega
      rw [hk1_eq] at htime
      omega
    · cases hval : (run uid (t + 1) iMin).elected with
      | false => rfl
      | true => exact absurd hval he

/-! ## 7. Liveness, Exact Periodic Traversal, Exact Election, and Silence -/

/-- No non-minimum node `advance iMin m` (`0 < m < n`) sees `uid iMin` before boundary `m * p(min)`. -/
theorem minSeen_ne_uMin_before_arrival {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ t m, 0 < m → m < n → t < m * period (uid iMin) →
      (run uid t (advance iMin m)).minSeen ≠ uid iMin
  | 0, m, hm0, hmlt, _ => by
    simp only [run, initConfig, initNode]
    intro heq
    exact before_lap_ne iMin hm0 hmlt (hinj heq)
  | t + 1, m, hm0, hmlt, ht => by
    intro heq
    have hprev : (run uid t (advance iMin m)).minSeen ≠ uid iMin :=
      minSeen_ne_uMin_before_arrival hinj hmin t m hm0 hmlt (by omega)
    have hafter : (afterSend (run uid t (advance iMin m))).minSeen ≠ uid iMin := by
      rw [afterSend_minSeen]
      exact hprev
    change (receiveMsg (afterSend (run uid t (advance iMin m)))
      (inboxAt uid t (advance iMin m))).minSeen = uid iMin at heq
    obtain ⟨hinbox, _⟩ := receiveMsg_minSeen_changed_inv hafter heq
    obtain ⟨j, hj, hloc, htime, hklt⟩ := inboxAt_provenance uid hinbox
    have hji : j = iMin := hinj hj
    subst j
    set k := t / period (uid iMin)
    have hk1_lt : k + 1 < n := by
      by_cases hk1_eq : k + 1 = n
      · exfalso
        rw [hk1_eq, advance_lap] at hloc
        exact before_lap_ne iMin hm0 hmlt hloc
      · omega
    have hmk : m = k + 1 := advance_inj_lt iMin hmlt hk1_lt hloc
    rw [hmk] at ht
    omega

/-- Once `uid iMin` is loaded at `advance iMin k` at boundary `k * p(min)`, it counts down uninterrupted. -/
theorem min_token_hold {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {k : Nat}
    (hp0 : (run uid (k * period (uid iMin)) (advance iMin k)).pending =
      some { token := uid iMin, countdown := period (uid iMin) - 1 })
    (hm0 : (run uid (k * period (uid iMin)) (advance iMin k)).minSeen = uid iMin) :
    ∀ d < period (uid iMin),
      (run uid (k * period (uid iMin) + d) (advance iMin k)).pending =
        some { token := uid iMin, countdown := period (uid iMin) - 1 - d } ∧
      (run uid (k * period (uid iMin) + d) (advance iMin k)).minSeen = uid iMin
  | 0, _ => by
    simp only [Nat.add_zero, Nat.sub_zero]
    exact ⟨hp0, hm0⟩
  | d + 1, hd => by
    obtain ⟨hp_prev, hm_prev⟩ := min_token_hold hmin hp0 hm0 d (by omega)
    have hcnt : period (uid iMin) - 1 - d = (period (uid iMin) - 1 - (d + 1)) + 1 := by omega
    rw [hcnt] at hp_prev
    have hafter_p :
        (afterSend (run uid (k * period (uid iMin) + d) (advance iMin k))).pending =
          some { token := uid iMin, countdown := period (uid iMin) - 1 - (d + 1) } :=
      afterSend_pending_succ hp_prev
    have hafter_m :
        (afterSend (run uid (k * period (uid iMin) + d) (advance iMin k))).minSeen =
          uid iMin := by
      rw [afterSend_minSeen]
      exact hm_prev
    have hno_lt : ∀ v,
        inboxAt uid (k * period (uid iMin) + d) (advance iMin k) = some v →
          (afterSend (run uid (k * period (uid iMin) + d) (advance iMin k))).minSeen ≤ v := by
      intro v hv
      rw [hafter_m]
      exact inboxAt_ge_min hmin hv
    have hstep_eq : k * period (uid iMin) + (d + 1) = (k * period (uid iMin) + d) + 1 := by omega
    rw [hstep_eq]
    constructor
    · change (receiveMsg (afterSend (run uid (k * period (uid iMin) + d) (advance iMin k)))
        (inboxAt uid (k * period (uid iMin) + d) (advance iMin k))).pending = _
      rw [receiveMsg_pending_eq_of_no_lt hno_lt, hafter_p]
    · change (receiveMsg (afterSend (run uid (k * period (uid iMin) + d) (advance iMin k)))
        (inboxAt uid (k * period (uid iMin) + d) (advance iMin k))).minSeen = _
      rw [receiveMsg_minSeen_eq_of_no_lt hno_lt, hafter_m]

/-- Exact scheduled arrival of the minimum token at every process `advance iMin k` (`k < n`). -/
theorem min_token_arrival {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ k < n,
      (run uid (k * period (uid iMin)) (advance iMin k)).pending =
        some { token := uid iMin, countdown := period (uid iMin) - 1 } ∧
      (run uid (k * period (uid iMin)) (advance iMin k)).minSeen = uid iMin
  | 0, _ => by
    simp [run, initConfig, initNode]
  | k + 1, hk => by
    have hp : 0 < period (uid iMin) := period_pos (uid iMin)
    obtain ⟨hp0, hm0⟩ := min_token_arrival hinj hmin k (by omega)
    obtain ⟨hp_last, _⟩ := min_token_hold hmin hp0 hm0 (period (uid iMin) - 1) (by omega)
    have hcnt_zero : period (uid iMin) - 1 - (period (uid iMin) - 1) = 0 := by omega
    rw [hcnt_zero] at hp_last
    set r := k * period (uid iMin) + (period (uid iMin) - 1)
    have hr1 : r + 1 = (k + 1) * period (uid iMin) := by
      have : (k + 1) * period (uid iMin) = k * period (uid iMin) + period (uid iMin) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsend : sentAt uid r (advance iMin k) = some (uid iMin) :=
      sendMsg_eq_some_iff.mpr hp_last
    have hinbox : inboxAt uid r (advance iMin (k + 1)) = some (uid iMin) := by
      unfold inboxAt roundInbox
      rw [prev_forward]
      exact hsend
    have hne_min : (run uid r (advance iMin (k + 1))).minSeen ≠ uid iMin :=
      minSeen_ne_uMin_before_arrival hinj hmin r (k + 1) (Nat.succ_pos k) hk (by omega)
    have hge_min : uid iMin ≤ (run uid r (advance iMin (k + 1))).minSeen :=
      run_minSeen_ge_min hmin r (advance iMin (k + 1))
    have hlt_min : uid iMin < (afterSend (run uid r (advance iMin (k + 1)))).minSeen := by
      rw [afterSend_minSeen]
      omega
    rw [← hr1]
    have hstep :
        run uid (r + 1) (advance iMin (k + 1)) =
          { afterSend (run uid r (advance iMin (k + 1))) with
            minSeen := uid iMin
            pending := some { token := uid iMin, countdown := period (uid iMin) - 1 } } := by
      change receiveMsg (afterSend (run uid r (advance iMin (k + 1))))
        (inboxAt uid r (advance iMin (k + 1))) = _
      rw [hinbox, receiveMsg_of_lt_minSeen hlt_min]
    rw [hstep]
    exact ⟨rfl, rfl⟩

/-- The minimum token is sent at exact periodic round `(k + 1) * p(min) - 1` from `advance iMin k`. -/
theorem min_token_sent_at_hop {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {k : Nat} (hk : k < n) :
    sentAt uid ((k + 1) * period (uid iMin) - 1) (advance iMin k) = some (uid iMin) := by
  have hp : 0 < period (uid iMin) := period_pos (uid iMin)
  obtain ⟨hp0, hm0⟩ := min_token_arrival hinj hmin k hk
  obtain ⟨hp_last, _⟩ := min_token_hold hmin hp0 hm0 (period (uid iMin) - 1) (by omega)
  have hcnt_zero : period (uid iMin) - 1 - (period (uid iMin) - 1) = 0 := by omega
  rw [hcnt_zero] at hp_last
  have hr_eq : k * period (uid iMin) + (period (uid iMin) - 1) =
      (k + 1) * period (uid iMin) - 1 := by
    have : (k + 1) * period (uid iMin) = k * period (uid iMin) + period (uid iMin) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hr_eq] at hp_last
  exact sendMsg_eq_some_iff.mpr hp_last

/-- Exact characterization of all sends of the minimum token: periodic, once per link, never repeated. -/
theorem min_token_sent_iff {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    (r : Nat) (i : Fin n) :
    sentAt uid r i = some (uid iMin) ↔
      ∃ k < n, r + 1 = (k + 1) * period (uid iMin) ∧ i = advance iMin k := by
  constructor
  · intro hs
    obtain ⟨j, hj, hloc, htime, hklt⟩ := sentAt_provenance uid hs
    have hji : j = iMin := hinj hj
    subst j
    exact ⟨r / period (uid iMin), hklt, htime, hloc⟩
  · rintro ⟨k, hk, hr, hi⟩
    have hr_eq : r = (k + 1) * period (uid iMin) - 1 := by omega
    rw [hr_eq, hi]
    exact min_token_sent_at_hop hinj hmin hk

/-- After `advance iMin k` forwards the minimum token at boundary `(k + 1) * p(min)`, its pending slot stays empty forever. -/
theorem min_token_cleared_from {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    {k : Nat} (hk : k < n) :
    ∀ t, (k + 1) * period (uid iMin) ≤ t →
      (run uid t (advance iMin k)).pending = none := by
  have hp : 0 < period (uid iMin) := period_pos (uid iMin)
  obtain ⟨hp0, hm0⟩ := min_token_arrival hinj hmin k hk
  obtain ⟨hp_last, hm_last⟩ := min_token_hold hmin hp0 hm0 (period (uid iMin) - 1) (by omega)
  have hcnt_zero : period (uid iMin) - 1 - (period (uid iMin) - 1) = 0 := by omega
  rw [hcnt_zero] at hp_last
  set r := k * period (uid iMin) + (period (uid iMin) - 1)
  have hr1 : r + 1 = (k + 1) * period (uid iMin) := by
    have : (k + 1) * period (uid iMin) = k * period (uid iMin) + period (uid iMin) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hafter_p : (afterSend (run uid r (advance iMin k))).pending = none :=
    afterSend_pending_zero hp_last
  have hafter_m : (afterSend (run uid r (advance iMin k))).minSeen = uid iMin := by
    rw [afterSend_minSeen]
    exact hm_last
  have hno_lt : ∀ v, inboxAt uid r (advance iMin k) = some v →
      (afterSend (run uid r (advance iMin k))).minSeen ≤ v := by
    intro v hv
    rw [hafter_m]
    exact inboxAt_ge_min hmin hv
  have hp_after : (run uid ((k + 1) * period (uid iMin)) (advance iMin k)).pending = none := by
    rw [← hr1]
    change (receiveMsg (afterSend (run uid r (advance iMin k)))
      (inboxAt uid r (advance iMin k))).pending = none
    rw [receiveMsg_pending_eq_of_no_lt hno_lt, hafter_p]
  have hm_after : (run uid ((k + 1) * period (uid iMin)) (advance iMin k)).minSeen = uid iMin := by
    rw [← hr1]
    change (receiveMsg (afterSend (run uid r (advance iMin k)))
      (inboxAt uid r (advance iMin k))).minSeen = uid iMin
    rw [receiveMsg_minSeen_eq_of_no_lt hno_lt, hafter_m]
  intro t ht
  rw [show t = (k + 1) * period (uid iMin) + (t - (k + 1) * period (uid iMin)) by omega]
  exact pending_none_persists_of_minSeen hmin hm_after hp_after _

/-- Every pending slot in the entire ring is empty from boundary `n * p(min)` onward. -/
theorem silent_pending_from_election {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ t, n * period (uid iMin) ≤ t → ∀ i : Fin n, (run uid t i).pending = none := by
  intro t ht i
  obtain ⟨k, hk, hi⟩ := exists_offset_lt iMin i
  have hle : (k + 1) * period (uid iMin) ≤ n * period (uid iMin) :=
    Nat.mul_le_mul_right (period (uid iMin)) hk
  rw [← hi]
  exact min_token_cleared_from hinj hmin hk t (Nat.le_trans hle ht)

/-- All ring links are completely silent from round `n * p(min)` onward. -/
theorem silent_from_election {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ r, n * period (uid iMin) ≤ r → ∀ i : Fin n, sentAt uid r i = none := by
  intro r hr i
  exact sendMsg_eq_none_of_pending_none (silent_pending_from_election hinj hmin r hr i)

/-- The minimum owner elects at exact boundary `n * p(min)`. -/
theorem min_owner_elected_at {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    (run uid (n * period (uid iMin)) iMin).elected = true := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < period (uid iMin) := period_pos (uid iMin)
  have hnp : 0 < n * period (uid iMin) := Nat.mul_pos hn hp
  have hpred_lt : n - 1 < n := by omega
  have hsend : sentAt uid (n * period (uid iMin) - 1) (advance iMin (n - 1)) =
      some (uid iMin) := by
    have h := min_token_sent_at_hop hinj hmin hpred_lt
    have hmul : (n - 1 + 1) * period (uid iMin) = n * period (uid iMin) := by
      rw [show n - 1 + 1 = n by omega]
    rw [hmul] at h
    exact h
  have hinbox : inboxAt uid (n * period (uid iMin) - 1) iMin = some (uid iMin) := hsend
  have hstep_eq : n * period (uid iMin) = (n * period (uid iMin) - 1) + 1 := by omega
  rw [hstep_eq]
  change (receiveMsg (afterSend (run uid (n * period (uid iMin) - 1) iMin))
    (inboxAt uid (n * period (uid iMin) - 1) iMin)).elected = true
  rw [hinbox]
  have hms : (afterSend (run uid (n * period (uid iMin) - 1) iMin)).minSeen = uid iMin := by
    rw [afterSend_minSeen]
    exact run_minSeen_at_min hmin _
  have hown : (afterSend (run uid (n * period (uid iMin) - 1) iMin)).ownUid = uid iMin := by
    rw [afterSend_ownUid]
    exact run_ownUid uid _ iMin
  have hle : (afterSend (run uid (n * period (uid iMin) - 1) iMin)).minSeen ≤ uid iMin := by
    rw [hms]
  rw [receiveMsg_of_le_minSeen hle, ite_eq_left hown.symm]

/-- Leader output persists at `iMin` for every boundary `t ≥ n * p(min)`. -/
theorem min_owner_elected_from {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    ∀ t, n * period (uid iMin) ≤ t → (run uid t iMin).elected = true :=
  fun _ ht => run_elected_mono uid ht iMin (min_owner_elected_at hinj hmin)

/-- Exact election characterization across all boundaries and processes. -/
theorem elected_iff {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    (t : Nat) (i : Fin n) :
    (run uid t i).elected = true ↔ i = iMin ∧ n * period (uid iMin) ≤ t := by
  constructor
  · intro he
    by_cases hi : i = iMin
    · subst i
      refine ⟨rfl, ?_⟩
      by_cases ht : n * period (uid iMin) ≤ t
      · exact ht
      · exfalso
        have hfalse := min_owner_not_elected_before hinj hmin t (by omega)
        rw [hfalse] at he
        cases he
    · exfalso
      have hfalse := non_min_never_elected hinj hmin hi t
      rw [hfalse] at he
      cases he
  · rintro ⟨rfl, ht⟩
    exact min_owner_elected_from hinj hmin t ht

/-! ## 8. Message Complexity Bound (`< 2 * n` Occupied Slots) -/

theorem prefixMessageCount_le_at_election {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    (T : Nat) :
    prefixMessageCount uid T ≤ prefixMessageCount uid (n * period (uid iMin)) := by
  unfold prefixMessageCount
  by_cases hT : T ≤ n * period (uid iMin)
  · exact sum_range_mono (roundMessageCount uid) hT
  · have hzero : ∀ r, n * period (uid iMin) ≤ r → roundMessageCount uid r = 0 := by
      intro r hr
      unfold roundMessageCount
      apply Finset.sum_eq_zero
      intro i _
      rw [silent_from_election hinj hmin r hr i]
      rfl
    rw [sum_range_eq_of_zero_above (roundMessageCount uid) (by omega) hzero]

theorem prefixMessageCount_eq_sum_uidSendCount {n : Nat} [NeZero n]
    {uid : Fin n → Nat} (hinj : Function.Injective uid) (T : Nat) :
    prefixMessageCount uid T = ∑ j : Fin n, uidSendCount uid T (uid j) := by
  unfold prefixMessageCount roundMessageCount uidSendCount
  have hpt : ∀ r (i : Fin n),
      slotOccupied (sentAt uid r i) = ∑ j : Fin n, sentOfUid uid (uid j) r i := by
    intro r i
    cases hs : sentAt uid r i with
    | none =>
      have hlhs : slotOccupied none = 0 := rfl
      rw [hlhs]
      symm
      apply Finset.sum_eq_zero
      intro j _
      unfold sentOfUid
      rw [hs]
      simp
    | some v =>
      have hlhs : slotOccupied (some v) = 1 := rfl
      rw [hlhs]
      obtain ⟨j₀, hj₀, _, _, _⟩ := sentAt_provenance uid hs
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          sentOfUid uid (uid j) r i = if j = j₀ then 1 else 0 := by
        intro j _
        unfold sentOfUid
        rw [hs]
        by_cases hj : j = j₀
        · rw [hj, ite_eq_left (congrArg some hj₀.symm), ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hj (hinj (hj₀.trans (Option.some.inj h))).symm), ite_eq_right hj]
      rw [Finset.sum_congr rfl hterm, sum_ite_eq_one Finset.univ j₀ (Finset.mem_univ j₀)]
  have h1 :
      ∑ r ∈ Finset.range T, ∑ i : Fin n, slotOccupied (sentAt uid r i) =
        ∑ r ∈ Finset.range T, ∑ i : Fin n, ∑ j : Fin n, sentOfUid uid (uid j) r i := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    exact hpt r i
  have h2 :
      ∑ r ∈ Finset.range T, ∑ i : Fin n, ∑ j : Fin n, sentOfUid uid (uid j) r i =
        ∑ r ∈ Finset.range T, ∑ j : Fin n, ∑ i : Fin n, sentOfUid uid (uid j) r i := by
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  have h3 :
      ∑ r ∈ Finset.range T, ∑ j : Fin n, ∑ i : Fin n, sentOfUid uid (uid j) r i =
        ∑ j : Fin n, ∑ r ∈ Finset.range T, ∑ i : Fin n, sentOfUid uid (uid j) r i :=
    Finset.sum_comm
  exact h1.trans (h2.trans h3)

/-- Any token with UID `uid j` can send at most `⌊T / period (uid j)⌋` times in the first `T` rounds. -/
theorem uidSendCount_le_div {n : Nat} [NeZero n]
    {uid : Fin n → Nat} (hinj : Function.Injective uid) (T : Nat) (j : Fin n) :
    uidSendCount uid T (uid j) ≤ T / period (uid j) := by
  unfold uidSendCount
  have hp : 0 < period (uid j) := period_pos (uid j)
  have hround : ∀ r ∈ Finset.range T,
      ∑ i : Fin n, sentOfUid uid (uid j) r i ≤
        if period (uid j) ∣ (r + 1) then 1 else 0 := by
    intro r _
    by_cases hdvd : period (uid j) ∣ (r + 1)
    · rw [ite_eq_left hdvd]
      let i₀ : Fin n := advance j (r / period (uid j))
      have hle :
          ∑ i : Fin n, sentOfUid uid (uid j) r i ≤
            ∑ i : Fin n, (if i = i₀ then 1 else 0) := by
        apply nat_sum_le_sum
        intro i _
        unfold sentOfUid
        by_cases hs : sentAt uid r i = some (uid j)
        · rw [ite_eq_left hs]
          obtain ⟨j', hj', hi', _, _⟩ := sentAt_provenance uid hs
          have hjj : j' = j := hinj hj'
          subst j'
          rw [ite_eq_left hi']
        · rw [ite_eq_right hs]
          exact Nat.zero_le _
      rw [sum_ite_eq_one Finset.univ i₀ (Finset.mem_univ i₀)] at hle
      exact hle
    · rw [ite_eq_right hdvd]
      have hzero : ∑ i : Fin n, sentOfUid uid (uid j) r i = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        unfold sentOfUid
        by_cases hs : sentAt uid r i = some (uid j)
        · exfalso
          obtain ⟨_, _, _, hr, _⟩ := sentAt_provenance uid hs
          exact hdvd ⟨r / period (uid j) + 1, by rw [hr, Nat.mul_comm]⟩
        · rw [ite_eq_right hs]
      omega
  calc
    ∑ r ∈ Finset.range T, ∑ i : Fin n, sentOfUid uid (uid j) r i
        ≤ ∑ r ∈ Finset.range T, (if period (uid j) ∣ (r + 1) then 1 else 0) :=
      nat_sum_le_sum (Finset.range T) _ _ hround
    _ = T / period (uid j) := sum_range_dvd_succ (period (uid j)) T hp

/-- The minimum token performs exactly `n` sends (once per ring link) up to election. -/
theorem min_token_send_count {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j) :
    uidSendCount uid (n * period (uid iMin)) (uid iMin) = n := by
  unfold uidSendCount
  have hp : 0 < period (uid iMin) := period_pos (uid iMin)
  have hround : ∀ r ∈ Finset.range (n * period (uid iMin)),
      ∑ i : Fin n, sentOfUid uid (uid iMin) r i =
        if period (uid iMin) ∣ (r + 1) then 1 else 0 := by
    intro r hr
    have hrlt : r < n * period (uid iMin) := Finset.mem_range.mp hr
    by_cases hdvd : period (uid iMin) ∣ (r + 1)
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ q' => exact Nat.succ_pos q'
      have hq_le : q ≤ n := by
        have hmul : period (uid iMin) * q ≤ period (uid iMin) * n := by
          rw [Nat.mul_comm (period (uid iMin)) n]
          omega
        exact Nat.le_of_mul_le_mul_left hmul hp
      let k := q - 1
      have hk_lt : k < n := by omega
      have hkq : k + 1 = q := by omega
      have hr1 : r + 1 = (k + 1) * period (uid iMin) := by
        rw [hkq, Nat.mul_comm]
        exact hq
      have hr_eq : r = (k + 1) * period (uid iMin) - 1 := by omega
      have hdiv : r / period (uid iMin) = k := by
        have h1 : (k + 1) * period (uid iMin) = k * period (uid iMin) + period (uid iMin) := by
          rw [Nat.add_mul, Nat.one_mul]
        exact nat_div_eq_of_le_of_lt hp (by omega) (by omega)
      let i₀ : Fin n := advance iMin k
      have hsend₀ : sentAt uid r i₀ = some (uid iMin) := by
        rw [hr_eq]
        exact min_token_sent_at_hop hinj hmin hk_lt
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          sentOfUid uid (uid iMin) r i = if i = i₀ then 1 else 0 := by
        intro i _
        unfold sentOfUid
        by_cases hi : i = i₀
        · rw [hi, ite_eq_left hsend₀, ite_eq_left rfl]
        · have hns : sentAt uid r i ≠ some (uid iMin) := by
            intro hs
            obtain ⟨j, hj, hloc, _, _⟩ := sentAt_provenance uid hs
            have hji : j = iMin := hinj hj
            subst hji
            rw [hdiv] at hloc
            exact hi hloc
          rw [ite_eq_right hns, ite_eq_right hi]
      rw [Finset.sum_congr rfl hterm, sum_ite_eq_one Finset.univ i₀ (Finset.mem_univ i₀)]
    · rw [ite_eq_right hdvd]
      apply Finset.sum_eq_zero
      intro i _
      unfold sentOfUid
      by_cases hs : sentAt uid r i = some (uid iMin)
      · exfalso
        obtain ⟨_, _, _, htime, _⟩ := sentAt_provenance uid hs
        exact hdvd ⟨r / period (uid iMin) + 1, by rw [htime, Nat.mul_comm]⟩
      · rw [ite_eq_right hs]
  rw [Finset.sum_congr rfl hround, sum_range_dvd_succ (period (uid iMin)) (n * period (uid iMin)) hp,
      Nat.mul_div_cancel n hp]

/-- For every finite round prefix `T`, the total number of occupied slots is strictly less than `2 * n`. -/
theorem prefixMessageCount_lt_two_mul {n : Nat} [NeZero n]
    {uid : Fin n → Nat} (hinj : Function.Injective uid) (T : Nat) :
    prefixMessageCount uid T < 2 * n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨iMin, hmin⟩ := exists_min_owner uid
  let E := n * period (uid iMin)
  let d : Fin n → Nat := fun j => uid j - uid iMin
  have hT_le : prefixMessageCount uid T ≤ prefixMessageCount uid E :=
    prefixMessageCount_le_at_election hinj hmin T
  have hdecomp : prefixMessageCount uid E = ∑ j : Fin n, uidSendCount uid E (uid j) :=
    prefixMessageCount_eq_sum_uidSendCount hinj E
  have hper_uid :
      ∑ j : Fin n, uidSendCount uid E (uid j) ≤ ∑ j : Fin n, n / 2 ^ (d j) := by
    apply nat_sum_le_sum
    intro j _
    have h1 : uidSendCount uid E (uid j) ≤ E / period (uid j) :=
      uidSendCount_le_div hinj E j
    have h2 : E / period (uid j) = n / 2 ^ (d j) :=
      div_period_eq (hmin j)
    omega
  have hd_inj : Function.Injective d := by
    intro j₁ j₂ heq
    have h1 := hmin j₁
    have h2 := hmin j₂
    have : uid j₁ = uid j₂ := by
      dsimp [d] at heq
      omega
    exact hinj this
  let M : Nat := 1 + ∑ j : Fin n, d j
  have hd_mem : ∀ j ∈ (Finset.univ : Finset (Fin n)), d j ∈ Finset.range M := by
    intro j hj
    rw [Finset.mem_range]
    have hle : d j ≤ ∑ k : Fin n, d k := nat_le_sum hj
    omega
  have hgeom_inj :
      ∑ j : Fin n, n / 2 ^ (d j) ≤ ∑ k ∈ Finset.range M, n / 2 ^ k :=
    nat_sum_le_sum_of_inj_mapsTo Finset.univ (Finset.range M) d (fun k => n / 2 ^ k)
      hd_inj hd_mem
  have hgeom : ∑ k ∈ Finset.range M, n / 2 ^ k < 2 * n :=
    geometric_div_two_pow_lt hn M
  calc
    prefixMessageCount uid T
        ≤ prefixMessageCount uid E := hT_le
    _ = ∑ j : Fin n, uidSendCount uid E (uid j) := hdecomp
    _ ≤ ∑ j : Fin n, n / 2 ^ (d j) := hper_uid
    _ ≤ ∑ k ∈ Finset.range M, n / 2 ^ k := hgeom_inj
    _ < 2 * n := hgeom

/-- Equivalent `Finset.card` statement of the strict `< 2 * n` occupied-slot bound. -/
theorem card_occupiedSlots_lt_two_mul {n : Nat} [NeZero n]
    {uid : Fin n → Nat} (hinj : Function.Injective uid) (T : Nat) :
    (occupiedSlots uid T).card < 2 * n := by
  rw [card_occupiedSlots_eq_prefixMessageCount]
  exact prefixMessageCount_lt_two_mul hinj T

/-! ## 9. Bundled Specification Theorem -/

/--
Complete correctness and message-complexity theorem for simultaneous-start variable-speed
leader election on a unidirectional ring of size `n > 0` with distinct positive UIDs.
-/
theorem variable_speed_election_correct {n : Nat} [NeZero n] (inst : RingInstance n) :
    ∃ iMin : Fin n,
      (∀ j, inst.uid iMin ≤ inst.uid j) ∧
      (∀ j, (∀ k, inst.uid j ≤ inst.uid k) → j = iMin) ∧
      (∀ r i, sentAt inst.uid r i = some (inst.uid iMin) ↔
        ∃ k < n, r + 1 = (k + 1) * period (inst.uid iMin) ∧ i = advance iMin k) ∧
      (uidSendCount inst.uid (n * period (inst.uid iMin)) (inst.uid iMin) = n) ∧
      (∀ t i, (run inst.uid t i).elected = true ↔
        i = iMin ∧ n * period (inst.uid iMin) ≤ t) ∧
      (∀ r, n * period (inst.uid iMin) ≤ r → ∀ i, sentAt inst.uid r i = none) ∧
      (∀ j, uidSendCount inst.uid (n * period (inst.uid iMin)) (inst.uid j) ≤
        (n * period (inst.uid iMin)) / period (inst.uid j)) ∧
      (∀ T, prefixMessageCount inst.uid T < 2 * n) ∧
      (∀ T, (occupiedSlots inst.uid T).card < 2 * n) := by
  obtain ⟨iMin, hmin⟩ := exists_min_owner inst.uid
  refine ⟨iMin, hmin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact min_owner_unique inst.uid_inj hj hmin
  · intro r i
    exact min_token_sent_iff inst.uid_inj hmin r i
  · exact min_token_send_count inst.uid_inj hmin
  · intro t i
    exact elected_iff inst.uid_inj hmin t i
  · intro r hr i
    exact silent_from_election inst.uid_inj hmin r hr i
  · intro j
    exact uidSendCount_le_div inst.uid_inj (n * period (inst.uid iMin)) j
  · intro T
    exact prefixMessageCount_lt_two_mul inst.uid_inj T
  · intro T
    exact card_occupiedSlots_lt_two_mul inst.uid_inj T

end DistributedAlgorithms.VariableSpeedElection
