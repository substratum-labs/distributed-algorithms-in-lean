import DistributedAlgorithms.ConvergeApproxAgreementRanks
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-! # Local clocks and halt announcements

Lynch, *Distributed Algorithms* (1996), §7.2, Claims 7.18–7.19.
Boundary zero holds the inputs. A wire indexed by boundary t is transmitted
in round t+1. Each (round, recipient, sender) has one named slot. -/

namespace DistributedAlgorithms.ConvergeApproxAgreement

variable {n f : ℕ} {V : Type*}

inductive Wire (V : Type*) where
  | silent
  | malformed
  | estimate (value : V)
  | halt (value : V)
  deriving DecidableEq, Repr

/-- A valid halt tag latches its payload, even from a faulty sender. -/
def remember (saved : Option V) (w : Wire V) : Option V :=
  saved.or (match w with | .halt v => some v | _ => none)

/-- Previously latched payloads take precedence. Absent or malformed traffic
at an unlatched slot is replaced by the recipient's default. -/
def effective (saved : Option V) (w : Wire V) (fallback : V) : V :=
  saved.getD (match w with | .estimate v | .halt v => v | _ => fallback)

structure Execution (n f : ℕ) (V : Type*) [Zero V] [LT V] where
  input : Fin n → V
  bad : Finset (Fin n)
  faulty : ℕ → Fin n → Fin n → Wire V
  fallback : ℕ → Fin n → Fin n → V
  ε : V
  positive : 0 < ε
  size : 3 * f < n
  budget : bad.card ≤ f

variable [Field V] [LinearOrder V]
variable (e : Execution n f V)

def honest := (Finset.univ : Finset (Fin n)) \ e.bad

@[simp] theorem mem_honest {p : Fin n} : p ∈ honest e ↔ p ∉ e.bad := by simp [honest]

theorem honest_nonempty : (honest e).Nonempty := by
  apply Finset.card_pos.mp
  rw [honest, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have := e.budget
  have := e.size
  omega

def lower (x : Fin n → V) : V := (honest e).inf' (honest_nonempty e) x
def upper (x : Fin n → V) : V := (honest e).sup' (honest_nonempty e) x
def diameter (x : Fin n → V) : V := upper e x - lower e x

theorem honest_bounds (x : Fin n → V) {p : Fin n} (hp : p ∉ e.bad) :
    lower e x ≤ x p ∧ x p ≤ upper e x :=
  ⟨Finset.inf'_le _ ((mem_honest e).2 hp), Finset.le_sup' _ ((mem_honest e).2 hp)⟩

theorem lower_attained (x : Fin n → V) : ∃ p ∉ e.bad, lower e x = x p := by
  simpa only [mem_honest, lower] using Finset.exists_mem_eq_inf' (honest_nonempty e) x

theorem upper_attained (x : Fin n → V) : ∃ p ∉ e.bad, upper e x = x p := by
  simpa only [mem_honest, upper] using Finset.exists_mem_eq_sup' (honest_nonempty e) x

def firstWire (q p : Fin n) : Wire V :=
  if p ∈ e.bad then e.faulty 1 q p else .estimate (e.input p)

def firstSlots (q p : Fin n) : V := effective none (firstWire e q p) (e.fallback 1 q p)

theorem firstSlots_honest (q p : Fin n) (hp : p ∉ e.bad) : firstSlots e q p = e.input p := by
  simp [firstSlots, firstWire, hp, effective]

/-- The clock sees the width of all n effective slots in the first round. -/
def fullWidth (q : Fin n) : V :=
  let names := (Finset.univ : Finset (Fin n))
  have h : names.Nonempty := ⟨q, Finset.mem_univ _⟩
  names.sup' h (firstSlots e q) - names.inf' h (firstSlots e q)

variable [IsStrictOrderedRing V]

theorem firstSlots_sub_le (q i j : Fin n) :
    firstSlots e q i - firstSlots e q j ≤ fullWidth e q :=
  sub_le_sub (Finset.le_sup' _ (Finset.mem_univ i)) (Finset.inf'_le _ (Finset.mem_univ j))

theorem diameter_le_fullWidth (q : Fin n) : diameter e e.input ≤ fullWidth e q := by
  obtain ⟨a, ha, h₁⟩ := lower_attained e e.input
  obtain ⟨b, hb, h₂⟩ := upper_attained e e.input
  simpa only [diameter, h₁, h₂, firstSlots_honest e q a ha, firstSlots_honest e q b hb]
    using firstSlots_sub_le e q b a

variable [Archimedean V]

theorem clock_exists (q : Fin n) (hf : 0 < f) :
    ∃ r : ℕ, 1 ≤ r ∧ fullWidth e q ≤ e.ε * (count n f : V)^r := by
  have hc : (1 : V) < count n f := by exact_mod_cast two_le_count e.size hf
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (fullWidth e q / e.ε) hc
  refine ⟨k+1, by omega, ?_⟩
  have h := (div_lt_iff₀ e.positive).mp hk
  rw [mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hc.le (Nat.le_succ k)) e.positive.le)

/-- Least sufficient positive round; the no-fault common-mean case takes one. -/
def deadline (q : Fin n) : ℕ :=
  if hf : 0 < f then Nat.find (clock_exists e q hf) else 1

theorem deadline_pos (q : Fin n) : 0 < deadline e q := by
  unfold deadline
  split
  next hf => exact (Nat.find_spec (clock_exists e q hf)).1
  next => decide

theorem deadline_width (q : Fin n) (hf : 0 < f) :
    fullWidth e q ≤ e.ε * (count n f : V)^(deadline e q) := by
  simpa [deadline, hf] using (Nat.find_spec (clock_exists e q hf)).2

theorem deadline_le (q : Fin n) (hf : 0 < f) {r : ℕ} (hr : 1 ≤ r)
    (fits : fullWidth e q ≤ e.ε * (count n f : V)^r) : deadline e q ≤ r := by
  simpa [deadline, hf] using Nat.find_min' (clock_exists e q hf) ⟨hr, fits⟩

/-- Network observations at a boundary. The memory table records the first
halt tag on each recipient/sender link, including deliveries to recipients
that have already halted. `localState` projects the honest process state. -/
structure State (n : ℕ) (V : Type*) where
  value : Fin n → V
  memory : Fin n → Fin n → Option V

def initial : State n V := ⟨e.input, fun _ _ => none⟩

/-- Honest estimates are broadcast, including to self. Precisely the send
following a local decision has a halt tag. Later sends are silent. -/
def transmit (t : ℕ) (s : State n V) (q p : Fin n) : Wire V :=
  if t = 0 then firstWire e q p
  else if p ∈ e.bad then e.faulty (t+1) q p
  else if t < deadline e p then .estimate (s.value p)
  else if t = deadline e p then .halt (s.value p)
  else .silent

/-- Effective value in the total network history. At a halted recipient it
is available for trace analysis only. -/
def slots (t : ℕ) (s : State n V) (q p : Fin n) : V :=
  effective (s.memory q p) (transmit e t s q p) (e.fallback (t+1) q p)

def advance (t : ℕ) (s : State n V) : State n V where
  value q := if t < deadline e q then update (slots e t s q) e.size else s.value q
  memory q p := remember (s.memory q p) (transmit e t s q p)

def run : ℕ → State n V
  | 0 => initial e
  | t+1 => advance e t (run t)

/-- The unconditional input broadcast at boundary zero agrees with the
active-send rule, since the first possible deadline is one. -/
theorem transmit_run (t : ℕ) (q p : Fin n) :
    transmit e t (run e t) q p =
      if p ∈ e.bad then e.faulty (t+1) q p
      else if t < deadline e p then .estimate ((run e t).value p)
      else if t = deadline e p then .halt ((run e t).value p) else .silent := by
  cases t with
  | zero => simp [transmit, firstWire, run, initial, deadline_pos]
  | succ t => simp [transmit]

theorem slots_zero (q : Fin n) : slots e 0 (run e 0) q = firstSlots e q := by
  funext p
  simp [slots, run, initial, firstSlots, transmit]

theorem value_succ (t : ℕ) (q : Fin n) : (run e (t+1)).value q =
    if t < deadline e q then update (slots e t (run e t) q) e.size else (run e t).value q := rfl

/-- In the network history the link is empty before the announcement and
holds the honest sender's frozen estimate afterwards. -/
theorem honest_memory (t : ℕ) (q p : Fin n) (hp : p ∉ e.bad) :
    (run e t).memory q p = if deadline e p < t then some ((run e t).value p) else none := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    change remember ((run e t).memory q p) (transmit e t (run e t) q p) = _
    rw [ih, value_succ, transmit_run]
    rcases lt_trichotomy t (deadline e p) with h | h | h
    · simp [hp, h, h.not_gt, remember, show ¬ deadline e p < t+1 by omega]
    · simp [hp, h, remember]
    · simp [hp, h, h.not_gt, h.ne', remember, show deadline e p < t+1 by omega]

/-- Every honest effective entry equals the previous boundary's local value,
including in the tag round and every silent round that follows. -/
theorem honest_slot (t : ℕ) (q p : Fin n) (hp : p ∉ e.bad) :
    slots e t (run e t) q p = (run e t).value p := by
  rw [slots, honest_memory e t q p hp, transmit_run]
  rcases lt_trichotomy t (deadline e p) with h | h | h
  · simp [hp, h, h.not_gt, effective]
  · simp [hp, h, effective]
  · simp [h, effective]

/-- Once a slot has latched, neither silence nor a conflicting later wire
can change its memory or effective value, regardless of the sender's status. -/
theorem retained_slot {r t : ℕ} (ht : r ≤ t) (q p : Fin n) {v : V}
    (latched : (run e r).memory q p = some v) :
    (run e t).memory q p = some v ∧ slots e t (run e t) q p = v := by
  have mem : (run e t).memory q p = some v := by
    induction t, ht using Nat.le_induction with
    | base => exact latched
    | succ t _ ih =>
      change remember ((run e t).memory q p) _ = some v
      simp [ih, remember]
  exact ⟨mem, by simp [slots, mem, effective]⟩

theorem accept_halt {t : ℕ} (q p : Fin n) {v : V} (fresh : (run e t).memory q p = none)
    (tag : transmit e t (run e t) q p = .halt v) :
    slots e t (run e t) q p = v ∧ (run e (t+1)).memory q p = some v := by
  constructor
  · simp [slots, fresh, tag, effective]
  · change remember ((run e t).memory q p) _ = some v
    simp [remember, fresh, tag]

/-- At any boundary where an observer has decided, its observation is its
current (frozen) estimate. -/
def observe (t : ℕ) (q : Fin n) : Option V :=
  if deadline e q ≤ t then some ((run e t).value q) else none

theorem value_frozen (q : Fin n) {t : ℕ} (ht : deadline e q ≤ t) :
    (run e t).value q = (run e (deadline e q)).value q := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simpa only [value_succ, ite_eq_right (Nat.not_lt.mpr ht)] using ih

theorem decision_at_deadline (q : Fin n) :
    (∀ t < deadline e q, observe e t q = none) ∧
      ∀ t ≥ deadline e q, observe e t q = some ((run e (deadline e q)).value q) := by
  exact ⟨fun t ht => by simp [observe, ht.not_ge],
    fun t ht => by simp [observe, ht, value_frozen e q ht]⟩

/-- Honest process state at a round boundary. -/
structure LocalState (n : ℕ) (V : Type*) where
  estimate : V
  saved : Fin n → Option V
  halted : Bool

/-- An honest process decides at boundary d. It sends its tag and finishes
its last receive step in round d+1. Its saved row ends at that boundary. -/
def localState (t : ℕ) (q : Fin n) : LocalState n V :=
  let s := run e (min t (deadline e q + 1))
  ⟨s.value q, s.memory q, decide (deadline e q < t)⟩

/-- Every active step, including the tag round, reads the actual incoming
wires against the process's own saved row. The tag round keeps the decision. -/
theorem localState_active_step (q : Fin n) {t : ℕ} (active : t ≤ deadline e q) :
    let s := localState e t q
    let inbox := transmit e t (run e t) q
    s.halted = false ∧ localState e (t+1) q =
      ⟨if t < deadline e q then
         update (fun p => effective (s.saved p) (inbox p) (e.fallback (t+1) q p)) e.size
       else s.estimate,
       fun p => remember (s.saved p) (inbox p), decide (t = deadline e q)⟩ := by
  have tag : deadline e q < t+1 ↔ t = deadline e q := by omega
  simp [localState, min_eq_left (Nat.le_succ_of_le active), min_eq_left (Nat.succ_le_succ active),
    active.not_gt, tag, run, advance]
  rfl

theorem localState_after_tag (q : Fin n) {t : ℕ} (afterTag : deadline e q < t) :
    localState e t q = localState e (deadline e q + 1) q ∧ (localState e t q).halted = true := by
  simp [localState, min_eq_right (show deadline e q + 1 ≤ t from afterTag), afterTag]

/-- Every recipient is offered the local decision in the tag round and
silence in all subsequent rounds. -/
theorem transmit_tag_then_silent (p : Fin n) (hp : p ∉ e.bad) :
    (∀ q, transmit e (deadline e p) (run e (deadline e p)) q p =
      .halt ((localState e (deadline e p) p).estimate)) ∧
    ∀ t, deadline e p < t → ∀ q, transmit e t (run e t) q p = .silent := by
  constructor
  · intro q
    simp [transmit_run, hp, localState]
  · intro t ht q
    simp [transmit_run, hp, ht.not_gt, ht.ne']

end DistributedAlgorithms.ConvergeApproxAgreement
