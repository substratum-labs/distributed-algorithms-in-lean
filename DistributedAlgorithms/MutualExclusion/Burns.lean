-- Burns.lean
import DistributedAlgorithms.MutualExclusion.Model
import DistributedAlgorithms.IOA.Invariants
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-! Lynch, *Distributed Algorithms* (1996), §10.6, pp. 294–296, Theorem 10.23
(and Jensen–Lynch, TACAS 1998, §5): Burns's `n`-register mutual exclusion algorithm.

Scan convention:
- Lower scans (`scanLow1`, `scanLow2`) traverse `0, 1, ..., i - 1` in strictly
  increasing index order via an explicit cursor `k : Fin n` with `k.val < i.val`.
- Upper scans (`scanHigh`) traverse `i + 1, ..., n - 1` in strictly increasing
  index order via an explicit cursor `k : Fin n` with `i.val < k.val`.
- Empty lower scans (`i.val = 0`) and empty upper scans (`i.val + 1 = n`),
  including the singleton `n = 1`, are bypassed directly into the next phase.
- A failed read in `scanLow2` transitions to `.setFalse true`, retaining `flag = true`
  until the subsequent atomic `.writeFalse` step clears it; a failed read in
  `scanHigh` restarts only the upper scan at `beginHigh i`, retaining `flag = true`. -/

namespace DistributedAlgorithms.MutualExclusion.Burns

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-! ### Control States and Scan Transitions -/

inductive PC (n : Nat) where
  | rem
  | setFalse (pub : Bool)
  | scanLow1 (k : Fin n)
  | setTrue
  | scanLow2 (k : Fin n)
  | scanHigh (k : Fin n)
  | grant
  | critical
  | reset
  | done
  deriving DecidableEq

def PC.region : PC n → Region
  | .rem => .remainder
  | .critical => .critical
  | .reset | .done => .exit
  | _ => .trying

def PC.flag : PC n → Bool
  | .rem | .scanLow1 _ | .setTrue | .done => false
  | .setFalse pub => pub
  | .scanLow2 _ | .scanHigh _ | .grant | .critical | .reset => true

def PC.inUpper : PC n → Bool
  | .scanHigh _ | .grant => true
  | _ => false

def CursorValid (i : Fin n) : PC n → Prop
  | .scanLow1 k => k.val < i.val
  | .scanLow2 k => k.val < i.val
  | .scanHigh k => i.val < k.val
  | _ => True

/-- Peers whose low flag (`false`) process `i` has certified since its latest
flag publication (`writeTrue`) along its current uninterrupted scan route. -/
def PC.checked (i : Fin n) : PC n → Fin n → Prop
  | .scanLow2 k, j => j.val < k.val
  | .scanHigh k, j => j.val < k.val ∧ j ≠ i
  | .grant, j | .critical, j | .reset, j => j ≠ i
  | _, _ => False

def beginLow1 (i : Fin n) : PC n :=
  if h : 0 < i.val then .scanLow1 ⟨0, Nat.lt_trans h i.isLt⟩ else .setTrue

def nextLow1 (i k : Fin n) : PC n :=
  if h : k.val + 1 < i.val then .scanLow1 ⟨k.val + 1, Nat.lt_trans h i.isLt⟩ else .setTrue

def beginHigh (i : Fin n) : PC n :=
  if h : i.val + 1 < n then .scanHigh ⟨i.val + 1, h⟩ else .grant

def beginLow2 (i : Fin n) : PC n :=
  if h : 0 < i.val then .scanLow2 ⟨0, Nat.lt_trans h i.isLt⟩ else beginHigh i

def nextLow2 (i k : Fin n) : PC n :=
  if h : k.val + 1 < i.val then .scanLow2 ⟨k.val + 1, Nat.lt_trans h i.isLt⟩ else beginHigh i

def nextHigh (k : Fin n) : PC n :=
  if h : k.val + 1 < n then .scanHigh ⟨k.val + 1, h⟩ else .grant

@[simp] theorem beginLow1_region (i : Fin n) : (beginLow1 i).region = .trying := by
  unfold beginLow1; split <;> rfl

@[simp] theorem nextLow1_region (i k : Fin n) : (nextLow1 i k).region = .trying := by
  unfold nextLow1; split <;> rfl

@[simp] theorem beginHigh_region (i : Fin n) : (beginHigh i).region = .trying := by
  unfold beginHigh; split <;> rfl

@[simp] theorem nextHigh_region (k : Fin n) : (nextHigh k).region = .trying := by
  unfold nextHigh; split <;> rfl

@[simp] theorem beginLow2_region (i : Fin n) : (beginLow2 i).region = .trying := by
  unfold beginLow2; split <;> first | rfl | simp

@[simp] theorem nextLow2_region (i k : Fin n) : (nextLow2 i k).region = .trying := by
  unfold nextLow2; split <;> first | rfl | simp

@[simp] theorem beginLow1_flag (i : Fin n) : (beginLow1 i).flag = false := by
  unfold beginLow1; split <;> rfl

@[simp] theorem nextLow1_flag (i k : Fin n) : (nextLow1 i k).flag = false := by
  unfold nextLow1; split <;> rfl

@[simp] theorem beginHigh_flag (i : Fin n) : (beginHigh i).flag = true := by
  unfold beginHigh; split <;> rfl

@[simp] theorem nextHigh_flag (k : Fin n) : (nextHigh k).flag = true := by
  unfold nextHigh; split <;> rfl

@[simp] theorem beginLow2_flag (i : Fin n) : (beginLow2 i).flag = true := by
  unfold beginLow2; split <;> first | rfl | simp

@[simp] theorem nextLow2_flag (i k : Fin n) : (nextLow2 i k).flag = true := by
  unfold nextLow2; split <;> first | rfl | simp

@[simp] theorem beginHigh_inUpper (i : Fin n) : (beginHigh i).inUpper = true := by
  unfold beginHigh; split <;> rfl

@[simp] theorem nextHigh_inUpper (k : Fin n) : (nextHigh k).inUpper = true := by
  unfold nextHigh; split <;> rfl

theorem beginLow1_valid (i : Fin n) : CursorValid i (beginLow1 i) := by
  unfold beginLow1; split
  · rename_i h; exact h
  · trivial

theorem nextLow1_valid (i k : Fin n) : CursorValid i (nextLow1 i k) := by
  unfold nextLow1; split
  · rename_i h; exact h
  · trivial

theorem beginHigh_valid (i : Fin n) : CursorValid i (beginHigh i) := by
  unfold beginHigh; split
  · change i.val < i.val + 1; omega
  · trivial

theorem nextHigh_valid {i k : Fin n} (gt : i.val < k.val) : CursorValid i (nextHigh k) := by
  unfold nextHigh; split
  · change i.val < k.val + 1; omega
  · trivial

theorem beginLow2_valid (i : Fin n) : CursorValid i (beginLow2 i) := by
  unfold beginLow2; split
  · rename_i h; exact h
  · exact beginHigh_valid i

theorem nextLow2_valid (i k : Fin n) : CursorValid i (nextLow2 i k) := by
  unfold nextLow2; split
  · rename_i h; exact h
  · exact beginHigh_valid i

theorem checked_flag {i j : Fin n} {p : PC n} (h : p.checked i j) : p.flag = true := by
  cases p <;> simp_all [PC.checked, PC.flag]

theorem flag_of_inUpper {p : PC n} (h : p.inUpper = true) : p.flag = true := by
  cases p <;> simp_all [PC.inUpper, PC.flag]

theorem active_of_inUpper {p : PC n} (h : p.inUpper = true) : Active p.region := by
  cases p <;> simp_all [PC.inUpper, PC.region, Active]

theorem not_checked_beginLow1 (i j : Fin n) : ¬ (beginLow1 i).checked i j := by
  unfold beginLow1; split <;> simp [PC.checked]

theorem not_checked_nextLow1 (i k j : Fin n) : ¬ (nextLow1 i k).checked i j := by
  unfold nextLow1; split <;> simp [PC.checked]

theorem checked_beginHigh_iff {i j : Fin n} :
    (beginHigh i).checked i j ↔ j.val < i.val := by
  unfold beginHigh
  split
  · constructor
    · rintro ⟨hlt, hne⟩
      change j.val < i.val + 1 at hlt
      have hv : j.val ≠ i.val := fun eq => hne (Fin.ext eq)
      omega
    · intro hlt
      exact ⟨by change j.val < i.val + 1; omega, fun eq => by subst eq; omega⟩
  · rename_i hge
    constructor
    · intro hne
      have hi := i.isLt
      have hj := j.isLt
      have hv : j.val ≠ i.val := fun eq => hne (Fin.ext eq)
      omega
    · intro hlt eq
      subst eq; omega

theorem not_checked_beginLow2 (i j : Fin n) : ¬ (beginLow2 i).checked i j := by
  unfold beginLow2
  split
  · simp [PC.checked]
  · rename_i h
    rw [checked_beginHigh_iff]
    omega

theorem checked_nextLow2_imp {i k j : Fin n} (lt : k.val < i.val)
    (h : (nextLow2 i k).checked i j) : j.val < k.val ∨ j = k := by
  unfold nextLow2 at h
  split at h
  · change j.val < k.val + 1 at h
    by_cases eq : j.val = k.val
    · exact .inr (Fin.ext eq)
    · exact .inl (by omega)
  · rename_i hge
    rw [checked_beginHigh_iff] at h
    by_cases eq : j.val = k.val
    · exact .inr (Fin.ext eq)
    · exact .inl (by omega)

theorem checked_nextHigh_imp {i k j : Fin n}
    (h : (nextHigh k).checked i j) : (j.val < k.val ∧ j ≠ i) ∨ j = k := by
  unfold nextHigh at h
  split at h
  · rcases h with ⟨hlt, hne⟩
    change j.val < k.val + 1 at hlt
    by_cases eq : j.val = k.val
    · exact .inr (Fin.ext eq)
    · exact .inl ⟨by omega, hne⟩
  · rename_i hge
    have hk := k.isLt
    have hj := j.isLt
    by_cases eq : j.val = k.val
    · exact .inr (Fin.ext eq)
    · exact .inl ⟨by omega, h⟩

private theorem rem_of_region_remainder {p : PC n} (h : p.region = .remainder) : p = .rem := by
  cases p <;> simp_all [PC.region]

private theorem critical_of_region_critical {p : PC n} (h : p.region = .critical) : p = .critical := by
  cases p <;> simp_all [PC.region]

/-! ### Chapter 9 Shared-Memory Signature, Dependent Accesses, and Rules -/

/-- Dependent register accesses: writes address only `i`'s own flag;
reads address only strictly lower or strictly higher peer flags. -/
inductive Access (i : Fin n) : Fin n → Type where
  | writeFalse : Access i i
  | writeTrue : Access i i
  | reset : Access i i
  | readLow1 (j : Fin n) (lt : j.val < i.val) : Access i j
  | readLow2 (j : Fin n) (lt : j.val < i.val) : Access i j
  | readHigh (j : Fin n) (gt : i.val < j.val) : Access i j

def Access.writes {i j : Fin n} : Access i j → Bool
  | .writeFalse | .writeTrue | .reset => true
  | .readLow1 .. | .readLow2 .. | .readHigh .. => false

def Access.ready {i j : Fin n} : Access i j → PC n → Prop
  | .writeFalse, p => ∃ pub, p = .setFalse pub
  | .writeTrue, p => p = .setTrue
  | .reset, p => p = .reset
  | .readLow1 k _, p => p = .scanLow1 k
  | .readLow2 k _, p => p = .scanLow2 k
  | .readHigh k _, p => p = .scanHigh k

def Access.result {i j : Fin n} : Access i j → PC n → Bool → PC n × Bool
  | .writeFalse, _, _ => (beginLow1 i, false)
  | .writeTrue, _, _ => (beginLow2 i, true)
  | .reset, _, _ => (.done, false)
  | .readLow1 k _, _, v => (if v then .setFalse false else nextLow1 i k, v)
  | .readLow2 k _, _, v => (if v then .setFalse true else nextLow2 i k, v)
  | .readHigh k _, _, v => (if v then beginHigh i else nextHigh k, v)

abbrev signature (n : Nat) : Signature n where
  Var := Fin n
  Value _ := Bool
  Proc _ := PC n
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def portRule {i : Fin n} {d : Direction} :
    (ports (signature n)).Port i d → PC n → PC n → Prop :=
  match d with
  | .input => fun b _ q => q = match b with | .tryEntry => .setFalse false | .release => .reset
  | .output => fun b p q => match b with
    | .grant => p = .grant ∧ q = .critical
    | .done => p = .done ∧ q = .rem

def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = false
  userStart _ u := u = .remainder
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨false, rfl⟩
  userInit _ := ⟨.remainder, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q, w) = a.result p v
  accessTotal _ _ _ _ := ⟨_, _, rfl⟩
  userPort := fun {_ d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩

/-- Underlying Chapter 9 `Rules` input-enabledness for every process and PC state. -/
theorem machine_input_enabled (i : Fin n) (b : Request) (p : PC n) :
    ∃ q, (machine n).port (i := i) (d := .input) b p q :=
  (machine n).procInput b p

/-- Single-writer permission: process `i` has a write access to flag `j` iff `i = j`. -/
theorem flag_write_iff (i j : Fin n) :
    (∃ a : Access i j, a.writes = true) ↔ i = j := by
  constructor
  · rintro ⟨a, hw⟩
    cases a <;> first | rfl | contradiction
  · rintro rfl
    exact ⟨.writeFalse, rfl⟩

/-- Peer-only read permission: process `i` has a read access to flag `j` iff `j ≠ i`. -/
theorem flag_read_iff (i j : Fin n) :
    (∃ a : Access i j, a.writes = false) ↔ j ≠ i := by
  constructor
  · rintro ⟨a, hw⟩
    cases a with
    | writeFalse | writeTrue | reset => contradiction
    | readLow1 _ lt => intro eq; subst eq; omega
    | readLow2 _ lt => intro eq; subst eq; omega
    | readHigh _ gt => intro eq; subst eq; omega
  · intro ne
    by_cases hlt : j.val < i.val
    · exact ⟨.readLow1 j hlt, rfl⟩
    · by_cases hgt : i.val < j.val
      · exact ⟨.readHigh j hgt, rfl⟩
      · exact (ne (Fin.ext (by omega))).elim

variable {U : Collection (signature n)}

abbrev ClosedRun (U : Collection (signature n)) :=
  Path (Config U) (MutualExclusion.Label (signature n))

abbrev localPC (s : Config U) (i : Fin n) : PC n := s.1.proc i
abbrev flagAt (s : Config U) (i : Fin n) : Bool := s.1.heap i

/-- Exact precondition, outcome, and frame view of every closed register access step. -/
theorem access_step_iff {s t : Config U} {i x} (a : Access i x) :
    (closed (machine n) U).step s ⟨i, .access x a⟩ t ↔
    (a.ready (localPC s i) ∧ (localPC t i, flagAt t x) = a.result (localPC s i) (flagAt s x) ∧
      ∀ y, y ≠ x → flagAt t y = flagAt s y) ∧
    (∀ j, j ≠ i → localPC t j = localPC s j) ∧
    t.2 i = s.2 i ∧ ∀ j, j ≠ i → t.2 j = s.2 j :=
  ⟨fun st => ⟨st.1.1, st.1.2, st.2⟩, fun st => ⟨⟨st.1, st.2.1⟩, st.2.2⟩⟩

/-- Every read access leaves the entire shared flag array unchanged. -/
theorem read_preserves_heap {s t : Config U} {i x} (a : Access i x) (read : a.writes = false)
    (step : (closed (machine n) U).step s ⟨i, .access x a⟩ t) : t.1.heap = s.1.heap := by
  obtain ⟨⟨_, out, frame⟩, _⟩ := (access_step_iff a).mp step
  funext y
  by_cases eq : y = x
  · subst eq
    have val := congrArg Prod.snd out
    cases a with
    | readLow1 _ _ | readLow2 _ _ | readHigh _ _ => exact val
    | writeFalse | writeTrue | reset => contradiction
  · exact frame y eq

private theorem user_step_sys {s t : Config U} {i a}
    (st : (closed (machine n) U).step s ⟨i, .user a⟩ t) :
    (∀ j, localPC t j = localPC s j) ∧ t.1.heap = s.1.heap := by
  refine ⟨fun j => ?_, st.1.1.2⟩
  by_cases eq : j = i
  · subst j
    exact st.1.1.1
  · exact st.1.2 j eq

/-- Frame rule for non-acting processes across every closed transition:
neither their local PC, nor their shared flag, nor their user state changes. -/
theorem step_frame_other {s t : Config U} {i j op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (ne : j ≠ i) :
    localPC t j = localPC s j ∧ flagAt t j = flagAt s j ∧ t.2 j = s.2 j := by
  cases op with
  | user _ =>
    have ⟨hpc, hheap⟩ := user_step_sys st
    exact ⟨hpc j, congrFun hheap j, st.2.2 j ne⟩
  | internal a => exact nomatch a
  | port d b =>
    exact ⟨st.1.2 j ne, congrFun st.1.1.2 j, st.2.2 j ne⟩
  | access x a =>
    obtain ⟨⟨_, out, frame⟩, hpc, _, hu⟩ := (access_step_iff a).mp st
    refine ⟨hpc j ne, ?_, hu j ne⟩
    by_cases h : j = x
    · subst h
      cases a with
      | writeFalse | writeTrue | reset => exact (ne rfl).elim
      | readLow1 _ _ | readLow2 _ _ | readHigh _ _ => exact congrArg Prod.snd out
    · exact frame j h

/-- Single-writer runtime consequence: no action of process `i` modifies any flag `j ≠ i`. -/
theorem step_preserves_other_flags {s t : Config U} {i j op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (ne : j ≠ i) :
    flagAt t j = flagAt s j :=
  (step_frame_other st ne).2.1

/-! ### Reachable Invariant, Alignment, and Cyclic Discipline -/

structure Inv (s : Config U) : Prop where
  regionSync : ∀ i, regionAt U s i = (localPC s i).region
  flagSync : ∀ i, flagAt s i = (localPC s i).flag
  cursorValid : ∀ i, CursorValid i (localPC s i)
  pair : ∀ i j, i ≠ j → ¬ ((localPC s i).checked i j ∧ (localPC s j).checked j i)

private theorem initial_proc_var {s : Config U} (h : (closed (machine n) U).initial s) :
    (∀ i, localPC s i = .rem) ∧ (∀ i, flagAt s i = false) ∧ (∀ i, U.start (s.2 i)) := by
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem inv_init {s : Config U} (h : (closed (machine n) U).initial s) : Inv s := by
  obtain ⟨hp, hf, hu⟩ := initial_proc_var h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j _ => ?_⟩
  · rw [regionAt, U.remainder (hu i), hp i]; rfl
  · rw [hf i, hp i]; rfl
  · rw [hp i]; trivial
  · rw [hp i]; simp [PC.checked]

private theorem pair_of_one {s t : Config U} {act : Fin n}
    (inv : Inv s) (frame : ∀ j, j ≠ act → localPC t j = localPC s j)
    (one : ∀ j, j ≠ act → ¬ ((localPC t act).checked act j ∧ (localPC s j).checked j act)) :
    ∀ i j, i ≠ j → ¬ ((localPC t i).checked i j ∧ (localPC t j).checked j i) := by
  intro i j ne ⟨hi, hj⟩
  by_cases hia : i = act
  · subst hia
    rw [frame j ne.symm] at hj
    exact one j ne.symm ⟨hi, hj⟩
  · by_cases hja : j = act
    · subst hja
      rw [frame i hia] at hi
      exact one i hia ⟨hj, hi⟩
    · rw [frame i hia] at hi
      rw [frame j hja] at hj
      exact inv.pair i j ne ⟨hi, hj⟩

theorem inv_step {s t : Config U} (inv : Inv s) {a}
    (st : (closed (machine n) U).step s a t) : Inv t := by
  rcases a with ⟨i, op⟩
  have other (j : Fin n) (ne : j ≠ i) := step_frame_other st ne
  have mkInv (hr : regionAt U t i = (localPC t i).region)
      (hf : flagAt t i = (localPC t i).flag)
      (hc : CursorValid i (localPC t i))
      (hp : ∀ j, j ≠ i → ¬ ((localPC t i).checked i j ∧ (localPC s j).checked j i)) :
      Inv t := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, pair_of_one inv (fun j ne => (other j ne).1) hp⟩
    · by_cases eq : j = i
      · subst eq; exact hr
      · obtain ⟨hpc, _, hu⟩ := other j eq
        rw [regionAt, hu, hpc]; exact inv.regionSync j
    · by_cases eq : j = i
      · subst eq; exact hf
      · obtain ⟨hpc, hfl, _⟩ := other j eq
        rw [hfl, hpc]; exact inv.flagSync j
    · by_cases eq : j = i
      · subst eq; exact hc
      · rw [(other j eq).1]; exact inv.cursorValid j
  cases op with
  | user _ =>
    have ⟨hpc, hheap⟩ := user_step_sys st
    refine mkInv ?_ ?_ ?_ ?_
    · rw [regionAt, U.silent st.2.1, hpc i]; exact inv.regionSync i
    · rw [flagAt, hheap, hpc i]; exact inv.flagSync i
    · rw [hpc i]; exact inv.cursorValid i
    · intro j ne; rw [hpc i]; exact inv.pair i j ne.symm
  | internal a => exact nomatch a
  | port d b =>
    cases d with
    | input =>
      have hheap : t.1.heap = s.1.heap := st.1.1.2
      have hsend := U.sends st.2.1
      cases b with
      | tryEntry =>
        have hpc : localPC t i = PC.setFalse false := st.1.1.1
        have hrem : localPC s i = .rem :=
          rem_of_region_remainder ((inv.regionSync i).symm.trans hsend.1)
        refine mkInv ?_ ?_ ?_ ?_
        · rw [hpc]; exact hsend.2
        · rw [flagAt, hheap, hpc]; change flagAt s i = false
          rw [inv.flagSync i, hrem]; rfl
        · rw [hpc]; trivial
        · intro j _ ⟨h1, _⟩; rw [hpc] at h1; exact h1
      | release =>
        have hpc : localPC t i = PC.reset := st.1.1.1
        have hcrit : localPC s i = .critical :=
          critical_of_region_critical ((inv.regionSync i).symm.trans hsend.1)
        refine mkInv ?_ ?_ ?_ ?_
        · rw [hpc]; exact hsend.2
        · rw [flagAt, hheap, hpc]; change flagAt s i = true
          rw [inv.flagSync i, hcrit]; rfl
        · rw [hpc]; trivial
        · intro j ne ⟨h1, h2⟩
          apply inv.pair i j ne.symm
          rw [hcrit]
          exact ⟨ne, h2⟩
    | output =>
      have hheap : t.1.heap = s.1.heap := st.1.1.2
      have hrec := U.receives st.2.1
      cases b with
      | grant =>
        obtain ⟨hp, hq⟩ := st.1.1.1
        change localPC s i = _ at hp
        change localPC t i = _ at hq
        refine mkInv ?_ ?_ ?_ ?_
        · rw [hq]; exact hrec
        · rw [flagAt, hheap, hq]; change flagAt s i = true
          rw [inv.flagSync i, hp]; rfl
        · rw [hq]; trivial
        · intro j ne ⟨h1, h2⟩
          apply inv.pair i j ne.symm
          rw [hp]
          exact ⟨ne, h2⟩
      | done =>
        obtain ⟨hp, hq⟩ := st.1.1.1
        change localPC s i = _ at hp
        change localPC t i = _ at hq
        refine mkInv ?_ ?_ ?_ ?_
        · rw [hq]; exact hrec
        · rw [flagAt, hheap, hq]; change flagAt s i = false
          rw [inv.flagSync i, hp]; rfl
        · rw [hq]; trivial
        · intro j _ ⟨h1, _⟩; rw [hq] at h1; exact h1
  | access x a =>
    obtain ⟨⟨hready, out, frame⟩, _, hu, _⟩ := (access_step_iff a).mp st
    have hreg : regionAt U t i = regionAt U s i := by rw [regionAt, hu]; rfl
    cases a with
    | writeFalse =>
      obtain ⟨pub, hp⟩ := hready
      have hpc : localPC t i = beginLow1 i := congrArg Prod.fst out
      have hfl : flagAt t i = false := congrArg Prod.snd out
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hp, hpc, beginLow1_region]; rfl
      · rw [hfl, hpc, beginLow1_flag]
      · rw [hpc]; exact beginLow1_valid i
      · intro j _ ⟨h1, _⟩; rw [hpc] at h1; exact not_checked_beginLow1 i j h1
    | writeTrue =>
      have hpc : localPC t i = beginLow2 i := congrArg Prod.fst out
      have hfl : flagAt t i = true := congrArg Prod.snd out
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hready, hpc, beginLow2_region]; rfl
      · rw [hfl, hpc, beginLow2_flag]
      · rw [hpc]; exact beginLow2_valid i
      · intro j _ ⟨h1, _⟩; rw [hpc] at h1; exact not_checked_beginLow2 i j h1
    | reset =>
      have hpc : localPC t i = .done := congrArg Prod.fst out
      have hfl : flagAt t i = false := congrArg Prod.snd out
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hready, hpc]; rfl
      · rw [hfl, hpc]; rfl
      · rw [hpc]; trivial
      · intro j _ ⟨h1, _⟩; rw [hpc] at h1; exact h1
    | readLow1 _ lt =>
      have hpc : localPC t i = if flagAt s x then .setFalse false else nextLow1 i x :=
        congrArg Prod.fst out
      have hneik : i ≠ x := fun eq => by subst eq; omega
      have hfl : flagAt t i = false := by
        rw [frame i hneik, inv.flagSync i, hready]; rfl
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hready, hpc]
        cases flagAt s x
        · exact (nextLow1_region i x).symm
        · rfl
      · rw [hfl, hpc]
        cases flagAt s x
        · exact (nextLow1_flag i x).symm
        · rfl
      · rw [hpc]
        cases flagAt s x
        · simpa using nextLow1_valid i x
        · simp [CursorValid]
      · intro j _ ⟨h1, _⟩
        rw [hpc] at h1
        cases hfk : flagAt s x with
        | true => simp only [hfk, ↓reduceIte] at h1; exact h1
        | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h1; exact not_checked_nextLow1 i x j h1
    | readLow2 x lt =>
      have hpc : localPC t i = if flagAt s x then .setFalse true else nextLow2 i x :=
        congrArg Prod.fst out
      have hneik : i ≠ x := fun eq => by subst eq; omega
      have hfl : flagAt t i = true := by
        rw [frame i hneik, inv.flagSync i, hready]; rfl
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hready, hpc]
        cases flagAt s x
        · exact (nextLow2_region i x).symm
        · rfl
      · rw [hfl, hpc]
        cases flagAt s x
        · exact (nextLow2_flag i x).symm
        · rfl
      · rw [hpc]
        cases flagAt s x
        · simpa using nextLow2_valid i x
        · simp [CursorValid]
      · intro j ne ⟨h1, h2⟩
        rw [hpc] at h1
        cases hfk : flagAt s x with
        | true => simp only [hfk, ↓reduceIte] at h1; exact h1
        | false =>
          simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h1
          rcases checked_nextLow2_imp lt h1 with hlt | eq
          · apply inv.pair i j ne.symm
            rw [hready]
            exact ⟨hlt, h2⟩
          · have htr : flagAt s j = true := (inv.flagSync j).trans (checked_flag h2)
            exact Bool.noConfusion (htr.symm.trans (congrArg (flagAt s) eq |>.trans hfk))
    | readHigh x gt =>
      have hpc : localPC t i = if flagAt s x then beginHigh i else nextHigh x :=
        congrArg Prod.fst out
      have hneik : i ≠ x := fun eq => by subst eq; omega
      have hfl : flagAt t i = true := by
        rw [frame i hneik, inv.flagSync i, hready]; rfl
      refine mkInv ?_ ?_ ?_ ?_
      · rw [hreg, inv.regionSync i, hready, hpc]
        cases flagAt s x
        · exact (nextHigh_region x).symm
        · exact (beginHigh_region i).symm
      · rw [hfl, hpc]
        cases flagAt s x
        · exact (nextHigh_flag x).symm
        · exact (beginHigh_flag i).symm
      · rw [hpc]
        cases flagAt s x
        · simpa using nextHigh_valid gt
        · simpa using beginHigh_valid i
      · intro j ne ⟨h1, h2⟩
        rw [hpc] at h1
        cases hfk : flagAt s x with
        | true =>
          simp only [hfk, ↓reduceIte, checked_beginHigh_iff] at h1
          apply inv.pair i j ne.symm
          rw [hready]
          exact ⟨⟨Nat.lt_trans h1 gt, ne⟩, h2⟩
        | false =>
          simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h1
          rcases checked_nextHigh_imp h1 with ⟨hlt, hne⟩ | eq
          · apply inv.pair i j ne.symm
            rw [hready]
            exact ⟨⟨hlt, hne⟩, h2⟩
          · have htr : flagAt s j = true := (inv.flagSync j).trans (checked_flag h2)
            exact Bool.noConfusion (htr.symm.trans (congrArg (flagAt s) eq |>.trans hfk))

theorem reachable_inv {s : Config U} (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ => inv_init) (fun _ h st => inv_step h st) s reach

theorem path_inv {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U)) (k : Nat) :
    Inv (r.stateAt k) := by
  induction k with
  | zero => exact inv_init run.1
  | succ k ih =>
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨a, t⟩
      have st := run.2 k a t he
      simpa [Path.stateAt, he] using inv_step ih st

/-- User-region and shared-flag alignment on every reachable closed state. -/
theorem reachable_alignment {s : Config U} (reach : Reachable (machine n) U s) :
    (∀ i, regionAt U s i = (localPC s i).region) ∧ (∀ i, flagAt s i = (localPC s i).flag) :=
  let inv := reachable_inv reach
  ⟨inv.regionSync, inv.flagSync⟩

/-- Cyclic user-region discipline for every port, register, and private action. -/
def Cyclic {i : Fin n} (r₁ : Region) : Op (ports (signature n)) i → Region → Prop
  | .port .input b, r₂ => r₁ = b.source ∧ r₂ = b.target
  | .port .output b, r₂ => r₁ = b.source ∧ r₂ = b.target
  | .internal _, r₂ | .access .., r₂ | .user _, r₂ => r₂ = r₁

/-- Every transition from a reachable closed state respects the cyclic region discipline. -/
theorem reachable_cyclic {s t : Config U} (reach : Reachable (machine n) U s) {i op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    Cyclic (regionAt U s i) op (regionAt U t i) := by
  have inv := reachable_inv reach
  cases op with
  | port d b =>
    cases d with
    | input => exact U.sends st.2.1
    | output =>
      refine ⟨?_, U.receives st.2.1⟩
      cases b with
      | grant =>
        have hp : localPC s i = _ := st.1.1.1.1
        rw [inv.regionSync i, hp]; rfl
      | done =>
        have hp : localPC s i = _ := st.1.1.1.1
        rw [inv.regionSync i, hp]; rfl
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨_, _, hu, _⟩ := (access_step_iff a).mp st
    change regionAt U t i = regionAt U s i
    exact congrArg U.region hu
  | user a => exact U.silent st.2.1

/-! ### Local Move View, Enabledness, Quiescence, and Boundary Contrasts -/

inductive LocalMove (i : Fin n) (f : Fin n → Bool) :
    PC n → Op (ports (signature n)) i → PC n → Prop where
  | user (a : Unit) (p : PC n) : LocalMove i f p (.user a) p
  | tryEntry : LocalMove i f .rem (.port .input .tryEntry) (.setFalse false)
  | release : LocalMove i f .critical (.port .input .release) .reset
  | grant : LocalMove i f .grant (.port .output .grant) .critical
  | done : LocalMove i f .done (.port .output .done) .rem
  | writeFalse (pub : Bool) : LocalMove i f (.setFalse pub) (.access i .writeFalse) (beginLow1 i)
  | writeTrue : LocalMove i f .setTrue (.access i .writeTrue) (beginLow2 i)
  | reset : LocalMove i f .reset (.access i .reset) .done
  | readLow1 (k : Fin n) (lt : k.val < i.val) :
      LocalMove i f (.scanLow1 k) (.access k (.readLow1 k lt))
        (if f k then .setFalse false else nextLow1 i k)
  | readLow2 (k : Fin n) (lt : k.val < i.val) :
      LocalMove i f (.scanLow2 k) (.access k (.readLow2 k lt))
        (if f k then .setFalse true else nextLow2 i k)
  | readHigh (k : Fin n) (gt : i.val < k.val) :
      LocalMove i f (.scanHigh k) (.access k (.readHigh k gt))
        (if f k then beginHigh i else nextHigh k)

theorem step_to_localMove {s t : Config U} (inv : Inv s) {i op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    LocalMove i (flagAt s) (localPC s i) op (localPC t i) := by
  cases op with
  | user a =>
    have hpc := (user_step_sys st).1 i
    rw [hpc]; exact .user a (localPC s i)
  | internal a => exact nomatch a
  | port d b =>
    cases d with
    | input =>
      have hsend := U.sends st.2.1
      cases b with
      | tryEntry =>
        have hp : localPC s i = .rem :=
          rem_of_region_remainder ((inv.regionSync i).symm.trans hsend.1)
        have hq : localPC t i = .setFalse false := st.1.1.1
        rw [hp, hq]; exact .tryEntry
      | release =>
        have hp : localPC s i = .critical :=
          critical_of_region_critical ((inv.regionSync i).symm.trans hsend.1)
        have hq : localPC t i = .reset := st.1.1.1
        rw [hp, hq]; exact .release
    | output =>
      cases b with
      | grant =>
        obtain ⟨hp, hq⟩ := st.1.1.1
        change localPC s i = _ at hp
        change localPC t i = _ at hq
        rw [hp, hq]; exact .grant
      | done =>
        obtain ⟨hp, hq⟩ := st.1.1.1
        change localPC s i = _ at hp
        change localPC t i = _ at hq
        rw [hp, hq]; exact .done
  | access x a =>
    obtain ⟨⟨hready, out, _⟩, _⟩ := (access_step_iff a).mp st
    have hpc : localPC t i = (a.result (localPC s i) (flagAt s x)).1 :=
      congrArg Prod.fst out
    cases a with
    | writeFalse =>
      obtain ⟨pub, hp⟩ := hready
      rw [hp, hpc]; exact .writeFalse pub
    | writeTrue =>
      rw [hready, hpc]; exact .writeTrue
    | reset =>
      rw [hready, hpc]; exact .reset
    | readLow1 _ lt =>
      rw [hready, hpc]; exact .readLow1 x lt
    | readLow2 x lt =>
      rw [hready, hpc]; exact .readLow2 x lt
    | readHigh x gt =>
      rw [hready, hpc]; exact .readHigh x gt

/-- Boundary behavior for a failed upper-scan read: the scanner restarts only
the upper scan at `beginHigh i`, staying in the upper phase with `flag = true`. -/
theorem high_scan_restart_retains_flag {s t : Config U} (inv : Inv s)
    {i k : Fin n} (gt : i.val < k.val)
    (st : (closed (machine n) U).step s ⟨i, .access k (.readHigh k gt)⟩ t)
    (high : flagAt s k = true) :
    localPC t i = beginHigh i ∧ (localPC t i).inUpper = true ∧ flagAt t i = true := by
  obtain ⟨⟨_, out, _⟩, _⟩ := (access_step_iff (.readHigh k gt)).mp st
  have hpc : localPC t i = beginHigh i := by
    have h := congrArg Prod.fst out
    simpa [Access.result, high] using h
  have inv_t := inv_step inv st
  exact ⟨hpc, hpc ▸ beginHigh_inUpper i, by rw [inv_t.flagSync i, hpc, beginHigh_flag]⟩

/-- Boundary behavior for a failed second lower-scan read: the failed read leaves
`flag = true` intact and enters `.setFalse true`; the process's next owned step
must be `.writeFalse`, which clears its flag and restarts the first lower scan. -/
theorem low2_fail_defers_clear {s t : Config U} (inv : Inv s)
    {i k : Fin n} (lt : k.val < i.val)
    (st : (closed (machine n) U).step s ⟨i, .access k (.readLow2 k lt)⟩ t)
    (high : flagAt s k = true) :
    localPC t i = .setFalse true ∧ flagAt t i = true ∧
    ∀ op u, processOp op = true → (closed (machine n) U).step t ⟨i, op⟩ u →
      op = .access i .writeFalse ∧ localPC u i = beginLow1 i ∧ flagAt u i = false := by
  obtain ⟨⟨_, out, _⟩, _⟩ := (access_step_iff (.readLow2 k lt)).mp st
  have hpc : localPC t i = .setFalse true := by
    have h := congrArg Prod.fst out
    simpa [Access.result, high] using h
  have inv_t := inv_step inv st
  refine ⟨hpc, by rw [inv_t.flagSync i, hpc]; rfl, ?_⟩
  intro op u own st2
  have m := step_to_localMove inv_t st2
  rw [hpc] at m
  generalize hq : localPC u i = q at m
  cases m with
  | user _ _ => simp [processOp] at own
  | writeFalse _ =>
    have inv_u := inv_step inv_t st2
    exact ⟨rfl, rfl, by rw [inv_u.flagSync i, hq, beginLow1_flag]⟩

theorem enabled_of_active_pc {s : Config U} {i : Fin n}
    (valid : CursorValid i (localPC s i)) (act : Active (localPC s i).region) :
    Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  cases hp : localPC s i with
  | rem | critical => simp [hp, PC.region, Active] at act
  | setFalse pub => exact ⟨.access i .writeFalse, pub, hp⟩
  | scanLow1 k =>
    have lt : k.val < i.val := by simpa [hp, CursorValid] using valid
    exact ⟨.access k (.readLow1 k lt), hp⟩
  | setTrue => exact ⟨.access i .writeTrue, hp⟩
  | scanLow2 k =>
    have lt : k.val < i.val := by simpa [hp, CursorValid] using valid
    exact ⟨.access k (.readLow2 k lt), hp⟩
  | scanHigh k =>
    have gt : i.val < k.val := by simpa [hp, CursorValid] using valid
    exact ⟨.access k (.readHigh k gt), hp⟩
  | grant => exact ⟨.port .output .grant, .critical, hp, rfl⟩
  | reset => exact ⟨.access i .reset, hp⟩
  | done => exact ⟨.port .output .done, .rem, hp, rfl⟩

theorem not_enabled_of_inactive {s : Config U} {i : Fin n}
    (inv : Inv s) (inact : ¬ Active (regionAt U s i)) :
    ¬ Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  rintro ⟨op, ready⟩
  cases op with
  | port d b =>
    cases d with
    | input => exact ready
    | output =>
      cases b with
      | grant =>
        obtain ⟨_, hp, _⟩ := ready
        change localPC s i = _ at hp
        exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
      | done =>
        obtain ⟨_, hp, _⟩ := ready
        change localPC s i = _ at hp
        exact inact (by rw [inv.regionSync i, hp]; exact .inr rfl)
  | internal a => exact nomatch a
  | user _ => exact ready
  | access x a =>
    cases a with
    | writeFalse =>
      obtain ⟨pub, hp⟩ := ready
      change localPC s i = .setFalse pub at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | writeTrue =>
      change localPC s i = .setTrue at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inl rfl)
    | reset =>
      change localPC s i = .reset at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inr rfl)
    | readLow1 _ _ =>
      change localPC s i = .scanLow1 x at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inl rfl)
    | readLow2 _ _ =>
      change localPC s i = .scanLow2 x at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inl rfl)
    | readHigh _ _ =>
      change localPC s i = .scanHigh x at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inl rfl)

/-- Initial quiescence: no process has an enabled locally controlled step initially. -/
theorem initial_quiescent {s : Config U} (h : (closed (machine n) U).initial s) (i : Fin n) :
    ¬ Enabled (machine n) U s i := by
  have inv := inv_init h
  apply not_enabled_of_inactive inv
  have hr : regionAt U s i = .remainder := U.remainder (h.2 i)
  simp [hr, Active]

/-! ### Safety Lemmas Supporting Theorem 10.23 -/

/-- Lynch §10.6, Lemma 10.21: at most one process is in `critical`. -/
theorem lemma_10_21 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := by
  have inv := reachable_inv reach
  have hpi : localPC s i = .critical :=
    critical_of_region_critical ((inv.regionSync i).symm.trans hi)
  have hpj : localPC s j = .critical :=
    critical_of_region_critical ((inv.regionSync j).symm.trans hj)
  by_contra ne
  apply inv.pair i j ne
  rw [hpi, hpj]
  exact ⟨fun eq => ne eq.symm, ne⟩

/-- Well-formedness component of Theorem 10.23: outputs match the required source region. -/
theorem lemma_10_23_wellFormed {s t : Config U} (reach : Reachable (machine n) U s)
    {i : Fin n} {b : Reply} (st : (closed (machine n) U).step s ⟨i, .port .output b⟩ t) :
    regionAt U s i = b.source :=
  (reachable_cyclic reach st).1

/-- Quiescence component of Theorem 10.23: inactive processes are disabled. -/
theorem lemma_10_23_quiescent {s : Config U} (reach : Reachable (machine n) U s)
    {i : Fin n} (inact : ¬ Active (regionAt U s i)) : ¬ Enabled (machine n) U s i :=
  not_enabled_of_inactive (reachable_inv reach) inact

/-! ### Fairness and Suffix Ranking Toolkit -/

abbrev Now (r : ClosedRun U) (k : Nat) (i : Fin n) : PC n := localPC (r.stateAt k) i

def ProcessFair (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

def Tail (P : Nat → Prop) : Prop := ∃ k, ∀ l ≥ k, P l

theorem Tail.and {P Q : Nat → Prop} (p : Tail P) (q : Tail Q) : Tail (fun l => P l ∧ Q l) := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  exact ⟨max a b, fun l h => ⟨ha l ((le_max_left ..).trans h), hb l ((le_max_right ..).trans h)⟩⟩

theorem Tail.map {P Q : Nat → Prop} (p : Tail P) (h : ∀ l, P l → Q l) : Tail Q := by
  obtain ⟨k, hk⟩ := p
  exact ⟨k, fun l hl => h l (hk l hl)⟩

theorem tail_all {P : Fin n → Nat → Prop} (each : ∀ i, Tail (P i)) :
    Tail (fun l => ∀ i, P i l) := by
  classical
  choose k hk using each
  exact ⟨Finset.univ.sup k, fun l hl i =>
    hk i l ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl)⟩

theorem rank_constant (w : Nat → Nat) (desc : Tail (fun k => w (k + 1) ≤ w k)) :
    ∃ v, Tail (fun k => w k = v) := by
  obtain ⟨b, hb⟩ := desc
  let P v := ∃ k ≥ b, w k = v
  have ex : ∃ v, P v := ⟨_, b, le_rfl, rfl⟩
  classical
  obtain ⟨k, bk, hk⟩ := Nat.find_spec ex
  refine ⟨_, k, fun l kl =>
    le_antisymm (?_ : w l ≤ Nat.find ex) (Nat.find_min' ex ⟨l, bk.trans kl, rfl⟩)⟩
  induction kl with
  | refl => exact hk.le
  | step h ih => exact (hb _ (bk.trans h)).trans ih

theorem fair_rank {r : ClosedRun U} (fair : ProcessFair r) (i : Fin n) (w : PC n → Nat)
    (desc : Tail (fun k => w (Now r (k + 1) i) ≤ w (Now r k i)))
    (enabled : Tail (fun k => w (Now r k i) ≠ 0 → Enabled (machine n) U (r.stateAt k) i))
    (drop : Tail (fun k => ∀ op t, r.events.get? k = some (⟨i, op⟩, t) →
      processOp op = true → w (Now r k i) ≠ 0 → w (Now r (k + 1) i) < w (Now r k i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  obtain ⟨v, stable⟩ := rank_constant (fun k => w (Now r k i)) desc
  by_cases zero : v = 0
  · simpa [zero] using stable
  obtain ⟨b, hb⟩ := (stable.and enabled).and drop
  obtain ⟨k, bk, op, t, own, he⟩ := fair i b (fun k bk =>
    (hb k bk).1.2 (by rwa [(hb k bk).1.1]))
  have lt := (hb k bk).2 op t he own (by rwa [(hb k bk).1.1])
  rw [(hb k bk).1.1, (hb (k + 1) (by omega)).1.1] at lt
  omega

def Desc {i : Fin n} (w : PC n → Nat) (p : PC n) (op : Op (ports (signature n)) i) (q : PC n) : Prop :=
  w q ≤ w p ∧ (processOp op = true → w p ≠ 0 → w q < w p)

private theorem ranked {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) (i : Fin n) (w : PC n → Nat)
    (active : Tail (fun k => w (Now r k i) ≠ 0 → Active (Now r k i).region))
    (moves : Tail (fun k => ∀ {op t}, r.events.get? k = some (⟨i, op⟩, t) →
      LocalMove i (flagAt (r.stateAt k)) (Now r k i) op (Now r (k + 1) i) →
      Desc w (Now r k i) op (Now r (k + 1) i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  apply fair_rank fair i w
  · apply moves.map
    intro k hm
    cases he : r.events.get? k with
    | none =>
      have eq : Now r (k + 1) i = Now r k i := by simp only [Now, Path.stateAt, he]
      rw [eq]
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 k ⟨j, op⟩ t he
      have hpost : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have m : LocalMove i (flagAt (r.stateAt k)) (Now r k i) op (Now r (k + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run k) st
        exact (hm he m).1
      · have hpc : Now r (k + 1) i = Now r k i := by
          simp only [Now, hpost]
          exact (step_frame_other st eq).1
        rw [hpc]
  · exact active.map fun k h nz =>
      enabled_of_active_pc ((path_inv run k).cursorValid i) (h nz)
  · apply moves.map
    intro k hm op t he own nz
    have st := run.2 k ⟨i, op⟩ t he
    have hpost : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    have m : LocalMove i (flagAt (r.stateAt k)) (Now r k i) op (Now r (k + 1) i) := by
      simp only [Now, hpost]
      exact step_to_localMove (path_inv run k) st
    exact (hm he m).2 own nz

private theorem exists_min_fin {P : Fin n → Prop} (h : ∃ i, P i) :
    ∃ m, P m ∧ ∀ j : Fin n, j.val < m.val → ¬ P j := by
  classical
  have hex : ∃ k : Nat, ∃ hk : k < n, P ⟨k, hk⟩ := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hk, hm⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hk⟩, hm, fun j hj hPj => ?_⟩
  exact Nat.find_min hex hj ⟨j.isLt, hPj⟩

private theorem exists_max_fin {P : Fin n → Prop} (h : ∃ i, P i) :
    ∃ M, P M ∧ ∀ j : Fin n, M.val < j.val → ¬ P j := by
  classical
  have hex : ∃ d : Nat, ∃ i : Fin n, n - 1 - i.val = d ∧ P i := by
    obtain ⟨i, hi⟩ := h
    exact ⟨n - 1 - i.val, i, rfl, hi⟩
  obtain ⟨M, hMd, hPM⟩ := Nat.find_spec hex
  refine ⟨M, hPM, fun j hj hPj => ?_⟩
  have hlt : n - 1 - j.val < Nat.find hex := by
    have hMi := M.isLt
    have hji := j.isLt
    omega
  exact Nat.find_min hex hlt ⟨j, rfl, hPj⟩

/-! ### Exit Progress -/

private def exitWeight : PC n → Nat
  | .reset => 2
  | .done => 1
  | _ => 0

private theorem exitWeight_pos_move {i : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i f p op q)
    (pos : exitWeight p ≠ 0) (nd : op ≠ .port .output .done) : exitWeight q ≠ 0 := by
  cases m <;> simp_all [exitWeight]

private theorem exitWeight_desc_move {i : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i f p op q)
    (pos : exitWeight p ≠ 0) : Desc exitWeight p op q := by
  cases m <;> simp_all [Desc, exitWeight, processOp]

theorem exit_progress {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (exiting : (Now r k i).region = .exit) : ∃ l ≥ k, Emits r l .done := by
  by_contra never
  have nd : ∀ l ≥ k, ¬ Emits r l .done := fun l le h => never ⟨l, le, h⟩
  have pos : ∀ l ≥ k, exitWeight (Now r l i) ≠ 0 := by
    intro l le
    induction le with
    | refl => cases hp : Now r k i <;> simp_all [PC.region, exitWeight]
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [Now, localPC, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have st := run.2 l ⟨j, op⟩ t he
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        by_cases eq : i = j
        · subst eq
          have m : LocalMove i (flagAt (r.stateAt l)) (Now r l i) op (Now r (l + 1) i) := by
            simp only [Now, hpost]
            exact step_to_localMove (path_inv run l) st
          exact exitWeight_pos_move m ih (fun h => nd l le ⟨i, t, h ▸ he⟩)
        · rw [Now, hpost, (step_frame_other st eq).1]
          exact ih
  obtain ⟨b, hb⟩ := ranked run fair i exitWeight
    (⟨k, fun l _ h => by cases hp : Now r l i <;> simp_all [exitWeight, PC.region, Active]⟩)
    (⟨k, fun l le _ _ _ m => exitWeight_desc_move m (pos l le)⟩)
  exact pos (max b k) (le_max_right ..) (hb _ (le_max_left ..))

/-- Exit progress component of Theorem 10.23 under `ProcessTasks`. -/
theorem lemma_10_23_exit_progress {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  have hpc : (Now r k i).region = .exit := ((path_inv fair.1 k).regionSync i).symm.trans hi
  exact exit_progress fair.1 (processFair_of_partition classes fair.2) hpc

/-! ### Entry Progress -/

private def stage : PC n → Nat
  | .critical => 4
  | .reset => 3
  | .done => 2
  | .rem => 1
  | _ => 0

@[simp] private theorem stage_beginLow1 (i : Fin n) : stage (beginLow1 i) = 0 := by
  unfold beginLow1; split <;> rfl

@[simp] private theorem stage_nextLow1 (i k : Fin n) : stage (nextLow1 i k) = 0 := by
  unfold nextLow1; split <;> rfl

@[simp] private theorem stage_beginHigh (i : Fin n) : stage (beginHigh i) = 0 := by
  unfold beginHigh; split <;> rfl

@[simp] private theorem stage_nextHigh (k : Fin n) : stage (nextHigh k) = 0 := by
  unfold nextHigh; split <;> rfl

@[simp] private theorem stage_beginLow2 (i : Fin n) : stage (beginLow2 i) = 0 := by
  unfold beginLow2; split <;> first | rfl | simp

@[simp] private theorem stage_nextLow2 (i k : Fin n) : stage (nextLow2 i k) = 0 := by
  unfold nextLow2; split <;> first | rfl | simp

private theorem stage_move {i : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i f p op q)
    (ng : op ≠ .port .output .grant) : stage q ≤ stage p := by
  cases m with
  | user _ _ => exact le_rfl
  | tryEntry | release | done | reset => simp [stage]
  | grant => exact (ng rfl).elim
  | writeFalse _ => exact (stage_beginLow1 i).le
  | writeTrue => exact (stage_beginLow2 i).le
  | readLow1 k _ | readLow2 k _ | readHigh k _ =>
    cases f k <;> simp only [Bool.false_eq_true, ↓reduceIte, stage_nextLow1, stage_nextLow2,
      stage_nextHigh, stage_beginHigh, Nat.zero_le]
    all_goals exact le_rfl

private theorem stage_changes {i : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i f p op q)
    (own : processOp op = true) (nz : stage p ≠ 0) (nr : stage p ≠ 1)
    (small : stage p < 4) : stage q ≠ stage p := by
  cases m <;> simp_all [stage, processOp]

private theorem stage_one_rem {p : PC n} (h : stage p = 1) : p = .rem := by
  cases p <;> simp_all [stage]

private theorem stage_zero_active {p : PC n} (h : stage p = 0) : Active p.region := by
  cases p <;> simp_all [stage, PC.region, Active]

private theorem stages {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant)
    (nc : ∀ j, (Now r k j).region ≠ .critical) (i : Fin n) :
    ∃ v, (v = 0 ∨ v = 1) ∧ Tail (fun l => stage (Now r l i) = v) ∧
      v ≤ stage (Now r k i) := by
  have down (l : Nat) (le : k ≤ l) : stage (Now r (l + 1) i) ≤ stage (Now r l i) := by
    cases he : r.events.get? l with
    | none => simp [Now, localPC, Path.stateAt, he]
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 l ⟨j, op⟩ t he
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have m : LocalMove i (flagAt (r.stateAt l)) (Now r l i) op (Now r (l + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run l) st
        exact stage_move m (fun h => ng l le ⟨i, t, h ▸ he⟩)
      · rw [Now, hpost, (step_frame_other st eq).1]
  obtain ⟨v, b, hb⟩ := rank_constant (fun l => stage (Now r l i)) ⟨k, down⟩
  have bound (l : Nat) (le : k ≤ l) : stage (Now r l i) ≤ stage (Now r k i) := by
    induction le with
    | refl => exact le_rfl
    | step le ih => exact (down _ le).trans ih
  have lim : v ≤ stage (Now r k i) :=
    hb _ (le_max_left b k) ▸ bound _ (le_max_right b k)
  refine ⟨v, ?_, ⟨b, hb⟩, lim⟩
  by_contra bad
  have hv0 : v ≠ 0 := fun h => bad (.inl h)
  have hv1 : v ≠ 1 := fun h => bad (.inr h)
  have small : stage (Now r k i) < 4 := by
    specialize nc i
    cases h : Now r k i <;> simp_all [PC.region, stage]
  have enabled (l : Nat) (le : l ≥ b) : Enabled (machine n) U (r.stateAt l) i := by
    apply enabled_of_active_pc ((path_inv run l).cursorValid i)
    have st := hb l le
    cases h : Now r l i <;> simp_all [stage, PC.region, Active]
    omega
  obtain ⟨l, le, op, t, own, he⟩ := fair i b enabled
  have st := run.2 l ⟨i, op⟩ t he
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have m : LocalMove i (flagAt (r.stateAt l)) (Now r l i) op (Now r (l + 1) i) := by
    simp only [Now, hpost]
    exact step_to_localMove (path_inv run l) st
  have h := hb l le
  have h' := hb (l + 1) (by omega)
  exact stage_changes m own (by omega) (by omega) (by omega) (h'.trans h.symm)

private def Fixed (T : Fin n → Bool) (s : Config U) : Prop :=
  ∀ i, (T i = true → stage (localPC s i) = 0) ∧ (T i = false → localPC s i = .rem)

private theorem cohort {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant)
    (nc : ∀ j, (Now r k j).region ≠ .critical)
    (trying : (Now r k i).region = .trying) :
    ∃ T : Fin n → Bool, T i = true ∧ Tail (fun l => Fixed T (r.stateAt l)) := by
  choose v hv hs least using stages run fair ng nc
  let T j := decide (v j = 0)
  have zero_i : stage (Now r k i) = 0 := by
    cases h : Now r k i <;> simp_all [PC.region, stage]
  have hvi : v i = 0 := by
    have := least i
    omega
  refine ⟨T, by simp [T, hvi], ?_⟩
  apply (tail_all hs).map
  intro l hl j
  constructor
  · intro on
    have hvj : v j = 0 := by simpa [T] using on
    rw [← hvj]; exact hl j
  · intro off
    apply stage_one_rem
    rw [hl j]
    rcases hv j with z | o
    · simp [T, z] at off
    · exact o

private def toUpper (m : Fin n) : PC n → Nat
  | .setFalse _ => 2 * m.val + 2
  | .scanLow1 k => (m.val + 1) + (m.val - k.val)
  | .setTrue => m.val + 1
  | .scanLow2 k => m.val - k.val
  | _ => 0

private theorem toUpper_beginHigh (m : Fin n) : toUpper m (beginHigh m) = 0 := by
  unfold beginHigh; split <;> rfl

private theorem toUpper_nextHigh (m k : Fin n) : toUpper m (nextHigh k) = 0 := by
  unfold nextHigh; split <;> rfl

private theorem toUpper_move {m : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) m}
    (lowZero : ∀ j : Fin n, j.val < m.val → f j = false)
    (mv : LocalMove m f p op q) (trying : stage p = 0)
    (ng : op ≠ .port .output .grant) : Desc (toUpper m) p op q := by
  cases mv with
  | user _ _ => exact ⟨le_rfl, by simp [processOp]⟩
  | tryEntry | release | reset | done => simp [stage] at trying
  | grant => exact (ng rfl).elim
  | writeFalse _ =>
    unfold beginLow1
    split <;> simp [Desc, toUpper, processOp] <;> omega
  | readLow1 k lt =>
    rw [lowZero k lt]
    simp only [Bool.false_eq_true, ↓reduceIte, nextLow1]
    split <;> simp [Desc, toUpper, processOp] <;> omega
  | writeTrue =>
    unfold beginLow2
    split
    · simp only [Desc, toUpper, processOp]; omega
    · unfold Desc
      rw [toUpper_beginHigh]
      simp only [toUpper, processOp]; omega
  | readLow2 k lt =>
    rw [lowZero k lt]
    simp only [Bool.false_eq_true, ↓reduceIte, nextLow2]
    split
    · simp only [Desc, toUpper, processOp]; omega
    · unfold Desc
      rw [toUpper_beginHigh]
      simp only [toUpper, processOp]; omega
  | readHigh k _ =>
    cases f k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Desc, toUpper_beginHigh, toUpper_nextHigh] <;>
      exact ⟨le_rfl, fun _ nz => (nz rfl).elim⟩

private theorem inUpper_of_toUpper_zero {m : Fin n} {p : PC n}
    (tr : stage p = 0) (cv : CursorValid m p) (hz : toUpper m p = 0) :
    p.inUpper = true := by
  cases p <;> simp_all [stage, CursorValid, toUpper, PC.inUpper]; omega

private theorem inUpper_move {i : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i f p op q)
    (up : p.inUpper = true) (ng : op ≠ .port .output .grant) : q.inUpper = true := by
  cases m with
  | user _ _ => exact up
  | grant => exact (ng rfl).elim
  | readHigh k _ => cases f k <;> simp [beginHigh_inUpper, nextHigh_inUpper]
  | _ => simp [PC.inUpper] at up

private theorem inUpper_stays {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {k l₀ : Nat} (hk : k ≤ l₀) (ng : ∀ l ≥ k, ¬ Emits r l .grant) {i : Fin n}
    (up : (Now r l₀ i).inUpper = true) : ∀ l ≥ l₀, (Now r l i).inUpper = true := by
  intro l le
  induction le with
  | refl => exact up
  | @step l le ih =>
    cases he : r.events.get? l with
    | none => simpa [Now, localPC, Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 l ⟨j, op⟩ t he
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have m : LocalMove i (flagAt (r.stateAt l)) (Now r l i) op (Now r (l + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run l) st
        exact inUpper_move m ih (fun h => ng l (hk.trans le) ⟨i, t, h ▸ he⟩)
      · simpa only [Now, hpost, (step_frame_other st eq).1] using ih

/-- Rank driving any contender `j > M` into the permanently low-flag zone
`(.setFalse false)` / `(.scanLow1 k)` with `k ≤ M` once `flagAt _ M = true` stabilizes. -/
private def drainHigher (M j : Fin n) : PC n → Nat
  | .setFalse true => 1
  | .scanLow2 k => 1 + (j.val - k.val)
  | .setTrue => j.val + 2
  | .scanLow1 k => if k.val ≤ M.val then 0 else (j.val + 2) + (j.val - k.val)
  | _ => 0

private theorem drainHigher_beginHigh (M j : Fin n) : drainHigher M j (beginHigh j) = 0 := by
  unfold beginHigh; split <;> rfl

private theorem drainHigher_nextHigh (M j k : Fin n) : drainHigher M j (nextHigh k) = 0 := by
  unfold nextHigh; split <;> rfl

private theorem drainHigher_move {M j : Fin n} (hMj : M.val < j.val)
    {f : Fin n → Bool} {p q : PC n} {op : Op (ports (signature n)) j}
    (hM : f M = true) (mv : LocalMove j f p op q) (trying : stage p = 0)
    (ng : op ≠ .port .output .grant) : Desc (drainHigher M j) p op q := by
  cases mv with
  | user _ _ => exact ⟨le_rfl, by simp [processOp]⟩
  | tryEntry | release | reset | done => simp [stage] at trying
  | grant => exact (ng rfl).elim
  | writeFalse pub =>
    have hj0 : 0 < j.val := by omega
    rw [beginLow1, dite_eq_left hj0]
    cases pub <;> simp [Desc, drainHigher, processOp]
  | readLow1 k lt =>
    by_cases hfk : f k = true
    · rw [hfk]
      by_cases le : k.val ≤ M.val <;> simp [Desc, drainHigher, le, processOp]; omega
    · have low : f k = false := Bool.eq_false_iff.mpr hfk
      rw [low]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases le : k.val ≤ M.val
      · have ne : k.val ≠ M.val := fun h => by
          have eq := Fin.ext h
          exact Bool.noConfusion (low.symm.trans ((congrArg f eq).trans hM))
        have next : k.val + 1 < j.val := by omega
        have stays : k.val + 1 ≤ M.val := by omega
        rw [nextLow1, dite_eq_left next]
        simp [Desc, drainHigher, le, stays, processOp]
      · unfold nextLow1
        split
        · have stays : ¬ k.val + 1 ≤ M.val := by omega
          simp [Desc, drainHigher, le, stays, processOp]; omega
        · simp [Desc, drainHigher, le, processOp]; omega
  | writeTrue =>
    have hj0 : 0 < j.val := by omega
    rw [beginLow2, dite_eq_left hj0]
    simp [Desc, drainHigher, processOp]; omega
  | readLow2 k lt =>
    cases f k with
    | true => simp [Desc, drainHigher, processOp]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nextLow2]
      split
      · simp only [Desc, drainHigher, processOp]; omega
      · unfold Desc
        rw [drainHigher_beginHigh]
        simp only [drainHigher, processOp]; omega
  | readHigh k _ =>
    cases f k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Desc, drainHigher_beginHigh, drainHigher_nextHigh] <;>
      exact ⟨le_rfl, fun _ nz => (nz rfl).elim⟩

private theorem flag_false_of_drainHigher_zero {M j : Fin n} {p : PC n}
    (tr : stage p = 0) (nu : p.inUpper = false) (cv : CursorValid j p)
    (hz : drainHigher M j p = 0) : p.flag = false := by
  cases p with
  | setFalse pub => cases pub <;> simp_all [drainHigher, PC.flag]
  | scanLow1 _ => rfl
  | scanLow2 k => simp_all [CursorValid, drainHigher]
  | setTrue => simp_all [drainHigher]
  | scanHigh _ | grant => simp_all [PC.inUpper]
  | rem | critical | reset | done => simp_all [stage]

private def finishUpper : PC n → Nat
  | .scanHigh k => (n - k.val) + 1
  | .grant => 1
  | _ => 0

private theorem finishUpper_move {M : Fin n} {f : Fin n → Bool} {p q : PC n}
    {op : Op (ports (signature n)) M}
    (highZero : ∀ j : Fin n, M.val < j.val → f j = false)
    (mv : LocalMove M f p op q) (up : p.inUpper = true)
    (ng : op ≠ .port .output .grant) : Desc finishUpper p op q := by
  cases mv with
  | user _ _ => exact ⟨le_rfl, by simp [processOp]⟩
  | grant => exact (ng rfl).elim
  | readHigh k gt =>
    rw [highZero k gt]
    simp only [Bool.false_eq_true, ↓reduceIte, nextHigh]
    have hk := k.isLt
    split <;> simp [Desc, finishUpper, processOp] <;> omega
  | _ => simp [PC.inUpper] at up

theorem entry_progress {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat}
    (trying : ∃ i, (Now r k i).region = .trying)
    (noHolder : ∀ j, (Now r k j).region ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra never
  have hng : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => never ⟨l, le, h⟩
  have ng : Tail (fun l => ¬ Emits r l .grant) := ⟨k, hng⟩
  obtain ⟨i₀, hi₀⟩ := trying
  obtain ⟨T, hTi₀, hFixed⟩ := cohort run fair hng noHolder hi₀
  obtain ⟨m, hTm, hMin⟩ := exists_min_fin (P := fun i : Fin n => T i = true) ⟨i₀, hTi₀⟩
  have hmZero : Tail (fun l => toUpper m (Now r l m) = 0) := by
    apply ranked run fair m (toUpper m)
    · exact hFixed.map fun _ fx _ => stage_zero_active ((fx m).1 hTm)
    · exact (hFixed.and ng).map fun l ⟨fx, noGrant⟩ op t he mv => by
        have lowZero : ∀ j : Fin n, j.val < m.val → flagAt (r.stateAt l) j = false := by
          intro j hlt
          have hTj : T j = false := by
            cases h : T j with
            | false => rfl
            | true => exact (hMin j hlt h).elim
          rw [(path_inv run l).flagSync j, (fx j).2 hTj]; rfl
        exact toUpper_move lowZero mv ((fx m).1 hTm) (fun eq => noGrant ⟨m, t, eq ▸ he⟩)
  have hmUpper : Tail (fun l => (Now r l m).inUpper = true) :=
    (hmZero.and hFixed).map fun l ⟨hz, fx⟩ =>
      inUpper_of_toUpper_zero ((fx m).1 hTm) ((path_inv run l).cursorValid m) hz
  obtain ⟨M, hMUpper, hMax⟩ :=
    exists_max_fin (P := fun i : Fin n => Tail (fun l => (Now r l i).inUpper = true)) ⟨m, hmUpper⟩
  have hMFlag : Tail (fun l => flagAt (r.stateAt l) M = true) :=
    hMUpper.map fun l hup => by
      rw [(path_inv run l).flagSync M]
      exact flag_of_inUpper hup
  have hNotUpper : ∀ j : Fin n, M.val < j.val → ∀ l ≥ k, (Now r l j).inUpper = false := by
    intro j hMj l le
    cases h : (Now r l j).inUpper with
    | false => rfl
    | true =>
      exact (hMax j hMj ⟨l, inUpper_stays run le hng h⟩).elim
  have hHighZero : Tail (fun l => ∀ j : Fin n, M.val < j.val → flagAt (r.stateAt l) j = false) := by
    apply tail_all
    intro j
    by_cases hMj : M.val < j.val
    · cases hTj : T j with
      | false =>
        exact hFixed.map fun l fx _ => by
          rw [(path_inv run l).flagSync j, (fx j).2 hTj]; rfl
      | true =>
        have hDrain : Tail (fun l => drainHigher M j (Now r l j) = 0) := by
          apply ranked run fair j (drainHigher M j)
          · exact hFixed.map fun _ fx _ => stage_zero_active ((fx j).1 hTj)
          · exact ((hFixed.and ng).and hMFlag).map fun l ⟨⟨fx, noGrant⟩, hMf⟩ op t he mv =>
              drainHigher_move hMj hMf mv ((fx j).1 hTj) (fun eq => noGrant ⟨j, t, eq ▸ he⟩)
        exact ((hDrain.and hFixed).and ⟨k, hNotUpper j hMj⟩).map fun l ⟨⟨hz, fx⟩, hnu⟩ _ => by
          rw [(path_inv run l).flagSync j]
          exact flag_false_of_drainHigher_zero ((fx j).1 hTj) hnu
            ((path_inv run l).cursorValid j) hz
    · exact ⟨0, fun _ _ h => (hMj h).elim⟩
  have hFinish : Tail (fun l => finishUpper (Now r l M) = 0) := by
    apply ranked run fair M finishUpper
    · refine ⟨0, fun l _ nz => ?_⟩
      cases hp : Now r l M <;> simp_all [finishUpper, PC.region, Active]
    · exact ((hMUpper.and ng).and hHighZero).map fun l ⟨⟨hup, noGrant⟩, hhz⟩ op t he mv =>
        finishUpper_move hhz mv hup (fun eq => noGrant ⟨M, t, eq ▸ he⟩)
  obtain ⟨l, hl⟩ := hFinish.and hMUpper
  obtain ⟨hz, hup⟩ := hl l le_rfl
  cases hp : Now r l M <;> simp_all [finishUpper, PC.inUpper]

/-- Entry progress component of Theorem 10.23 under `ProcessTasks`. -/
theorem lemma_10_23_entry_progress {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  obtain ⟨i, hi⟩ := trying
  have htr : ∃ i, (Now r k i).region = .trying :=
    ⟨i, ((path_inv fair.1 k).regionSync i).symm.trans hi⟩
  have hnc : ∀ j, (Now r k j).region ≠ .critical := fun j h =>
    noHolder j (((path_inv fair.1 k).regionSync j).trans h)
  exact entry_progress fair.1 (processFair_of_partition classes fair.2) htr hnc

/-- Lynch §10.6, Lemma 10.22: every weakly fair execution has global entry
and exit progress under the corresponding region conditions. -/
theorem lemma_10_22 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat) :
    ((∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done) := by
  refine ⟨lemma_10_23_entry_progress classes fair k, ?_⟩
  rintro ⟨i, hi⟩
  exact lemma_10_23_exit_progress classes fair k ⟨i, hi⟩

/-! ### Main Theorem (Lynch, Theorem 10.23) -/

/-- Lynch, *Distributed Algorithms* (1996), §10.6, Theorem 10.23:
BurnsME solves the mutual exclusion problem for every `n : Nat`. -/
theorem theorem_10_23 {n : Nat} : Solves (machine n) where
  mutex _ _ reach _ _ := lemma_10_21 reach
  wellFormed _ _ reach _ _ _ st := lemma_10_23_wellFormed reach st
  quiescent _ _ reach _ := lemma_10_23_quiescent reach
  entryProgress _ _ classes _ fair k := (lemma_10_22 classes fair k).1
  exitProgress _ _ classes _ fair k := (lemma_10_22 classes fair k).2

end DistributedAlgorithms.MutualExclusion.Burns
