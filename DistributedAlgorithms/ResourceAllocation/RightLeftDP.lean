import DistributedAlgorithms.ResourceAllocation.SymmetricDining

/-!
# RightLeftDP (Lynch, *Distributed Algorithms*, §§11.3.1–11.3.2, pp. 344–349)

Formalizes the asymmetric Right-Left Dining Philosophers shared-memory algorithm
`RightLeftDP` for even rings `2 ≤ n` (including `n = 2`), where each fork stores
a two-entry FIFO queue accessed via atomic RMW `poll` and `reset` operations:

* Generic closed-system step equations and reachable-invariant induction.
* Even-ring geometry: distinct first/second forks per philosopher, uniform
  first/second category at each fork across both incident users (including
  wraparound and `n = 2`).
* Two-entry FIFO `ForkQueue` and its queue/FIFO properties.
* `RightLeftDP` over §11.1 `RestrictedSignature (dpNeeds n)` with `RestrictedAccess`.
* Definitional relational step equations and unique controlled action per active PC.
* Parametric reachable invariant (queue length ≤ 2, no duplicates, legal members,
  process/region agreement, stage-parametric head ownership and membership).
* Reachable safety/locality: `WellFormed`, `Quiescent`, `Exclusion (needsExclusion (dpNeeds n))`,
  and reachable enabledness of active processes.
* Atomic poll/reset effects, head persistence, waiter persistence / FIFO handoff,
  two-edge wait hierarchy, and neighbor-remainder unblockedness for timing/progress lifting.
-/

namespace DistributedAlgorithms.ResourceAllocation.RightLeftDP

open IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable)

/-! ### 1. Generic Closed-System Step Equations and Reachable Invariants -/

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

section GenericClosed

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}

theorem closed_initial_iff {s : Config U} :
    (closed A U).initial s ↔
      ((∀ i, A.procStart i (s.1.proc i)) ∧ ∀ x, A.varStart x (s.1.heap x)) ∧
      ∀ i, U.start (s.2 i) :=
  Iff.rfl

theorem closed_step_port_input_iff {s t : Config U} {i : Fin n} {b : Request} :
    (closed A U).step s ⟨i, .port .input b⟩ t ↔
      A.port (d := .input) b (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send b (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_port_output_iff {s t : Config U} {i : Fin n} {b : Reply} :
    (closed A U).step s ⟨i, .port .output b⟩ t ↔
      A.port (d := .output) b (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive b (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_internal_iff {s t : Config U} {i : Fin n} {a : M.Local i} :
    (closed A U).step s ⟨i, .internal a⟩ t ↔
      A.localStep a (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 i = s.2 i ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_access_iff {s t : Config U} {i : Fin n} {x : M.Var}
    {a : M.Access i x} :
    (closed A U).step s ⟨i, .access x a⟩ t ↔
      A.ready a (s.1.proc i) ∧
      A.outcome a (s.1.proc i) (s.1.heap x) (t.1.proc i) (t.1.heap x) ∧
      (∀ y, y ≠ x → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 i = s.2 i ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩⟩

theorem closed_step_user_iff {s t : Config U} {i : Fin n} {a : M.Private i} :
    (closed A U).step s ⟨i, .user a⟩ t ↔
      t.1.proc i = s.1.proc i ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.internal a (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_proc_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    t.1.proc j = s.1.proc j :=
  hstep.1.2 j hne

theorem closed_step_user_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    t.2 j = s.2 j :=
  hstep.2.2 j hne

theorem closed_step_region_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    regionAt U t j = regionAt U s j :=
  congrArg U.region (closed_step_user_ne hstep hne)

/-- Generic reachable-invariant induction principle for any closed Chapter 10
shared-memory system `(closed A U)`. -/
theorem invariant_of_reachable_generic
    (Inv : Config U → Prop)
    (hinit : ∀ s, (closed A U).initial s → Inv s)
    (hstep : ∀ s a t, Inv s → (closed A U).step s a t → Inv t)
    {s : Config U} (hr : Reachable A U s) : Inv s := by
  obtain ⟨z, as, initial, run⟩ := hr
  have hz := hinit z initial
  clear initial
  induction run with
  | nil => exact hz
  | cons step _ ih => exact ih (hstep _ _ _ hz step)

end GenericClosed

/-! ### 2. Even-Ring Geometry and Fork Categories -/

/-- Cyclic predecessor on a ring of `n` philosophers/forks (`(i + n - 1) mod n`). -/
def ringPred {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem ringSucc_ringPred {n : Nat} (i : Fin n) : ringSucc (ringPred i) = i := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [ringSucc, ringPred]
  by_cases h0 : i.val = 0
  · have hsub : (0 + n - 1) % n = n - 1 := by
      simpa only [Nat.zero_add] using (Nat.mod_eq_of_lt (a := n - 1) (b := n) (by omega))
    rw [h0, hsub]
    have hadd : n - 1 + 1 = n := by omega
    rw [hadd, Nat.mod_self]
  · have hsub : (i.val + n - 1) % n = i.val - 1 := by
      have hrew : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have hadd : i.val - 1 + 1 = i.val := by omega
    rw [hadd, Nat.mod_eq_of_lt hi]

theorem ringPred_ringSucc {n : Nat} (i : Fin n) : ringPred (ringSucc i) = i :=
  ringSucc_injective (ringSucc_ringPred (ringSucc i))

theorem ringPred_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) : ringPred i ≠ i := by
  intro h
  have hs := congrArg ringSucc h
  rw [ringSucc_ringPred] at hs
  exact ringSucc_ne_self hn i hs.symm

theorem ringSucc_val_mod_two {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    (ringSucc i).val % 2 = (i.val + 1) % 2 := by
  obtain ⟨m, hm⟩ := heven
  have hi : i.val < n := i.isLt
  simp only [ringSucc]
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    omega

theorem ringPred_val_mod_two {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    (ringPred i).val % 2 = (i.val + 1) % 2 := by
  have h := ringSucc_val_mod_two heven (ringPred i)
  rw [ringSucc_ringPred] at h
  omega

/-- Printed 1-based philosopher index `i.val + 1` (Lynch §11.3.1, p. 344). -/
def printedIndex {n : Nat} (i : Fin n) : Nat := i.val + 1

/-- Acquisition and release stage of a fork. -/
inductive ForkStage where
  | first
  | second
  deriving DecidableEq

/-- First fork acquired (and first fork released) by philosopher `i`:
odd printed philosophers (`i.val % 2 = 0`) use `rightFork i`;
even printed philosophers (`i.val % 2 = 1`) use `leftFork i`. -/
def firstFork {n : Nat} (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then rightFork i else leftFork i

/-- Second fork acquired (and second fork released) by philosopher `i`:
odd printed philosophers (`i.val % 2 = 0`) use `leftFork i`;
even printed philosophers (`i.val % 2 = 1`) use `rightFork i`. -/
def secondFork {n : Nat} (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then leftFork i else rightFork i

/-- Philosopher `i`'s fork at stage `st`. -/
def forkOf {n : Nat} (i : Fin n) : ForkStage → Fin n
  | .first => firstFork i
  | .second => secondFork i

/-- Intrinsic stage of fork `f` on an even ring: even 0-based forks (printed odd)
are first forks for both incident users; odd 0-based forks (printed even) are
second forks for both incident users. -/
def forkStage {n : Nat} (f : Fin n) : ForkStage :=
  if f.val % 2 = 0 then .first else .second

theorem firstFork_of_oddPrinted {n : Nat} {i : Fin n} (h : printedIndex i % 2 = 1) :
    firstFork i = rightFork i := by
  unfold firstFork printedIndex at *
  have h0 : i.val % 2 = 0 := by omega
  simp [h0]

theorem firstFork_of_evenPrinted {n : Nat} {i : Fin n} (h : printedIndex i % 2 = 0) :
    firstFork i = leftFork i := by
  unfold firstFork printedIndex at *
  have h1 : i.val % 2 ≠ 0 := by omega
  simp [h1]

theorem secondFork_of_oddPrinted {n : Nat} {i : Fin n} (h : printedIndex i % 2 = 1) :
    secondFork i = leftFork i := by
  unfold secondFork printedIndex at *
  have h0 : i.val % 2 = 0 := by omega
  simp [h0]

theorem secondFork_of_evenPrinted {n : Nat} {i : Fin n} (h : printedIndex i % 2 = 0) :
    secondFork i = rightFork i := by
  unfold secondFork printedIndex at *
  have h1 : i.val % 2 ≠ 0 := by omega
  simp [h1]

theorem firstFork_ne_secondFork {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    firstFork i ≠ secondFork i := by
  unfold firstFork secondFork
  split
  · exact (ringSucc_ne_self hn i).symm
  · exact ringSucc_ne_self hn i

theorem firstFork_mem_dpNeeds {n : Nat} (i : Fin n) :
    firstFork i ∈ dpNeeds n i := by
  unfold firstFork dpNeeds
  split <;> simp

theorem secondFork_mem_dpNeeds {n : Nat} (i : Fin n) :
    secondFork i ∈ dpNeeds n i := by
  unfold secondFork dpNeeds
  split <;> simp

theorem forkOf_mem_dpNeeds {n : Nat} (i : Fin n) (st : ForkStage) :
    forkOf i st ∈ dpNeeds n i := by
  cases st with
  | first => exact firstFork_mem_dpNeeds i
  | second => exact secondFork_mem_dpNeeds i

theorem mem_dpNeeds_iff {n : Nat} (i f : Fin n) :
    f ∈ dpNeeds n i ↔ f = firstFork i ∨ f = secondFork i := by
  unfold firstFork secondFork dpNeeds
  split
  · simp
  · simp [or_comm]

theorem mem_dpNeeds_users_iff {n : Nat} (i f : Fin n) :
    f ∈ dpNeeds n i ↔ i = f ∨ i = ringPred f := by
  simp only [dpNeeds, rightFork, leftFork, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr (by rw [h, ringPred_ringSucc])
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr (ringSucc_ringPred f).symm

/-- Every fork has at most two incident users (`f` and `ringPred f`), so any
incident user `i` equals one of any two distinct incident users `a, b`. -/
theorem incident_user_eq_or {n : Nat} {f a b i : Fin n}
    (ha : f ∈ dpNeeds n a) (hb : f ∈ dpNeeds n b) (hab : a ≠ b)
    (hi : f ∈ dpNeeds n i) : i = a ∨ i = b := by
  rw [mem_dpNeeds_users_iff] at ha hb hi
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hi with rfl | rfl
  · exact (hab rfl).elim
  · exact (hab rfl).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact (hab rfl).elim
  · exact (hab rfl).elim

theorem firstFork_val_mod_two {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    (firstFork i).val % 2 = 0 := by
  unfold firstFork
  split <;> rename_i h
  · exact h
  · change (ringSucc i).val % 2 = 0
    rw [ringSucc_val_mod_two heven i]
    omega

theorem secondFork_val_mod_two {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    (secondFork i).val % 2 = 1 := by
  unfold secondFork
  split <;> rename_i h
  · change (ringSucc i).val % 2 = 1
    rw [ringSucc_val_mod_two heven i]
    omega
  · change i.val % 2 = 1
    omega

theorem forkStage_firstFork {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    forkStage (firstFork i) = .first := by
  simp [forkStage, firstFork_val_mod_two heven i]

theorem forkStage_secondFork {n : Nat} (heven : 2 ∣ n) (i : Fin n) :
    forkStage (secondFork i) = .second := by
  unfold forkStage
  have h := secondFork_val_mod_two heven i
  have hne : (secondFork i).val % 2 ≠ 0 := by omega
  simp [hne]

theorem forkStage_forkOf {n : Nat} (heven : 2 ∣ n) (i : Fin n) (st : ForkStage) :
    forkStage (forkOf i st) = st := by
  cases st with
  | first => exact forkStage_firstFork heven i
  | second => exact forkStage_secondFork heven i

theorem firstFork_eq_iff {n : Nat} (heven : 2 ∣ n) {i f : Fin n}
    (hmem : f ∈ dpNeeds n i) :
    f = firstFork i ↔ forkStage f = .first := by
  constructor
  · rintro rfl
    exact forkStage_firstFork heven i
  · intro hst
    rcases (mem_dpNeeds_iff i f).mp hmem with rfl | rfl
    · rfl
    · rw [forkStage_secondFork heven i] at hst
      cases hst

theorem secondFork_eq_iff {n : Nat} (heven : 2 ∣ n) {i f : Fin n}
    (hmem : f ∈ dpNeeds n i) :
    f = secondFork i ↔ forkStage f = .second := by
  constructor
  · rintro rfl
    exact forkStage_secondFork heven i
  · intro hst
    rcases (mem_dpNeeds_iff i f).mp hmem with rfl | rfl
    · rw [forkStage_firstFork heven i] at hst
      cases hst
    · rfl

theorem forkOf_eq_iff {n : Nat} (heven : 2 ∣ n) {i f : Fin n}
    (hmem : f ∈ dpNeeds n i) (st : ForkStage) :
    forkOf i st = f ↔ forkStage f = st := by
  cases st with
  | first => exact eq_comm.trans (firstFork_eq_iff heven hmem)
  | second => exact eq_comm.trans (secondFork_eq_iff heven hmem)

/-- On every even ring `2 ∣ n` (including wraparound and `n = 2`), any two
philosophers sharing a fork `f` classify `f` in the exact same first/second
category. -/
theorem same_category_at_fork {n : Nat} (heven : 2 ∣ n) {i j f : Fin n}
    (hi : f ∈ dpNeeds n i) (hj : f ∈ dpNeeds n j) :
    (f = firstFork i ↔ f = firstFork j) ∧ (f = secondFork i ↔ f = secondFork j) :=
  ⟨(firstFork_eq_iff heven hi).trans (firstFork_eq_iff heven hj).symm,
   (secondFork_eq_iff heven hi).trans (secondFork_eq_iff heven hj).symm⟩

/-- On an even ring, no philosopher's first fork is ever any philosopher's second fork. -/
theorem firstFork_ne_secondFork_any {n : Nat} (heven : 2 ∣ n) (i j : Fin n) :
    firstFork i ≠ secondFork j := by
  intro h
  have h1 := forkStage_firstFork heven i
  rw [h, forkStage_secondFork heven j] at h1
  cases h1

/-! ### 3. Two-Entry FIFO Fork Queue -/

/-- Two-entry FIFO queue stored in each shared fork variable (initially `empty`). -/
inductive ForkQueue (n : Nat) where
  | empty
  | one (a : Fin n)
  | two (a b : Fin n)
  deriving DecidableEq

namespace ForkQueue

def toList {n : Nat} : ForkQueue n → List (Fin n)
  | .empty => []
  | .one a => [a]
  | .two a b => [a, b]

def length {n : Nat} : ForkQueue n → Nat
  | .empty => 0
  | .one _ => 1
  | .two _ _ => 2

def head {n : Nat} : ForkQueue n → Option (Fin n)
  | .empty => none
  | .one a => some a
  | .two a _ => some a

def second {n : Nat} : ForkQueue n → Option (Fin n)
  | .empty => none
  | .one _ => none
  | .two _ b => some b

def mem {n : Nat} (i : Fin n) : ForkQueue n → Prop
  | .empty => False
  | .one a => i = a
  | .two a b => i = a ∨ i = b

def noDup {n : Nat} : ForkQueue n → Prop
  | .empty => True
  | .one _ => True
  | .two a b => a ≠ b

/-- Atomic enqueue-if-absent for a two-entry FIFO queue. -/
def enqueue {n : Nat} (i : Fin n) : ForkQueue n → ForkQueue n
  | .empty => .one i
  | .one a => if i = a then .one a else .two a i
  | .two a b => .two a b

/-- Atomic head removal (FIFO pop) on a two-entry FIFO queue. -/
def dequeue {n : Nat} : ForkQueue n → ForkQueue n
  | .empty => .empty
  | .one _ => .empty
  | .two _ b => .one b

theorem length_eq_toList_length {n : Nat} (q : ForkQueue n) :
    q.length = q.toList.length := by
  cases q <;> rfl

theorem length_le_two {n : Nat} (q : ForkQueue n) : q.length ≤ 2 := by
  cases q <;> simp [length]

theorem toList_length_le_two {n : Nat} (q : ForkQueue n) : q.toList.length ≤ 2 := by
  cases q <;> simp [toList]

theorem mem_iff_mem_toList {n : Nat} (q : ForkQueue n) (i : Fin n) :
    q.mem i ↔ i ∈ q.toList := by
  cases q <;> simp [mem, toList]

theorem noDup_iff_toList_nodup {n : Nat} (q : ForkQueue n) :
    q.noDup ↔ q.toList.Nodup := by
  cases q <;> simp [noDup, toList]

theorem head_eq_toList_head? {n : Nat} (q : ForkQueue n) :
    q.head = q.toList.head? := by
  cases q <;> rfl

theorem toList_dequeue {n : Nat} (q : ForkQueue n) :
    q.dequeue.toList = q.toList.tail := by
  cases q <;> rfl

theorem mem_iff_head_or_second {n : Nat} (q : ForkQueue n) (i : Fin n) :
    q.mem i ↔ q.head = some i ∨ q.second = some i := by
  cases q <;> simp [mem, head, second, eq_comm]

theorem mem_of_head {n : Nat} {q : ForkQueue n} {i : Fin n} (h : q.head = some i) :
    q.mem i :=
  (mem_iff_head_or_second q i).mpr (.inl h)

theorem mem_of_second {n : Nat} {q : ForkQueue n} {i : Fin n} (h : q.second = some i) :
    q.mem i :=
  (mem_iff_head_or_second q i).mpr (.inr h)

theorem eq_two_of_second {n : Nat} {q : ForkQueue n} {i : Fin n} (h : q.second = some i) :
    ∃ j, q = .two j i := by
  cases q with
  | empty => cases h
  | one a => cases h
  | two a b =>
    cases Option.some.inj h
    exact ⟨a, rfl⟩

theorem head_ne_second {n : Nat} {q : ForkQueue n} {i j : Fin n}
    (hnd : q.noDup) (hh : q.head = some i) (hs : q.second = some j) : i ≠ j := by
  cases q with
  | empty => cases hh
  | one a => cases hs
  | two a b =>
    cases Option.some.inj hh
    cases Option.some.inj hs
    exact hnd

theorem not_second_of_head {n : Nat} {q : ForkQueue n} {i : Fin n}
    (hnd : q.noDup) (hh : q.head = some i) : q.second ≠ some i :=
  fun hs => head_ne_second hnd hh hs rfl

theorem not_head_of_second {n : Nat} {q : ForkQueue n} {i : Fin n}
    (hnd : q.noDup) (hs : q.second = some i) : q.head ≠ some i :=
  fun hh => head_ne_second hnd hh hs rfl

theorem enqueue_of_mem {n : Nat} {q : ForkQueue n} {i : Fin n} (hm : q.mem i) :
    q.enqueue i = q := by
  cases q with
  | empty => exact False.elim hm
  | one a =>
    change i = a at hm
    simp [enqueue, hm]
  | two a b => rfl

/-- On any duplicate-free queue containing only incident users of `f`, enqueuing
an absent incident user `i` literally appends `[i]` to `toList`. -/
theorem toList_enqueue_of_not_mem {n : Nat} {f i : Fin n} {q : ForkQueue n}
    (hnd : q.noDup) (hleg : ∀ x, q.mem x → f ∈ dpNeeds n x)
    (hi : f ∈ dpNeeds n i) (hnm : ¬ q.mem i) :
    (q.enqueue i).toList = q.toList ++ [i] := by
  cases q with
  | empty => rfl
  | one a =>
    have hne : i ≠ a := hnm
    simp [enqueue, toList, hne]
  | two a b =>
    have ha : f ∈ dpNeeds n a := hleg a (.inl rfl)
    have hb : f ∈ dpNeeds n b := hleg b (.inr rfl)
    exact False.elim (hnm (incident_user_eq_or ha hb hnd hi))

theorem head_enqueue_eq_some_iff {n : Nat} (q : ForkQueue n) (i : Fin n) :
    (q.enqueue i).head = some i ↔ q = .empty ∨ q.head = some i := by
  cases q with
  | empty => simp [enqueue, head]
  | one a =>
    by_cases h : i = a <;> simp [enqueue, head, h, eq_comm]
  | two a b =>
    simp [enqueue, head]

theorem head_enqueue_of_head {n : Nat} {q : ForkQueue n} {i j : Fin n}
    (hh : q.head = some j) : (q.enqueue i).head = some j := by
  cases q with
  | empty => cases hh
  | one a =>
    have eq := Option.some.inj hh
    subst j
    by_cases h : i = a <;> simp [enqueue, head, h]
  | two a b => exact hh

theorem enqueue_of_head_ne {n : Nat} {f i j : Fin n} {q : ForkQueue n}
    (hnd : q.noDup) (hleg : ∀ x, q.mem x → f ∈ dpNeeds n x)
    (hi : f ∈ dpNeeds n i) (hh : q.head = some j) (hne : i ≠ j) :
    q.enqueue i = .two j i := by
  cases q with
  | empty => cases hh
  | one a =>
    cases Option.some.inj hh
    simp [enqueue, hne]
  | two a b =>
    have eq := Option.some.inj hh
    subst j
    have ha : f ∈ dpNeeds n a := hleg a (.inl rfl)
    have hb : f ∈ dpNeeds n b := hleg b (.inr rfl)
    rcases incident_user_eq_or ha hb hnd hi with rfl | rfl
    · exact (hne rfl).elim
    · rfl

theorem enqueue_preserves_noDup {n : Nat} {q : ForkQueue n} {i : Fin n}
    (hnd : q.noDup) : (q.enqueue i).noDup := by
  cases q with
  | empty => trivial
  | one a =>
    by_cases h : i = a
    · simp [enqueue, noDup, h]
    · simp [enqueue, noDup, h, Ne.symm h]
  | two a b => exact hnd

theorem enqueue_preserves_legal {n : Nat} {f i : Fin n} {q : ForkQueue n}
    (hleg : ∀ x, q.mem x → f ∈ dpNeeds n x) (hi : f ∈ dpNeeds n i) :
    ∀ x, (q.enqueue i).mem x → f ∈ dpNeeds n x := by
  intro x hx
  cases q with
  | empty =>
    cases hx
    exact hi
  | one a =>
    by_cases h : i = a
    · simp [enqueue, mem, h] at hx
      subst x
      exact h ▸ hi
    · simp [enqueue, mem, h] at hx
      rcases hx with rfl | rfl
      · exact hleg x rfl
      · exact hi
  | two a b => exact hleg x hx

theorem mem_of_mem_enqueue_ne {n : Nat} {q : ForkQueue n} {i x : Fin n}
    (hm : (q.enqueue i).mem x) (hne : x ≠ i) : q.mem x := by
  cases q with
  | empty => exact (hne hm).elim
  | one a =>
    by_cases h : i = a
    · simp [enqueue, mem, h] at hm
      exact (hne (hm.trans h.symm)).elim
    · simp [enqueue, mem, h] at hm
      rcases hm with rfl | rfl
      · rfl
      · exact (hne rfl).elim
  | two a b => exact hm

theorem dequeue_preserves_noDup {n : Nat} {q : ForkQueue n} (hnd : q.noDup) :
    q.dequeue.noDup := by
  cases q <;> trivial

theorem dequeue_preserves_legal {n : Nat} {f : Fin n} {q : ForkQueue n}
    (hleg : ∀ x, q.mem x → f ∈ dpNeeds n x) :
    ∀ x, q.dequeue.mem x → f ∈ dpNeeds n x := by
  intro x hx
  cases q with
  | empty => exact False.elim hx
  | one a => exact False.elim hx
  | two a b =>
    change x = b at hx
    exact hleg x (.inr hx)

theorem dequeue_head_eq_second {n : Nat} (q : ForkQueue n) :
    q.dequeue.head = q.second := by
  cases q <;> rfl

theorem dequeue_second_eq_none {n : Nat} (q : ForkQueue n) :
    q.dequeue.second = none := by
  cases q <;> rfl

theorem not_mem_dequeue_of_head {n : Nat} {q : ForkQueue n} {i : Fin n}
    (hnd : q.noDup) (hh : q.head = some i) : ¬ q.dequeue.mem i := by
  cases q with
  | empty => cases hh
  | one a => intro hm; exact hm
  | two a b =>
    cases Option.some.inj hh
    intro hm
    exact hnd hm

theorem mem_of_mem_dequeue {n : Nat} {q : ForkQueue n} {x : Fin n}
    (hm : q.dequeue.mem x) : q.mem x := by
  cases q with
  | empty => exact False.elim hm
  | one a => exact False.elim hm
  | two a b => exact .inr hm

end ForkQueue

/-! ### 4. The `RightLeftDP` Machine and Restricted Access -/

/-- Local program counter of each philosopher in `RightLeftDP` (Lynch §11.3.1, p. 345). -/
inductive PC where
  | rem
  | tryFirst
  | trySecond
  | leaveTry
  | crit
  | resetFirst
  | resetSecond
  | leaveExit
  deriving DecidableEq

/-- Atomic RMW operations on a single fork variable: `poll` and `reset`. -/
inductive ForkOp where
  | poll
  | reset
  deriving DecidableEq

/-- Restricted shared-memory signature for `RightLeftDP` over `dpNeeds n`. -/
@[reducible] def restrictedSig (n : Nat) : RestrictedSignature (dpNeeds n) where
  finiteResources := inferInstance
  Value _ := ForkQueue n
  Proc _ := PC
  User _ := PUnit
  Local _ := PEmpty
  Access _ _ _ := ForkOp
  Private _ := PEmpty

/-- Chapter 9/10 `Signature` induced by `restrictedSig n`. -/
abbrev sig (n : Nat) : Signature n := (restrictedSig n).toSignature

def pollFirstOp {n : Nat} (i : Fin n) : (ports (sig n)).Access i (firstFork i) :=
  ⟨firstFork_mem_dpNeeds i, .poll⟩

def pollSecondOp {n : Nat} (i : Fin n) : (ports (sig n)).Access i (secondFork i) :=
  ⟨secondFork_mem_dpNeeds i, .poll⟩

def resetFirstOp {n : Nat} (i : Fin n) : (ports (sig n)).Access i (firstFork i) :=
  ⟨firstFork_mem_dpNeeds i, .reset⟩

def resetSecondOp {n : Nat} (i : Fin n) : (ports (sig n)).Access i (secondFork i) :=
  ⟨secondFork_mem_dpNeeds i, .reset⟩

/-- Input/output port transition relation of `RightLeftDP`.
Inputs self-loop outside their expected phases for input-enabledness; user guards
enforce matching regions in the closed product. -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → PC → PC → Prop
  | .input, .tryEntry, .rem, q => q = .tryFirst
  | .input, .tryEntry, p, q => q = p
  | .input, .release, .crit, q => q = .resetFirst
  | .input, .release, p, q => q = p
  | .output, .grant, .leaveTry, q => q = .crit
  | .output, .done, .leaveExit, q => q = .rem
  | .output, _, _, _ => False

theorem portStep_tryEntry_iff {p q : PC} :
    portStep (d := .input) .tryEntry p q ↔
      (if p = .rem then q = .tryFirst else q = p) := by
  cases p <;> simp [portStep]

theorem portStep_release_iff {p q : PC} :
    portStep (d := .input) .release p q ↔
      (if p = .crit then q = .resetFirst else q = p) := by
  cases p <;> simp [portStep]

theorem portStep_grant_iff {p q : PC} :
    portStep (d := .output) .grant p q ↔ p = .leaveTry ∧ q = .crit := by
  cases p <;> simp [portStep]

theorem portStep_done_iff {p q : PC} :
    portStep (d := .output) .done p q ↔ p = .leaveExit ∧ q = .rem := by
  cases p <;> simp [portStep]

/-- Readiness predicate for atomic RMW operations on a single fork. -/
def readyStep {n : Nat} (i f : Fin n) : ForkOp → PC → Prop
  | .poll, .tryFirst => f = firstFork i
  | .poll, .trySecond => f = secondFork i
  | .reset, .resetFirst => f = firstFork i
  | .reset, .resetSecond => f = secondFork i
  | _, _ => False

/-- Next `(PC, ForkQueue)` produced by an atomic RMW poll: append self iff absent,
then advance iff self is now at the head of the queue. -/
def pollStep {n : Nat} (i : Fin n) (nextPC stayPC : PC) (v : ForkQueue n) :
    PC × ForkQueue n :=
  let w := v.enqueue i
  if w.head = some i then (nextPC, w) else (stayPC, w)

theorem pollStep_eq_iff {n : Nat} (i : Fin n) (nextPC stayPC : PC)
    (v : ForkQueue n) (q : PC) (w : ForkQueue n) :
    (q, w) = pollStep i nextPC stayPC v ↔
      w = v.enqueue i ∧
      q = (if (v.enqueue i).head = some i then nextPC else stayPC) := by
  unfold pollStep
  dsimp only
  by_cases h : (v.enqueue i).head = some i <;> simp [h, and_comm]

/-- Atomic RMW outcome relation of `RightLeftDP`. -/
def outcomeStep {n : Nat} (i f : Fin n) (op : ForkOp) (p : PC) (v : ForkQueue n)
    (q : PC) (w : ForkQueue n) : Prop :=
  match op, p with
  | .poll, .tryFirst =>
      f = firstFork i ∧ (q, w) = pollStep i .trySecond .tryFirst v
  | .poll, .trySecond =>
      f = secondFork i ∧ (q, w) = pollStep i .leaveTry .trySecond v
  | .reset, .resetFirst =>
      f = firstFork i ∧ q = .resetSecond ∧ w = v.dequeue
  | .reset, .resetSecond =>
      f = secondFork i ∧ q = .leaveExit ∧ w = v.dequeue
  | _, _ => False

/-- The `RightLeftDP` shared-memory algorithm as a Chapter 10 `Machine` over
the restricted Dining Philosophers signature `sig n`. -/
@[reducible] def machine (n : Nat) : Machine (sig n) where
  procStart _ p := p = .rem
  varStart _ v := v = .empty
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨.empty, rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port { _ d } b p q := portStep (d := d) b p q
  localStep a _ _ := nomatch a
  ready {i f} a p := readyStep i f a.op p
  outcome {i f} a p v q w := outcomeStep i f a.op p v q w
  accessTotal := by
    intro i f a p hready v
    rcases a with ⟨_, op⟩
    cases op with
    | poll =>
      cases p with
      | tryFirst =>
        exact ⟨(pollStep i .trySecond .tryFirst v).1,
          (pollStep i .trySecond .tryFirst v).2, hready, rfl⟩
      | trySecond =>
        exact ⟨(pollStep i .leaveTry .trySecond v).1,
          (pollStep i .leaveTry .trySecond v).2, hready, rfl⟩
      | _ => exact False.elim hready
    | reset =>
      cases p with
      | resetFirst => exact ⟨.resetSecond, v.dequeue, hready, rfl, rfl⟩
      | resetSecond => exact ⟨.leaveExit, v.dequeue, hready, rfl, rfl⟩
      | _ => exact False.elim hready
  userPort _ _ _ := True
  privateStep a _ _ := nomatch a
  procInput := by
    intro _ b p
    cases b <;> cases p <;> exact ⟨_, rfl⟩
  userInput _ _ := ⟨PUnit.unit, trivial⟩

/-- `RightLeftDP` satisfies §11.1.4 restricted shared-memory access for `dpNeeds n`. -/
def restrictedAccess (n : Nat) : RestrictedAccess (dpNeeds n) (machine n) :=
  (restrictedSig n).restrictedAccess (machine n)

theorem step_access_mem {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i f : Fin n} {a : (ports (sig n)).Access i f}
    (hstep : (closed (machine n) U).step s ⟨i, .access f a⟩ t) :
    f ∈ dpNeeds n i :=
  (restrictedAccess n).step_access_mem hstep

theorem heap_frame_outside_needs {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i} {y : Fin n}
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) (hout : y ∉ dpNeeds n i) :
    t.1.heap y = s.1.heap y :=
  (restrictedAccess n).heap_frame_outside_needs hstep hout

/-! ### 5. Definitional Step Equations and Unique Controlled Actions -/

theorem step_not_internal {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} (a : (sig n).Local i) :
    ¬ (closed (machine n) U).step s ⟨i, .internal a⟩ t :=
  nomatch a

theorem step_not_user {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} (a : (sig n).Private i) :
    ¬ (closed (machine n) U).step s ⟨i, .user a⟩ t :=
  nomatch a

theorem step_tryEntry_iff {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .port .input .tryEntry⟩ t ↔
      (if s.1.proc i = .rem then t.1.proc i = .tryFirst else t.1.proc i = s.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send .tryEntry (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_input_iff]
  change portStep (d := .input) .tryEntry (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_tryEntry_iff]

theorem step_release_iff {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .port .input .release⟩ t ↔
      (if s.1.proc i = .crit then t.1.proc i = .resetFirst else t.1.proc i = s.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send .release (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_input_iff]
  change portStep (d := .input) .release (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_release_iff]

theorem step_grant_iff {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .port .output .grant⟩ t ↔
      s.1.proc i = .leaveTry ∧
      t.1.proc i = .crit ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive .grant (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_output_iff]
  change portStep (d := .output) .grant (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_grant_iff, and_assoc]

theorem step_done_iff {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .port .output .done⟩ t ↔
      s.1.proc i = .leaveExit ∧
      t.1.proc i = .rem ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive .done (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_output_iff]
  change portStep (d := .output) .done (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_done_iff, and_assoc]

theorem step_pollFirst_iff {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .access (firstFork i) (pollFirstOp i)⟩ t ↔
      s.1.proc i = .tryFirst ∧
      t.1.heap (firstFork i) = (s.1.heap (firstFork i)).enqueue i ∧
      t.1.proc i = (if ((s.1.heap (firstFork i)).enqueue i).head = some i
                    then .trySecond else .tryFirst) ∧
      (∀ y, y ≠ firstFork i → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep i (firstFork i) .poll (s.1.proc i) at hready
    change outcomeStep i (firstFork i) .poll (s.1.proc i)
      (s.1.heap (firstFork i)) (t.1.proc i) (t.1.heap (firstFork i)) at hout
    cases hpc : s.1.proc i with
    | tryFirst =>
      rw [hpc] at hout
      obtain ⟨_, hpoll⟩ := hout
      obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
      exact ⟨rfl, hw, hq, hheap_ne, hproc_ne, huser⟩
    | trySecond =>
      rw [hpc] at hready
      exact (firstFork_ne_secondFork hn i hready).elim
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hw, hq, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep i (firstFork i) .poll (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep i (firstFork i) .poll (s.1.proc i)
        (s.1.heap (firstFork i)) (t.1.proc i) (t.1.heap (firstFork i))
      rw [hpc]
      exact ⟨rfl, (pollStep_eq_iff ..).mpr ⟨hw, hq⟩⟩

theorem step_pollSecond_iff {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .access (secondFork i) (pollSecondOp i)⟩ t ↔
      s.1.proc i = .trySecond ∧
      t.1.heap (secondFork i) = (s.1.heap (secondFork i)).enqueue i ∧
      t.1.proc i = (if ((s.1.heap (secondFork i)).enqueue i).head = some i
                    then .leaveTry else .trySecond) ∧
      (∀ y, y ≠ secondFork i → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep i (secondFork i) .poll (s.1.proc i) at hready
    change outcomeStep i (secondFork i) .poll (s.1.proc i)
      (s.1.heap (secondFork i)) (t.1.proc i) (t.1.heap (secondFork i)) at hout
    cases hpc : s.1.proc i with
    | trySecond =>
      rw [hpc] at hout
      obtain ⟨_, hpoll⟩ := hout
      obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
      exact ⟨rfl, hw, hq, hheap_ne, hproc_ne, huser⟩
    | tryFirst =>
      rw [hpc] at hready
      exact (firstFork_ne_secondFork hn i hready.symm).elim
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hw, hq, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep i (secondFork i) .poll (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep i (secondFork i) .poll (s.1.proc i)
        (s.1.heap (secondFork i)) (t.1.proc i) (t.1.heap (secondFork i))
      rw [hpc]
      exact ⟨rfl, (pollStep_eq_iff ..).mpr ⟨hw, hq⟩⟩

theorem step_resetFirst_iff {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .access (firstFork i) (resetFirstOp i)⟩ t ↔
      s.1.proc i = .resetFirst ∧
      t.1.proc i = .resetSecond ∧
      t.1.heap (firstFork i) = (s.1.heap (firstFork i)).dequeue ∧
      (∀ y, y ≠ firstFork i → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep i (firstFork i) .reset (s.1.proc i) at hready
    change outcomeStep i (firstFork i) .reset (s.1.proc i)
      (s.1.heap (firstFork i)) (t.1.proc i) (t.1.heap (firstFork i)) at hout
    cases hpc : s.1.proc i with
    | resetFirst =>
      rw [hpc] at hout
      obtain ⟨_, hq, hw⟩ := hout
      exact ⟨rfl, hq, hw, hheap_ne, hproc_ne, huser⟩
    | resetSecond =>
      rw [hpc] at hready
      exact (firstFork_ne_secondFork hn i hready).elim
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hq, hw, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep i (firstFork i) .reset (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep i (firstFork i) .reset (s.1.proc i)
        (s.1.heap (firstFork i)) (t.1.proc i) (t.1.heap (firstFork i))
      rw [hpc]
      exact ⟨rfl, hq, hw⟩

theorem step_resetSecond_iff {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} :
    (closed (machine n) U).step s ⟨i, .access (secondFork i) (resetSecondOp i)⟩ t ↔
      s.1.proc i = .resetSecond ∧
      t.1.proc i = .leaveExit ∧
      t.1.heap (secondFork i) = (s.1.heap (secondFork i)).dequeue ∧
      (∀ y, y ≠ secondFork i → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep i (secondFork i) .reset (s.1.proc i) at hready
    change outcomeStep i (secondFork i) .reset (s.1.proc i)
      (s.1.heap (secondFork i)) (t.1.proc i) (t.1.heap (secondFork i)) at hout
    cases hpc : s.1.proc i with
    | resetSecond =>
      rw [hpc] at hout
      obtain ⟨_, hq, hw⟩ := hout
      exact ⟨rfl, hq, hw, hheap_ne, hproc_ne, huser⟩
    | resetFirst =>
      rw [hpc] at hready
      exact (firstFork_ne_secondFork hn i hready.symm).elim
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hq, hw, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep i (secondFork i) .reset (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep i (secondFork i) .reset (s.1.proc i)
        (s.1.heap (secondFork i)) (t.1.proc i) (t.1.heap (secondFork i))
      rw [hpc]
      exact ⟨rfl, hq, hw⟩

theorem owned_step_tryFirst_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .tryFirst) :
    a = ⟨i, .access (firstFork i) (pollFirstOp i)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll =>
      change f = firstFork i at hready
      subst hready
      rfl
    | reset => exact False.elim hready

theorem owned_step_trySecond_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .trySecond) :
    a = ⟨i, .access (secondFork i) (pollSecondOp i)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll =>
      change f = secondFork i at hready
      subst hready
      rfl
    | reset => exact False.elim hready

theorem owned_step_leaveTry_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .leaveTry) :
    a = ⟨i, .port .output .grant⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b with
      | grant => rfl
      | done => exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨_, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop <;> exact False.elim hready

theorem owned_step_resetFirst_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .resetFirst) :
    a = ⟨i, .access (firstFork i) (resetFirstOp i)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll => exact False.elim hready
    | reset =>
      change f = firstFork i at hready
      subst hready
      rfl

theorem owned_step_resetSecond_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .resetSecond) :
    a = ⟨i, .access (secondFork i) (resetSecondOp i)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll => exact False.elim hready
    | reset =>
      change f = secondFork i at hready
      subst hready
      rfl

theorem owned_step_leaveExit_eq {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t)
    (hpc : s.1.proc i = .leaveExit) :
    a = ⟨i, .port .output .done⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b with
      | grant => exact False.elim hport
      | done => rfl
  | internal x => nomatch x
  | user x => nomatch x
  | access f x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨_, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop <;> exact False.elim hready

theorem enabled_iff_active_pc {n : Nat} {U : Collection (sig n)}
    {s : Config U} {i : Fin n} :
    Enabled (machine n) U s i ↔ s.1.proc i ≠ .rem ∧ s.1.proc i ≠ .crit := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases hpc : s.1.proc i with
    | rem =>
      rw [hpc] at hready
      cases op with
      | port d b =>
        cases d with
        | input => exact False.elim hready
        | output =>
          rcases hready with ⟨q, hq⟩
          cases b <;> exact False.elim hq
      | internal a => nomatch a
      | access f a =>
        rcases a with ⟨_, aop⟩
        cases aop <;> exact False.elim hready
      | user a => exact False.elim hready
    | crit =>
      rw [hpc] at hready
      cases op with
      | port d b =>
        cases d with
        | input => exact False.elim hready
        | output =>
          rcases hready with ⟨q, hq⟩
          cases b <;> exact False.elim hq
      | internal a => nomatch a
      | access f a =>
        rcases a with ⟨_, aop⟩
        cases aop <;> exact False.elim hready
      | user a => exact False.elim hready
    | _ => exact ⟨by simp, by simp⟩
  · rintro ⟨hrem, hcrit⟩
    cases hpc : s.1.proc i with
    | rem => exact False.elim (hrem hpc)
    | crit => exact False.elim (hcrit hpc)
    | tryFirst => exact ⟨.access (firstFork i) (pollFirstOp i), rfl⟩
    | trySecond => exact ⟨.access (secondFork i) (pollSecondOp i), rfl⟩
    | leaveTry => exact ⟨.port .output .grant, .crit, rfl⟩
    | resetFirst => exact ⟨.access (firstFork i) (resetFirstOp i), rfl⟩
    | resetSecond => exact ⟨.access (secondFork i) (resetSecondOp i), rfl⟩
    | leaveExit => exact ⟨.port .output .done, .rem, rfl⟩

/-! ### 6. Parametric Reachable Invariant, Safety, Locality, and Enabledness -/

/-- User region corresponding to each philosopher program counter. -/
def expectedRegion : PC → Region
  | .rem => .remainder
  | .tryFirst => .trying
  | .trySecond => .trying
  | .leaveTry => .trying
  | .crit => .critical
  | .resetFirst => .exit
  | .resetSecond => .exit
  | .leaveExit => .exit

theorem expectedRegion_eq_remainder_iff {p : PC} :
    expectedRegion p = .remainder ↔ p = .rem := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_critical_iff {p : PC} :
    expectedRegion p = .critical ↔ p = .crit := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_trying_iff {p : PC} :
    expectedRegion p = .trying ↔ p = .tryFirst ∨ p = .trySecond ∨ p = .leaveTry := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_exit_iff {p : PC} :
    expectedRegion p = .exit ↔ p = .resetFirst ∨ p = .resetSecond ∨ p = .leaveExit := by
  cases p <;> simp [expectedRegion]

theorem active_expectedRegion_iff {p : PC} :
    Active (expectedRegion p) ↔ p ≠ .rem ∧ p ≠ .crit := by
  cases p <;> simp [expectedRegion, Active]

/-- Phases in which philosopher `i` is guaranteed to own (be at the head of) its
stage-`st` fork. Note that in `tryFirst` (resp. `trySecond`), `i` may already be
at the head of its first (resp. second) fork after a neighbor's release without
having executed its advancement poll yet. -/
def holdsStage : ForkStage → PC → Prop
  | .first, .trySecond | .first, .leaveTry | .first, .crit | .first, .resetFirst => True
  | .second, .leaveTry | .second, .crit | .second, .resetFirst | .second, .resetSecond => True
  | _, _ => False

/-- Phases in which philosopher `i` is permitted to appear in its stage-`st` fork queue. -/
def mayQueueStage : ForkStage → PC → Prop
  | .first, .tryFirst | .first, .trySecond | .first, .leaveTry
  | .first, .crit | .first, .resetFirst => True
  | .second, .trySecond | .second, .leaveTry | .second, .crit
  | .second, .resetFirst | .second, .resetSecond => True
  | _, _ => False

theorem holdsStage_imp_mayQueueStage {st : ForkStage} {p : PC} :
    holdsStage st p → mayQueueStage st p := by
  cases st <;> cases p <;> simp [holdsStage, mayQueueStage]

theorem holdsStage_first_iff {p : PC} :
    holdsStage .first p ↔
      p = .trySecond ∨ p = .leaveTry ∨ p = .crit ∨ p = .resetFirst := by
  cases p <;> simp [holdsStage]

theorem holdsStage_second_iff {p : PC} :
    holdsStage .second p ↔
      p = .leaveTry ∨ p = .crit ∨ p = .resetFirst ∨ p = .resetSecond := by
  cases p <;> simp [holdsStage]

theorem mayQueueStage_first_iff {p : PC} :
    mayQueueStage .first p ↔
      p = .tryFirst ∨ p = .trySecond ∨ p = .leaveTry ∨ p = .crit ∨ p = .resetFirst := by
  cases p <;> simp [mayQueueStage]

theorem mayQueueStage_second_iff {p : PC} :
    mayQueueStage .second p ↔
      p = .trySecond ∨ p = .leaveTry ∨ p = .crit ∨ p = .resetFirst ∨ p = .resetSecond := by
  cases p <;> simp [mayQueueStage]

theorem pc_eq_tryFirst_of_mayQueue_not_holds {p : PC}
    (hm : mayQueueStage .first p) (nh : ¬ holdsStage .first p) : p = .tryFirst := by
  cases p <;> simp [mayQueueStage, holdsStage] at hm nh ⊢

theorem pc_eq_trySecond_of_mayQueue_not_holds {p : PC}
    (hm : mayQueueStage .second p) (nh : ¬ holdsStage .second p) : p = .trySecond := by
  cases p <;> simp [mayQueueStage, holdsStage] at hm nh ⊢

/-- Parametric reachable state invariant of `RightLeftDP`:
1. Every fork queue is duplicate-free (and structurally has length ≤ 2).
2. Every entry in fork `f`'s queue is one of the two incident users of `f`.
3. Every philosopher's PC agrees with its user's region.
4. Each owning phase `holdsStage st` places `i` uniquely at the head of `forkOf i st`.
5. Membership of `i` in `forkOf i st` requires `mayQueueStage st`. -/
structure StateInv (n : Nat) (s : SystemState (ports (sig n))) (reg : Fin n → Region) : Prop where
  queueNoDup : ∀ f, (s.heap f).noDup
  queueLegal : ∀ f i, (s.heap f).mem i → f ∈ dpNeeds n i
  regionAgree : ∀ i, reg i = expectedRegion (s.proc i)
  holdsHead : ∀ i st, holdsStage st (s.proc i) → (s.heap (forkOf i st)).head = some i
  memRequiresPhase : ∀ i st, (s.heap (forkOf i st)).mem i → mayQueueStage st (s.proc i)

/-- Reachable configuration invariant for `RightLeftDP` closed with user collection `U`. -/
def Invariant {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  StateInv n s.1 (regionAt U s)

theorem stateInv_init (n : Nat) (s : SystemState (ports (sig n)))
    (hproc : ∀ i, s.proc i = .rem) (hheap : ∀ f, s.heap f = .empty) :
    StateInv n s (fun _ => .remainder) where
  queueNoDup f := by rw [hheap f]; trivial
  queueLegal f i hm := by rw [hheap f] at hm; exact False.elim hm
  regionAgree i := by rw [hproc i]; rfl
  holdsHead i st hh := by rw [hproc i] at hh; cases st <;> exact False.elim hh
  memRequiresPhase i st hm := by rw [hheap] at hm; exact False.elim hm

theorem invariant_init {n : Nat} {U : Collection (sig n)} {s : Config U}
    (hinit : (closed (machine n) U).initial s) : Invariant U s := by
  have hreg : regionAt U s = fun _ => .remainder := by
    funext i
    exact U.remainder (hinit.2 i)
  unfold Invariant
  rw [hreg]
  exact stateInv_init n s.1 hinit.1.1 hinit.1.2

theorem invariant_step {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)}
    (hinv : Invariant U s) (hstep : (closed (machine n) U).step s a t) :
    Invariant U t := by
  rcases a with ⟨i, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := closed_step_port_input_iff.mp hstep
      obtain ⟨hsrc, htgt⟩ := U.sends hsend
      have hreg_i : regionAt U s i = expectedRegion (s.1.proc i) := hinv.regionAgree i
      change portStep (d := .input) b (s.1.proc i) (t.1.proc i) at hport
      cases b with
      | tryEntry =>
        have hpc_i : s.1.proc i = .rem :=
          expectedRegion_eq_remainder_iff.mp (hreg_i.symm.trans hsrc)
        rw [hpc_i] at hport
        change t.1.proc i = .tryFirst at hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f; rw [hheap]; exact hinv.queueNoDup f
        · intro f j hm; rw [hheap] at hm; exact hinv.queueLegal f j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hport]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j; rw [hport] at hh; cases st <;> exact False.elim hh
          · rw [hheap]; rw [hproc_ne j hji] at hh; exact hinv.holdsHead j st hh
        · intro j st hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j
            rw [hport]
            cases st with
            | first => trivial
            | second =>
              have hprev := hinv.memRequiresPhase i .second hm
              rw [hpc_i] at hprev
              exact False.elim hprev
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j st hm
      | release =>
        have hpc_i : s.1.proc i = .crit :=
          expectedRegion_eq_critical_iff.mp (hreg_i.symm.trans hsrc)
        rw [hpc_i] at hport
        change t.1.proc i = .resetFirst at hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f; rw [hheap]; exact hinv.queueNoDup f
        · intro f j hm; rw [hheap] at hm; exact hinv.queueLegal f j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hport]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          rw [hheap]
          by_cases hji : j = i
          · subst j
            apply hinv.holdsHead i st
            rw [hpc_i]
            cases st <;> trivial
          · rw [hproc_ne j hji] at hh; exact hinv.holdsHead j st hh
        · intro j st hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j; rw [hport]; cases st <;> trivial
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j st hm
    | output =>
      obtain ⟨hport, hheap, hproc_ne, hrecv, huser_ne⟩ := closed_step_port_output_iff.mp hstep
      have htgt := U.receives hrecv
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      cases b with
      | grant =>
        obtain ⟨hpc_i, hnext_i⟩ := portStep_grant_iff.mp hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f; rw [hheap]; exact hinv.queueNoDup f
        · intro f j hm; rw [hheap] at hm; exact hinv.queueLegal f j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hnext_i]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          rw [hheap]
          by_cases hji : j = i
          · subst j
            apply hinv.holdsHead i st
            rw [hpc_i]
            cases st <;> trivial
          · rw [hproc_ne j hji] at hh; exact hinv.holdsHead j st hh
        · intro j st hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j; rw [hnext_i]; cases st <;> trivial
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j st hm
      | done =>
        obtain ⟨hpc_i, hnext_i⟩ := portStep_done_iff.mp hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f; rw [hheap]; exact hinv.queueNoDup f
        · intro f j hm; rw [hheap] at hm; exact hinv.queueLegal f j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hnext_i]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j; rw [hnext_i] at hh; cases st <;> exact False.elim hh
          · rw [hheap]; rw [hproc_ne j hji] at hh; exact hinv.holdsHead j st hh
        · intro j st hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j
            have hprev := hinv.memRequiresPhase i st hm
            rw [hpc_i] at hprev
            cases st <;> exact False.elim hprev
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j st hm
  | access f x =>
    obtain ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩ :=
      closed_step_access_iff.mp hstep
    have hreg_eq : ∀ j, regionAt U t j = regionAt U s j := by
      intro j
      by_cases hji : j = i
      · subst j; exact congrArg U.region huser_i
      · exact congrArg U.region (huser_ne j hji)
    rcases x with ⟨hmem_f, aop⟩
    change readyStep i f aop (s.1.proc i) at hready
    change outcomeStep i f aop (s.1.proc i) (s.1.heap f) (t.1.proc i) (t.1.heap f) at hout
    cases aop with
    | poll =>
      cases hpc : s.1.proc i with
      | tryFirst =>
        rw [hpc] at hready hout
        change f = firstFork i at hready
        subst f
        obtain ⟨_, hpoll⟩ := hout
        obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = firstFork i
          · subst g; rw [hw]; exact ForkQueue.enqueue_preserves_noDup (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = firstFork i
          · subst g
            rw [hw] at hm
            exact ForkQueue.enqueue_preserves_legal (hinv.queueLegal _)
              (firstFork_mem_dpNeeds i) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j; rw [hinv.regionAgree i, hpc, hq]; split <;> rfl
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j
            rw [hq] at hh
            split at hh
            · rename_i hhead
              cases st with
              | first =>
                change (t.1.heap (firstFork i)).head = some i
                rw [hw]
                exact hhead
              | second => exact False.elim hh
            · cases st <;> exact False.elim hh
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j st hh
            by_cases hg : forkOf j st = firstFork i
            · rw [hg, hw]
              rw [hg] at hsh
              exact ForkQueue.head_enqueue_of_head hsh
            · rw [hheap_ne _ hg]; exact hsh
        · intro j st hm
          by_cases hji : j = i
          · subst j
            cases st with
            | first => rw [hq]; split <;> trivial
            | second =>
              change (t.1.heap (secondFork i)).mem i at hm
              rw [hheap_ne _ (firstFork_ne_secondFork hn i).symm] at hm
              have hprev := hinv.memRequiresPhase i .second hm
              rw [hpc] at hprev
              exact False.elim hprev
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j st
            by_cases hg : forkOf j st = firstFork i
            · rw [hg, hw] at hm
              rw [hg]
              exact ForkQueue.mem_of_mem_enqueue_ne hm hji
            · rw [hheap_ne _ hg] at hm; exact hm
      | trySecond =>
        rw [hpc] at hready hout
        change f = secondFork i at hready
        subst f
        obtain ⟨_, hpoll⟩ := hout
        obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = secondFork i
          · subst g; rw [hw]; exact ForkQueue.enqueue_preserves_noDup (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = secondFork i
          · subst g
            rw [hw] at hm
            exact ForkQueue.enqueue_preserves_legal (hinv.queueLegal _)
              (secondFork_mem_dpNeeds i) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j; rw [hinv.regionAgree i, hpc, hq]; split <;> rfl
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j
            cases st with
            | first =>
              change (t.1.heap (firstFork i)).head = some i
              rw [hheap_ne _ (firstFork_ne_secondFork hn i)]
              exact hinv.holdsHead i .first (by rw [hpc]; trivial)
            | second =>
              rw [hq] at hh
              split at hh
              · rename_i hhead
                change (t.1.heap (secondFork i)).head = some i
                rw [hw]
                exact hhead
              · exact False.elim hh
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j st hh
            by_cases hg : forkOf j st = secondFork i
            · rw [hg, hw]
              rw [hg] at hsh
              exact ForkQueue.head_enqueue_of_head hsh
            · rw [hheap_ne _ hg]; exact hsh
        · intro j st hm
          by_cases hji : j = i
          · subst j; rw [hq]; cases st <;> split <;> trivial
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j st
            by_cases hg : forkOf j st = secondFork i
            · rw [hg, hw] at hm
              rw [hg]
              exact ForkQueue.mem_of_mem_enqueue_ne hm hji
            · rw [hheap_ne _ hg] at hm; exact hm
      | _ =>
        rw [hpc] at hready
        exact False.elim hready
    | reset =>
      cases hpc : s.1.proc i with
      | resetFirst =>
        rw [hpc] at hready hout
        change f = firstFork i at hready
        subst f
        obtain ⟨_, hq, hw⟩ := hout
        have hhead_i : (s.1.heap (firstFork i)).head = some i :=
          hinv.holdsHead i .first (by rw [hpc]; trivial)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = firstFork i
          · subst g; rw [hw]; exact ForkQueue.dequeue_preserves_noDup (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = firstFork i
          · subst g
            rw [hw] at hm
            exact ForkQueue.dequeue_preserves_legal (hinv.queueLegal _) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j; rw [hinv.regionAgree i, hpc, hq]; rfl
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j
            rw [hq] at hh
            cases st with
            | first => exact False.elim hh
            | second =>
              change (t.1.heap (secondFork i)).head = some i
              rw [hheap_ne _ (firstFork_ne_secondFork hn i).symm]
              exact hinv.holdsHead i .second (by rw [hpc]; trivial)
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j st hh
            have hne : forkOf j st ≠ firstFork i := by
              intro heq
              rw [heq, hhead_i] at hsh
              exact hji (Option.some.inj hsh).symm
            rw [hheap_ne _ hne]
            exact hsh
        · intro j st hm
          by_cases hji : j = i
          · subst j
            rw [hq]
            cases st with
            | first =>
              change (t.1.heap (firstFork i)).mem i at hm
              rw [hw] at hm
              exact False.elim
                (ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup _) hhead_i hm)
            | second => trivial
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j st
            by_cases hg : forkOf j st = firstFork i
            · rw [hg, hw] at hm
              rw [hg]
              exact ForkQueue.mem_of_mem_dequeue hm
            · rw [hheap_ne _ hg] at hm; exact hm
      | resetSecond =>
        rw [hpc] at hready hout
        change f = secondFork i at hready
        subst f
        obtain ⟨_, hq, hw⟩ := hout
        have hhead_i : (s.1.heap (secondFork i)).head = some i :=
          hinv.holdsHead i .second (by rw [hpc]; trivial)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = secondFork i
          · subst g; rw [hw]; exact ForkQueue.dequeue_preserves_noDup (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = secondFork i
          · subst g
            rw [hw] at hm
            exact ForkQueue.dequeue_preserves_legal (hinv.queueLegal _) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j; rw [hinv.regionAgree i, hpc, hq]; rfl
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j st hh
          by_cases hji : j = i
          · subst j; rw [hq] at hh; cases st <;> exact False.elim hh
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j st hh
            have hne : forkOf j st ≠ secondFork i := by
              intro heq
              rw [heq, hhead_i] at hsh
              exact hji (Option.some.inj hsh).symm
            rw [hheap_ne _ hne]
            exact hsh
        · intro j st hm
          by_cases hji : j = i
          · subst j
            cases st with
            | first =>
              change (t.1.heap (firstFork i)).mem i at hm
              rw [hheap_ne _ (firstFork_ne_secondFork hn i)] at hm
              have hprev := hinv.memRequiresPhase i .first hm
              rw [hpc] at hprev
              exact False.elim hprev
            | second =>
              change (t.1.heap (secondFork i)).mem i at hm
              rw [hw] at hm
              exact False.elim
                (ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup _) hhead_i hm)
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j st
            by_cases hg : forkOf j st = secondFork i
            · rw [hg, hw] at hm
              rw [hg]
              exact ForkQueue.mem_of_mem_dequeue hm
            · rw [hheap_ne _ hg] at hm; exact hm
      | _ =>
        rw [hpc] at hready
        exact False.elim hready

/-- Every reachable configuration of `RightLeftDP` satisfies `Invariant U s`. -/
theorem invariant_of_reachable {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s : Config U} (hr : Reachable (machine n) U s) : Invariant U s :=
  invariant_of_reachable_generic (Invariant U)
    (fun _ h => invariant_init h)
    (fun _ _ _ hinv hstep => invariant_step hn hinv hstep)
    hr

/-! #### Invariant Corollaries: Queue Properties, Ownership, and Region Phases -/

namespace Invariant

variable {n : Nat} {U : Collection (sig n)} {s : Config U}

theorem queue_toList_spec (hinv : Invariant U s) (f : Fin n) :
    (s.1.heap f).toList.length ≤ 2 ∧
    (s.1.heap f).toList.Nodup ∧
    ∀ i ∈ (s.1.heap f).toList, f ∈ dpNeeds n i :=
  ⟨(s.1.heap f).toList_length_le_two,
   (ForkQueue.noDup_iff_toList_nodup _).mp (hinv.queueNoDup f),
   fun i hi => hinv.queueLegal f i ((ForkQueue.mem_iff_mem_toList _ i).mpr hi)⟩

theorem head_unique {f i j : Fin n}
    (hi : (s.1.heap f).head = some i) (hj : (s.1.heap f).head = some j) : i = j :=
  Option.some.inj (hi.symm.trans hj)

theorem not_mem_of_not_mayQueue (hinv : Invariant U s) {i : Fin n}
    (h1 : ¬ mayQueueStage .first (s.1.proc i))
    (h2 : ¬ mayQueueStage .second (s.1.proc i)) (f : Fin n) :
    ¬ (s.1.heap f).mem i := by
  intro hm
  have hneed := hinv.queueLegal f i hm
  rcases (mem_dpNeeds_iff i f).mp hneed with rfl | rfl
  · exact h1 (hinv.memRequiresPhase i .first hm)
  · exact h2 (hinv.memRequiresPhase i .second hm)

theorem rem_not_mem (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .rem) (f : Fin n) : ¬ (s.1.heap f).mem i :=
  hinv.not_mem_of_not_mayQueue (by rw [hpc]; exact id) (by rw [hpc]; exact id) f

theorem leaveExit_not_mem (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .leaveExit) (f : Fin n) : ¬ (s.1.heap f).mem i :=
  hinv.not_mem_of_not_mayQueue (by rw [hpc]; exact id) (by rw [hpc]; exact id) f

theorem tryFirst_not_mem_second (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .tryFirst) : ¬ (s.1.heap (secondFork i)).mem i := by
  intro hm
  have h := hinv.memRequiresPhase i .second hm
  rw [hpc] at h
  exact h

theorem resetSecond_not_mem_first (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .resetSecond) : ¬ (s.1.heap (firstFork i)).mem i := by
  intro hm
  have h := hinv.memRequiresPhase i .first hm
  rw [hpc] at h
  exact h

theorem trySecond_holds_first (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .trySecond) : (s.1.heap (firstFork i)).head = some i :=
  hinv.holdsHead i .first (by rw [hpc]; trivial)

theorem holds_both_of_phase (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .leaveTry ∨ s.1.proc i = .crit ∨ s.1.proc i = .resetFirst) :
    ∀ f ∈ dpNeeds n i, (s.1.heap f).head = some i := by
  intro f hf
  rcases (mem_dpNeeds_iff i f).mp hf with rfl | rfl
  · apply hinv.holdsHead i .first
    rcases hpc with h | h | h <;> rw [h] <;> trivial
  · apply hinv.holdsHead i .second
    rcases hpc with h | h | h <;> rw [h] <;> trivial

theorem resetSecond_holds_second (hinv : Invariant U s) {i : Fin n}
    (hpc : s.1.proc i = .resetSecond) : (s.1.heap (secondFork i)).head = some i :=
  hinv.holdsHead i .second (by rw [hpc]; trivial)

theorem no_overlap_holding_both (hinv : Invariant U s) {i j : Fin n}
    (hi : s.1.proc i = .leaveTry ∨ s.1.proc i = .crit ∨ s.1.proc i = .resetFirst)
    (hj : s.1.proc j = .leaveTry ∨ s.1.proc j = .crit ∨ s.1.proc j = .resetFirst) :
    ¬ Overlap (dpNeeds n) i j := by
  rintro ⟨hne, f, hfi, hfj⟩
  have h1 := hinv.holds_both_of_phase hi f hfi
  have h2 := hinv.holds_both_of_phase hj f hfj
  exact hne (head_unique h1 h2)

end Invariant

/-! #### Reachable Well-Formedness, Quiescence, Exclusion, and Active Enabledness -/

/-- Reachable output well-formedness of `RightLeftDP`. -/
theorem wellFormed {n : Nat} (hn : 2 ≤ n) (U : Collection (sig n)) :
    WellFormed (machine n) U := by
  intro s hr i b t hstep
  have hinv := invariant_of_reachable hn hr
  have hport := (closed_step_port_output_iff.mp hstep).1
  change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
  rw [hinv.regionAgree i]
  cases b with
  | grant =>
    rw [(portStep_grant_iff.mp hport).1]
    rfl
  | done =>
    rw [(portStep_done_iff.mp hport).1]
    rfl

/-- Reachable quiescence of `RightLeftDP`: processes in `remainder` or `critical`
have no enabled controlled action. -/
theorem quiescent {n : Nat} (hn : 2 ≤ n) (U : Collection (sig n)) :
    Quiescent (machine n) U := by
  intro s hr i hnotAct hen
  have hinv := invariant_of_reachable hn hr
  rw [enabled_iff_active_pc] at hen
  rw [hinv.regionAgree i, active_expectedRegion_iff] at hnotAct
  exact hnotAct hen

/-- Generalized exclusion for `RightLeftDP` under `needsExclusion (dpNeeds n)`:
no two overlapping (neighboring) philosophers are simultaneously critical. -/
theorem exclusion {n : Nat} (hn : 2 ≤ n) (U : Collection (sig n)) :
    Exclusion (needsExclusion (dpNeeds n)) (machine n) U := by
  intro s hr
  have hinv := invariant_of_reachable hn hr
  rw [needsExclusion_safe_iff]
  intro i hi j hj hov
  rw [mem_criticalUsers] at hi hj
  have hpi : s.1.proc i = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree i).symm.trans hi)
  have hpj : s.1.proc j = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree j).symm.trans hj)
  exact hinv.no_overlap_holding_both
    (by rw [hpi]; exact .inr (.inl rfl))
    (by rw [hpj]; exact .inr (.inl rfl))
    hov

/-- On every reachable state, a philosopher is enabled iff its user is active
(`trying` or `exit`). -/
theorem enabled_iff_active_of_reachable {n : Nat} (hn : 2 ≤ n)
    {U : Collection (sig n)} {s : Config U}
    (hr : Reachable (machine n) U s) (i : Fin n) :
    Enabled (machine n) U s i ↔ Active (regionAt U s i) := by
  have hinv := invariant_of_reachable hn hr
  rw [enabled_iff_active_pc, hinv.regionAgree i, active_expectedRegion_iff]

/-- Every active process is enabled on every reachable state of `RightLeftDP`. -/
theorem active_enabled {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s : Config U} (hr : Reachable (machine n) U s) {i : Fin n}
    (hact : Active (regionAt U s i)) :
    Enabled (machine n) U s i :=
  (enabled_iff_active_of_reachable hn hr i).mpr hact

/-! ### 7. Reachable Step Effects, Head Persistence, FIFO Handoff, and Two-Edge Wait -/

theorem step_tryEntry_of_invariant {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s ⟨i, .port .input .tryEntry⟩ t) :
    s.1.proc i = .rem ∧
    t.1.proc i = .tryFirst ∧
    t.1.heap = s.1.heap ∧
    (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
    regionAt U s i = .remainder ∧
    regionAt U t i = .trying ∧
    (∀ j, j ≠ i → t.2 j = s.2 j) := by
  obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := step_tryEntry_iff.mp hstep
  obtain ⟨hsrc, htgt⟩ := U.sends hsend
  have hpc : s.1.proc i = .rem :=
    expectedRegion_eq_remainder_iff.mp ((hinv.regionAgree i).symm.trans hsrc)
  simp [hpc] at hport
  exact ⟨hpc, hport, hheap, hproc_ne, hsrc, htgt, huser_ne⟩

theorem step_release_of_invariant {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s ⟨i, .port .input .release⟩ t) :
    s.1.proc i = .crit ∧
    t.1.proc i = .resetFirst ∧
    t.1.heap = s.1.heap ∧
    (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
    regionAt U s i = .critical ∧
    regionAt U t i = .exit ∧
    (∀ j, j ≠ i → t.2 j = s.2 j) := by
  obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := step_release_iff.mp hstep
  obtain ⟨hsrc, htgt⟩ := U.sends hsend
  have hpc : s.1.proc i = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree i).symm.trans hsrc)
  simp [hpc] at hport
  exact ⟨hpc, hport, hheap, hproc_ne, hsrc, htgt, huser_ne⟩

/-! #### Atomic Poll and Reset Effects -/

theorem pollFirst_advances_of_head {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hpc : s.1.proc i = .tryFirst)
    (hhead : (s.1.heap (firstFork i)).head = some i)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .trySecond ∧ t.1.heap (firstFork i) = s.1.heap (firstFork i) := by
  have ha := owned_step_tryFirst_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollFirst_iff hn).mp hstep
  have henq : (s.1.heap (firstFork i)).enqueue i = s.1.heap (firstFork i) :=
    ForkQueue.enqueue_of_mem (ForkQueue.mem_of_head hhead)
  rw [henq] at hw hq
  simp only [hhead, ↓reduceIte] at hq
  exact ⟨hq, hw⟩

theorem pollFirst_advances_of_empty {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hpc : s.1.proc i = .tryFirst)
    (hempty : s.1.heap (firstFork i) = .empty)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .trySecond ∧ t.1.heap (firstFork i) = .one i := by
  have ha := owned_step_tryFirst_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollFirst_iff hn).mp hstep
  rw [hempty] at hw hq
  exact ⟨by simpa [ForkQueue.enqueue, ForkQueue.head] using hq, hw⟩

theorem pollFirst_enqueues_behind {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i j : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .tryFirst)
    (hhead : (s.1.heap (firstFork i)).head = some j) (hne : i ≠ j)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .tryFirst ∧ t.1.heap (firstFork i) = .two j i := by
  have ha := owned_step_tryFirst_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollFirst_iff hn).mp hstep
  have henq : (s.1.heap (firstFork i)).enqueue i = .two j i :=
    ForkQueue.enqueue_of_head_ne (hinv.queueNoDup _) (hinv.queueLegal _)
      (firstFork_mem_dpNeeds i) hhead hne
  rw [henq] at hw hq
  have hne' : ¬ (ForkQueue.two j i).head = some i := fun h => hne (Option.some.inj h).symm
  simp only [hne', ↓reduceIte] at hq
  exact ⟨hq, hw⟩

theorem pollFirst_effect {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .tryFirst)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    (t.1.proc i = .trySecond ∧ (t.1.heap (firstFork i)).head = some i) ∨
    (t.1.proc i = .tryFirst ∧ ∃ j, j ≠ i ∧ t.1.heap (firstFork i) = .two j i) := by
  cases hq : s.1.heap (firstFork i) with
  | empty =>
    obtain ⟨hp, hw⟩ := pollFirst_advances_of_empty hn hpc hq howned hstep
    exact .inl ⟨hp, by rw [hw]; rfl⟩
  | one j =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hw⟩ := pollFirst_advances_of_head hn hpc (by rw [hq]; rfl) howned hstep
      exact .inl ⟨hp, by rw [hw, hq]; rfl⟩
    · obtain ⟨hp, hw⟩ :=
        pollFirst_enqueues_behind hn hinv hpc (by rw [hq]; rfl) hij howned hstep
      exact .inr ⟨hp, j, Ne.symm hij, hw⟩
  | two j k =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hw⟩ := pollFirst_advances_of_head hn hpc (by rw [hq]; rfl) howned hstep
      exact .inl ⟨hp, by rw [hw, hq]; rfl⟩
    · obtain ⟨hp, hw⟩ :=
        pollFirst_enqueues_behind hn hinv hpc (by rw [hq]; rfl) hij howned hstep
      exact .inr ⟨hp, j, Ne.symm hij, hw⟩

theorem pollSecond_advances_of_head {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hpc : s.1.proc i = .trySecond)
    (hhead : (s.1.heap (secondFork i)).head = some i)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .leaveTry ∧ t.1.heap (secondFork i) = s.1.heap (secondFork i) := by
  have ha := owned_step_trySecond_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollSecond_iff hn).mp hstep
  have henq : (s.1.heap (secondFork i)).enqueue i = s.1.heap (secondFork i) :=
    ForkQueue.enqueue_of_mem (ForkQueue.mem_of_head hhead)
  rw [henq] at hw hq
  simp only [hhead, ↓reduceIte] at hq
  exact ⟨hq, hw⟩

theorem pollSecond_advances_of_empty {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hpc : s.1.proc i = .trySecond)
    (hempty : s.1.heap (secondFork i) = .empty)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .leaveTry ∧ t.1.heap (secondFork i) = .one i := by
  have ha := owned_step_trySecond_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollSecond_iff hn).mp hstep
  rw [hempty] at hw hq
  exact ⟨by simpa [ForkQueue.enqueue, ForkQueue.head] using hq, hw⟩

theorem pollSecond_enqueues_behind {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i j : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .trySecond)
    (hhead : (s.1.heap (secondFork i)).head = some j) (hne : i ≠ j)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .trySecond ∧ t.1.heap (secondFork i) = .two j i := by
  have ha := owned_step_trySecond_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := (step_pollSecond_iff hn).mp hstep
  have henq : (s.1.heap (secondFork i)).enqueue i = .two j i :=
    ForkQueue.enqueue_of_head_ne (hinv.queueNoDup _) (hinv.queueLegal _)
      (secondFork_mem_dpNeeds i) hhead hne
  rw [henq] at hw hq
  have hne' : ¬ (ForkQueue.two j i).head = some i := fun h => hne (Option.some.inj h).symm
  simp only [hne', ↓reduceIte] at hq
  exact ⟨hq, hw⟩

theorem pollSecond_effect {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .trySecond)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    (t.1.proc i = .leaveTry ∧ (t.1.heap (secondFork i)).head = some i) ∨
    (t.1.proc i = .trySecond ∧ ∃ j, j ≠ i ∧ t.1.heap (secondFork i) = .two j i) := by
  cases hq : s.1.heap (secondFork i) with
  | empty =>
    obtain ⟨hp, hw⟩ := pollSecond_advances_of_empty hn hpc hq howned hstep
    exact .inl ⟨hp, by rw [hw]; rfl⟩
  | one j =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hw⟩ := pollSecond_advances_of_head hn hpc (by rw [hq]; rfl) howned hstep
      exact .inl ⟨hp, by rw [hw, hq]; rfl⟩
    · obtain ⟨hp, hw⟩ :=
        pollSecond_enqueues_behind hn hinv hpc (by rw [hq]; rfl) hij howned hstep
      exact .inr ⟨hp, j, Ne.symm hij, hw⟩
  | two j k =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hw⟩ := pollSecond_advances_of_head hn hpc (by rw [hq]; rfl) howned hstep
      exact .inl ⟨hp, by rw [hw, hq]; rfl⟩
    · obtain ⟨hp, hw⟩ :=
        pollSecond_enqueues_behind hn hinv hpc (by rw [hq]; rfl) hij howned hstep
      exact .inr ⟨hp, j, Ne.symm hij, hw⟩

theorem resetFirst_effect {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .resetFirst)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .resetSecond ∧
    (s.1.heap (firstFork i)).head = some i ∧
    t.1.heap (firstFork i) = (s.1.heap (firstFork i)).dequeue ∧
    (t.1.heap (firstFork i)).head = (s.1.heap (firstFork i)).second ∧
    ¬ (t.1.heap (firstFork i)).mem i := by
  have ha := owned_step_resetFirst_eq howned hstep hpc
  subst ha
  obtain ⟨_, hq, hw, _, _, _⟩ := (step_resetFirst_iff hn).mp hstep
  have hhead : (s.1.heap (firstFork i)).head = some i :=
    hinv.holdsHead i .first (by rw [hpc]; trivial)
  refine ⟨hq, hhead, hw, ?_, ?_⟩
  · rw [hw]; exact ForkQueue.dequeue_head_eq_second _
  · rw [hw]; exact ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup _) hhead

theorem resetSecond_effect {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hinv : Invariant U s) (hpc : s.1.proc i = .resetSecond)
    (howned : Owned i a) (hstep : (closed (machine n) U).step s a t) :
    t.1.proc i = .leaveExit ∧
    (s.1.heap (secondFork i)).head = some i ∧
    t.1.heap (secondFork i) = (s.1.heap (secondFork i)).dequeue ∧
    (t.1.heap (secondFork i)).head = (s.1.heap (secondFork i)).second ∧
    ¬ (t.1.heap (secondFork i)).mem i := by
  have ha := owned_step_resetSecond_eq howned hstep hpc
  subst ha
  obtain ⟨_, hq, hw, _, _, _⟩ := (step_resetSecond_iff hn).mp hstep
  have hhead : (s.1.heap (secondFork i)).head = some i :=
    hinv.holdsHead i .second (by rw [hpc]; trivial)
  refine ⟨hq, hhead, hw, ?_, ?_⟩
  · rw [hw]; exact ForkQueue.dequeue_head_eq_second _
  · rw [hw]; exact ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup _) hhead

/-! #### Head Persistence and Waiter Persistence / FIFO Handoff -/

/-- Head persistence: on any reachable state, the head `i` of fork `f` remains
head of `f` after any step unless `i` itself removes itself by resetting `f`. -/
theorem head_persists_or_reset {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {f i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hhead : (s.1.heap f).head = some i) :
    (t.1.heap f).head = some i ∨
      (a.1 = i ∧
        ((f = firstFork i ∧ s.1.proc i = .resetFirst ∧ t.1.proc i = .resetSecond ∧
            a = ⟨i, .access (firstFork i) (resetFirstOp i)⟩) ∨
         (f = secondFork i ∧ s.1.proc i = .resetSecond ∧ t.1.proc i = .leaveExit ∧
            a = ⟨i, .access (secondFork i) (resetSecondOp i)⟩)) ∧
        t.1.heap f = (s.1.heap f).dequeue ∧
        ¬ (t.1.heap f).mem i) := by
  rcases a with ⟨k, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      have hheap := (closed_step_port_input_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hhead)
    | output =>
      have hheap := (closed_step_port_output_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hhead)
  | access g x =>
    obtain ⟨hready, hout, hheap_ne, _, _, _⟩ := closed_step_access_iff.mp hstep
    by_cases hgf : g = f
    · subst g
      rcases x with ⟨hmem_f, aop⟩
      change readyStep k f aop (s.1.proc k) at hready
      change outcomeStep k f aop (s.1.proc k) (s.1.heap f) (t.1.proc k) (t.1.heap f) at hout
      cases aop with
      | poll =>
        cases hpc : s.1.proc k with
        | tryFirst =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          exact .inl (by rw [hw]; exact ForkQueue.head_enqueue_of_head hhead)
        | trySecond =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          exact .inl (by rw [hw]; exact ForkQueue.head_enqueue_of_head hhead)
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
      | reset =>
        cases hpc : s.1.proc k with
        | resetFirst =>
          rw [hpc] at hready hout
          change f = firstFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .first (by rw [hpc]; trivial)
          have hki : k = i := Option.some.inj (hkhead.symm.trans hhead)
          subst k
          have hnotmem : ¬ (t.1.heap f).mem i := by
            rw [hw]
            exact ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup f) hhead
          refine .inr ⟨rfl, .inl ⟨hready, hpc, hq, ?_⟩, hw, hnotmem⟩
          subst hready
          rfl
        | resetSecond =>
          rw [hpc] at hready hout
          change f = secondFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .second (by rw [hpc]; trivial)
          have hki : k = i := Option.some.inj (hkhead.symm.trans hhead)
          subst k
          have hnotmem : ¬ (t.1.heap f).mem i := by
            rw [hw]
            exact ForkQueue.not_mem_dequeue_of_head (hinv.queueNoDup f) hhead
          refine .inr ⟨rfl, .inr ⟨hready, hpc, hq, ?_⟩, hw, hnotmem⟩
          subst hready
          rfl
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
    · exact .inl (by rw [hheap_ne f (Ne.symm hgf)]; exact hhead)

/-- Waiter persistence and FIFO handoff: an enqueued waiter `i` behind head `j`
(`s.1.heap f = .two j i`) remains waiting unchanged until head `j` resets `f`,
which promotes `i` to head (`t.1.heap f = .one i`). -/
theorem waiter_persists_or_promoted {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {f j i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hwait : s.1.heap f = .two j i) :
    t.1.heap f = .two j i ∨
      (a.1 = j ∧
        ((f = firstFork j ∧ s.1.proc j = .resetFirst ∧ t.1.proc j = .resetSecond ∧
            a = ⟨j, .access (firstFork j) (resetFirstOp j)⟩) ∨
         (f = secondFork j ∧ s.1.proc j = .resetSecond ∧ t.1.proc j = .leaveExit ∧
            a = ⟨j, .access (secondFork j) (resetSecondOp j)⟩)) ∧
        t.1.heap f = .one i) := by
  rcases a with ⟨k, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      have hheap := (closed_step_port_input_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hwait)
    | output =>
      have hheap := (closed_step_port_output_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hwait)
  | access g x =>
    obtain ⟨hready, hout, hheap_ne, _, _, _⟩ := closed_step_access_iff.mp hstep
    by_cases hgf : g = f
    · subst g
      rcases x with ⟨hmem_f, aop⟩
      change readyStep k f aop (s.1.proc k) at hready
      change outcomeStep k f aop (s.1.proc k) (s.1.heap f) (t.1.proc k) (t.1.heap f) at hout
      cases aop with
      | poll =>
        cases hpc : s.1.proc k with
        | tryFirst =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          rw [hwait] at hw
          exact .inl hw
        | trySecond =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          rw [hwait] at hw
          exact .inl hw
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
      | reset =>
        cases hpc : s.1.proc k with
        | resetFirst =>
          rw [hpc] at hready hout
          change f = firstFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .first (by rw [hpc]; trivial)
          rw [hwait] at hkhead hw
          have hkj : k = j := Option.some.inj hkhead.symm
          subst k
          refine .inr ⟨rfl, .inl ⟨hready, hpc, hq, ?_⟩, hw⟩
          subst hready
          rfl
        | resetSecond =>
          rw [hpc] at hready hout
          change f = secondFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .second (by rw [hpc]; trivial)
          rw [hwait] at hkhead hw
          have hkj : k = j := Option.some.inj hkhead.symm
          subst k
          refine .inr ⟨rfl, .inr ⟨hready, hpc, hq, ?_⟩, hw⟩
          subst hready
          rfl
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
    · exact .inl (by rw [hheap_ne f (Ne.symm hgf)]; exact hwait)

theorem second_persists_or_promoted {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {f i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hsec : (s.1.heap f).second = some i) :
    ∃ j, j ≠ i ∧ s.1.heap f = .two j i ∧
      (t.1.heap f = .two j i ∨
        (a.1 = j ∧
          ((f = firstFork j ∧ s.1.proc j = .resetFirst ∧ t.1.proc j = .resetSecond ∧
              a = ⟨j, .access (firstFork j) (resetFirstOp j)⟩) ∨
           (f = secondFork j ∧ s.1.proc j = .resetSecond ∧ t.1.proc j = .leaveExit ∧
              a = ⟨j, .access (secondFork j) (resetSecondOp j)⟩)) ∧
          t.1.heap f = .one i)) := by
  obtain ⟨j, hwait⟩ := ForkQueue.eq_two_of_second hsec
  have hne : j ≠ i := by
    have hnd := hinv.queueNoDup f
    rw [hwait] at hnd
    exact hnd
  exact ⟨j, hne, hwait, waiter_persists_or_promoted hinv hstep hwait⟩

/-- Only head removal by the incumbent head `j` can promote an enqueued waiter `i`
to the head of fork `f`. -/
theorem promoted_only_by_head_reset {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {f i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hsec : (s.1.heap f).second = some i)
    (hprom : (t.1.heap f).head = some i) :
    ∃ j, j ≠ i ∧ s.1.heap f = .two j i ∧
      a.1 = j ∧
      ((f = firstFork j ∧ s.1.proc j = .resetFirst ∧ t.1.proc j = .resetSecond ∧
          a = ⟨j, .access (firstFork j) (resetFirstOp j)⟩) ∨
       (f = secondFork j ∧ s.1.proc j = .resetSecond ∧ t.1.proc j = .leaveExit ∧
          a = ⟨j, .access (secondFork j) (resetSecondOp j)⟩)) ∧
      t.1.heap f = .one i := by
  obtain ⟨j, hne, hwait, hcase⟩ := second_persists_or_promoted hinv hstep hsec
  rcases hcase with hstay | hreset
  · rw [hstay] at hprom
    exact (hne (Option.some.inj hprom)).elim
  · exact ⟨j, hne, hwait, hreset⟩

/-! #### Even-Ring Two-Edge Wait Hierarchy and Neighbor-Remainder Unblockedness -/

namespace Invariant

variable {n : Nat} {U : Collection (sig n)} {s : Config U}

/-- On an even ring, any head `j` of `firstFork i` also treats that fork as
`firstFork j` and is in one of `{tryFirst, trySecond, leaveTry, crit, resetFirst}`. -/
theorem head_firstFork_phase (heven : 2 ∣ n) (hinv : Invariant U s) {i j : Fin n}
    (hh : (s.1.heap (firstFork i)).head = some j) :
    firstFork j = firstFork i ∧ mayQueueStage .first (s.1.proc j) := by
  have hmem : (s.1.heap (firstFork i)).mem j := ForkQueue.mem_of_head hh
  have hneed : firstFork i ∈ dpNeeds n j := hinv.queueLegal _ j hmem
  have hsame : firstFork i = firstFork j :=
    ((same_category_at_fork heven (firstFork_mem_dpNeeds i) hneed).1).mp rfl
  refine ⟨hsame.symm, ?_⟩
  rw [hsame] at hmem
  exact hinv.memRequiresPhase j .first hmem

/-- On an even ring, any head `j` of `secondFork i` also treats that fork as
`secondFork j` and is in one of `{trySecond, leaveTry, crit, resetFirst, resetSecond}`
(never in `tryFirst`, hence never waiting on any other fork). -/
theorem head_secondFork_phase (heven : 2 ∣ n) (hinv : Invariant U s) {i j : Fin n}
    (hh : (s.1.heap (secondFork i)).head = some j) :
    secondFork j = secondFork i ∧ mayQueueStage .second (s.1.proc j) := by
  have hmem : (s.1.heap (secondFork i)).mem j := ForkQueue.mem_of_head hh
  have hneed : secondFork i ∈ dpNeeds n j := hinv.queueLegal _ j hmem
  have hsame : secondFork i = secondFork j :=
    ((same_category_at_fork heven (secondFork_mem_dpNeeds i) hneed).2).mp rfl
  refine ⟨hsame.symm, ?_⟩
  rw [hsame] at hmem
  exact hinv.memRequiresPhase j .second hmem

/-- Any waiter `j` in the second slot of `firstFork i` must be in `tryFirst`. -/
theorem waiter_firstFork_pc (heven : 2 ∣ n) (hinv : Invariant U s) {i j : Fin n}
    (hs : (s.1.heap (firstFork i)).second = some j) :
    firstFork j = firstFork i ∧ s.1.proc j = .tryFirst := by
  have hmem : (s.1.heap (firstFork i)).mem j := ForkQueue.mem_of_second hs
  have hneed : firstFork i ∈ dpNeeds n j := hinv.queueLegal _ j hmem
  have hsame : firstFork i = firstFork j :=
    ((same_category_at_fork heven (firstFork_mem_dpNeeds i) hneed).1).mp rfl
  have hnh : (s.1.heap (firstFork j)).head ≠ some j := by
    rw [← hsame]
    exact ForkQueue.not_head_of_second (hinv.queueNoDup _) hs
  have hm : mayQueueStage .first (s.1.proc j) := by
    rw [hsame] at hmem
    exact hinv.memRequiresPhase j .first hmem
  have nh : ¬ holdsStage .first (s.1.proc j) := fun hh => hnh (hinv.holdsHead j .first hh)
  exact ⟨hsame.symm, pc_eq_tryFirst_of_mayQueue_not_holds hm nh⟩

/-- Any waiter `j` in the second slot of `secondFork i` must be in `trySecond`. -/
theorem waiter_secondFork_pc (heven : 2 ∣ n) (hinv : Invariant U s) {i j : Fin n}
    (hs : (s.1.heap (secondFork i)).second = some j) :
    secondFork j = secondFork i ∧ s.1.proc j = .trySecond := by
  have hmem : (s.1.heap (secondFork i)).mem j := ForkQueue.mem_of_second hs
  have hneed : secondFork i ∈ dpNeeds n j := hinv.queueLegal _ j hmem
  have hsame : secondFork i = secondFork j :=
    ((same_category_at_fork heven (secondFork_mem_dpNeeds i) hneed).2).mp rfl
  have hnh : (s.1.heap (secondFork j)).head ≠ some j := by
    rw [← hsame]
    exact ForkQueue.not_head_of_second (hinv.queueNoDup _) hs
  have hm : mayQueueStage .second (s.1.proc j) := by
    rw [hsame] at hmem
    exact hinv.memRequiresPhase j .second hmem
  have nh : ¬ holdsStage .second (s.1.proc j) := fun hh => hnh (hinv.holdsHead j .second hh)
  exact ⟨hsame.symm, pc_eq_trySecond_of_mayQueue_not_holds hm nh⟩

/-- When every overlapping neighbor of `i` is in `remainder`, no other process
appears in either fork needed by `i`, so both forks are either empty or already
headed by `i` (supporting `IndependentProgress`). -/
theorem no_other_in_forks_of_neighbors_rem (hinv : Invariant U s) {i : Fin n}
    (hrem : ∀ j, Overlap (dpNeeds n) i j → regionAt U s j = .remainder) :
    ∀ f ∈ dpNeeds n i, ∀ j, j ≠ i → ¬ (s.1.heap f).mem j := by
  intro f hf j hne hmem
  have hfj : f ∈ dpNeeds n j := hinv.queueLegal f j hmem
  have hreg_j : regionAt U s j = .remainder := hrem j ⟨hne.symm, f, hf, hfj⟩
  have hpc_j : s.1.proc j = .rem :=
    expectedRegion_eq_remainder_iff.mp ((hinv.regionAgree j).symm.trans hreg_j)
  exact hinv.rem_not_mem hpc_j f hmem

theorem forks_unblocked_of_neighbors_rem (hinv : Invariant U s) {i : Fin n}
    (hrem : ∀ j, Overlap (dpNeeds n) i j → regionAt U s j = .remainder) :
    ∀ f ∈ dpNeeds n i, s.1.heap f = .empty ∨ (s.1.heap f).head = some i := by
  intro f hf
  have hno := hinv.no_other_in_forks_of_neighbors_rem hrem f hf
  cases hq : s.1.heap f with
  | empty => exact .inl rfl
  | one a =>
    by_cases hai : a = i
    · subst a; exact .inr rfl
    · exact False.elim (hno a hai (by rw [hq]; rfl))
  | two a b =>
    by_cases hai : a = i
    · subst a; exact .inr rfl
    · exact False.elim (hno a hai (by rw [hq]; exact .inl rfl))

end Invariant

end DistributedAlgorithms.ResourceAllocation.RightLeftDP
