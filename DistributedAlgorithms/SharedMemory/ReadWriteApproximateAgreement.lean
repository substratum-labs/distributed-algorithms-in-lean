import DistributedAlgorithms.SharedMemory.ApproximateAgreementSpec
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import Mathlib.Data.Finset.Max

/-! A phased approximate agreement algorithm over single-writer registers. -/

namespace DistributedAlgorithms.SharedMemory.ApproximateAgreement

open ReadWriteWaitFree

/-- The address includes the owner and the phase. Every cell starts empty. -/
abbrev Address (n : Nat) := Fin n × Nat

/-- Each complete phase has one write, three collects, and a local check.
The third collect in phase zero is ignored by the decision check. -/
def phaseLength (n : Nat) : Nat := 3 * n + 2

/-- A port's input initializes its estimate. The read journal records only
that port's own observations, indexed by its own local instruction counter. -/
structure Local where
  pc : Nat
  estimate : ℝ
  reads : Nat → Option ℝ
  done : Bool

def initialLocal (input : ℝ) : Local := ⟨0, input, fun _ => none, false⟩

def recordRead (s : Local) (v : Option ℝ) : Local :=
  { s with pc := s.pc + 1, reads := Function.update s.reads s.pc v }

noncomputable def collectValues (n : Nat) (reads : Nat → Option ℝ)
    (start : Nat) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).image (fun j => reads (start + j.val))).erase none
    |>.image (fun v => v.getD 0)

noncomputable def midpoint (values : Finset ℝ) (fallback : ℝ) : ℝ :=
  if h : values.Nonempty then (values.min' h + values.max' h) / 2 else fallback

def currentStart (n r : Nat) : Nat := r * phaseLength n + 1
def nextStart (n r : Nat) : Nat := currentStart n r + n
def previousStart (n r : Nat) : Nat := nextStart n r + n

def checkPc (n r : Nat) : Nat := r * phaseLength n + (3 * n + 1)

/-- Checks every preceding-phase value seen by this port, with half the
shared tolerance reserved for the two sides of the final interval. -/
noncomputable def stopGuard (n : Nat) (ε : ℝ) (s : Local) (r : Nat) : Prop :=
  0 < r ∧
    ∀ v ∈ collectValues n s.reads (previousStart n r), |v - s.estimate| ≤ ε / 2

noncomputable def chooseEstimate (n : Nat) (s : Local) (r : Nat) : ℝ := by
  classical
  exact midpoint (collectValues n s.reads (nextStart n r))
    (midpoint (collectValues n s.reads (currentStart n r)) s.estimate)

/-- Write and read each access exactly one register. The test and arithmetic
use only the actor's local estimate and completed gathers. -/
noncomputable def stepOp {n : Nat} (ε : ℝ) (i : Fin n) (s : Local) :
    Op (Address n) (Option ℝ) Local ℝ := by
  classical
  let r := s.pc / phaseLength n
  let offset := s.pc % phaseLength n
  let advance := { s with pc := s.pc + 1 }
  let record := fun v => { advance with reads := Function.update s.reads s.pc v }
  exact if s.done then .noop s else
    if offset = 0 then
      .write (i, r) (some s.estimate) advance
    else if h : offset - 1 < n then
      .read (⟨offset - 1, h⟩, r) record
    else if h : offset - 1 - n < n then
      .read (⟨offset - 1 - n, h⟩, r + 1) record
    else if h : offset - 1 - n - n < n then
      .read (⟨offset - 1 - n - n, h⟩, r - 1) record
    else if stopGuard n ε s r then
      .decide s.estimate { advance with done := true }
    else .noop { advance with estimate := chooseEstimate n s r }

noncomputable def program (n : Nat) (ε : ℝ) :
    Program n (Address n) (Option ℝ) Local ℝ where
  initState := fun _ => initialLocal
  initHeap := fun _ => none
  stepOp := stepOp ε


theorem mem_collectValues {n start : Nat} {reads : Nat → Option ℝ} {v : ℝ} :
    v ∈ collectValues n reads start ↔ ∃ owner : Fin n, reads (start + owner.val) = some v := by
  classical
  unfold collectValues
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨o, ⟨hne, hread⟩, hv⟩
    cases o with
    | none => exact (hne rfl).elim
    | some x =>
      obtain ⟨i, hi⟩ := hread
      exact ⟨i, hi.trans (congrArg some hv)⟩
  · rintro ⟨i, hi⟩
    exact ⟨some v, ⟨by simp, i, hi⟩, rfl⟩

private theorem phaseLength_pos (n : Nat) : 0 < phaseLength n := by
  unfold phaseLength
  omega

private theorem div_phaseLength_add {n r offset : Nat} (h : offset < phaseLength n) :
    (r * phaseLength n + offset) / phaseLength n = r := by
  rw [Nat.add_comm, Nat.mul_comm r, Nat.add_mul_div_left _ _ (phaseLength_pos n), Nat.div_eq_of_lt h]
  simp

private theorem mod_phaseLength_add {n r offset : Nat} (h : offset < phaseLength n) :
    (r * phaseLength n + offset) % phaseLength n = offset := by
  rw [Nat.add_comm, Nat.mul_comm r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem writeAt_phase {n r : Nat} {ε : ℝ} {i : Fin n} {s : Local}
    (live : s.done = false) (counter : s.pc = r * phaseLength n) :
    stepOp ε i s = .write (i, r) (some s.estimate) {s with pc := s.pc + 1} := by
  have h : 0 < phaseLength n := phaseLength_pos n
  have pc : s.pc = r * phaseLength n + 0 := by simpa using counter
  have div := (congrArg (· / phaseLength n) pc).trans (div_phaseLength_add (r := r) h)
  have mod := (congrArg (· % phaseLength n) pc).trans (mod_phaseLength_add (r := r) h)
  simp [stepOp, live, div, mod]

theorem currentReadAt_phase {n r : Nat} {ε : ℝ} {i j : Fin n} {s : Local}
    (live : s.done = false) (counter : s.pc = currentStart n r + j.val) :
    stepOp ε i s = .read (j, r) (fun v =>
      {s with pc := s.pc + 1, reads := Function.update s.reads s.pc v}) := by
  have hlt : 1 + j.val < phaseLength n := by unfold phaseLength; omega
  have pc : s.pc = r * phaseLength n + (1 + j.val) := by
    unfold currentStart at counter
    omega
  have div := (congrArg (· / phaseLength n) pc).trans (div_phaseLength_add (r := r) hlt)
  have mod := (congrArg (· % phaseLength n) pc).trans (mod_phaseLength_add (r := r) hlt)
  simp [stepOp, live, div, mod, j.isLt]


theorem nextReadAt_phase {n r : Nat} {ε : ℝ} {i j : Fin n} {s : Local}
    (live : s.done = false) (counter : s.pc = nextStart n r + j.val) :
    stepOp ε i s = .read (j, r + 1) (fun v =>
      {s with pc := s.pc + 1, reads := Function.update s.reads s.pc v}) := by
  have hlt : 1 + n + j.val < phaseLength n := by unfold phaseLength; omega
  have pc : s.pc = r * phaseLength n + (1 + n + j.val) := by
    unfold nextStart currentStart at counter
    omega
  have div := (congrArg (· / phaseLength n) pc).trans (div_phaseLength_add (r := r) hlt)
  have mod := (congrArg (· % phaseLength n) pc).trans (mod_phaseLength_add (r := r) hlt)
  have off : 1 + n + j.val - 1 = n + j.val := by omega
  simp [stepOp, live, div, mod, off, j.isLt]

theorem previousReadAt_phase {n r : Nat} {ε : ℝ} {i j : Fin n} {s : Local}
    (live : s.done = false) (counter : s.pc = previousStart n r + j.val) :
    stepOp ε i s = .read (j, r - 1) (fun v =>
      {s with pc := s.pc + 1, reads := Function.update s.reads s.pc v}) := by
  have hlt : 1 + n + n + j.val < phaseLength n := by unfold phaseLength; omega
  have pc : s.pc = r * phaseLength n + (1 + n + n + j.val) := by
    unfold previousStart nextStart currentStart at counter
    omega
  have div := (congrArg (· / phaseLength n) pc).trans (div_phaseLength_add (r := r) hlt)
  have mod := (congrArg (· % phaseLength n) pc).trans (mod_phaseLength_add (r := r) hlt)
  have off : 1 + n + n + j.val - 1 = n + (n + j.val) := by omega
  simp [stepOp, live, div, mod, off, j.isLt]

open Classical in
theorem checkAt_phase {n r : Nat} {ε : ℝ} {i : Fin n} {s : Local}
    (live : s.done = false) (counter : s.pc = r * phaseLength n + (3 * n + 1)) :
    stepOp ε i s = if stopGuard n ε s r then
      .decide s.estimate {s with pc := s.pc + 1, done := true}
      else .noop {s with pc := s.pc + 1, estimate := chooseEstimate n s r} := by
  classical
  have hlt : 3 * n + 1 < phaseLength n := by unfold phaseLength; omega
  have div := (congrArg (· / phaseLength n) counter).trans (div_phaseLength_add (r := r) hlt)
  have mod := (congrArg (· % phaseLength n) counter).trans (mod_phaseLength_add (r := r) hlt)
  have h₁ : ¬ 3 * n < n := by omega
  have h₂ : ¬ 3 * n - n < n := by omega
  have h₃ : ¬ 3 * n - n - n < n := by omega
  simp [stepOp, live, div, mod, h₁, h₂, h₃]


theorem estimate_step_before_check {n r : Nat} {ε : ℝ} (c : Config n (Address n) (Option ℝ) Local)
    (i : Fin n) (lower : r * phaseLength n ≤ (c.locals i).pc)
    (upper : (c.locals i).pc < checkPc n r) :
    (((program n ε).stepConfig c i).locals i).estimate = (c.locals i).estimate := by
  classical
  let s := c.locals i
  change r * phaseLength n ≤ s.pc at lower
  change s.pc < checkPc n r at upper
  let off := s.pc - r * phaseLength n
  have decomposed : s.pc = r * phaseLength n + off := by omega
  have beforeCheck : off < 3 * n + 1 := by
    unfold checkPc at upper
    omega
  have hlt : off < phaseLength n := by unfold phaseLength; omega
  have mod := (congrArg (· % phaseLength n) decomposed).trans (mod_phaseLength_add (r := r) hlt)
  by_cases done : s.done = true
  · simp [Program.stepConfig, program, stepOp, s, done]
  by_cases write : off = 0
  · simp [Program.stepConfig, program, stepOp, s, done, mod, write]
  by_cases current : off - 1 < n
  · simp [Program.stepConfig, program, stepOp, s, done, mod, write, current]
  by_cases next : off - 1 - n < n
  · simp [Program.stepConfig, program, stepOp, s, done, mod, write, current, next]
  have last : off - 1 - n - n < n := by omega
  simp [Program.stepConfig, program, stepOp, s, done, mod, write, current, next, last]


theorem decision_test {n : Nat} {ε v : ℝ} {i : Fin n} {s : Local}
    (dec : (stepOp ε i s).decision? = some v) :
    s.done = false ∧ s.pc = checkPc n (s.pc / phaseLength n) ∧
      s.estimate = v ∧ stopGuard n ε s (s.pc / phaseLength n) := by
  unfold stepOp at dec
  dsimp only at dec
  split at dec
  · cases dec
  · rename_i live
    split at dec
    · cases dec
    · split at dec
      · cases dec
      · rename_i afterCurrent
        split at dec
        · cases dec
        · rename_i afterNext
          split at dec
          · cases dec
          · rename_i afterPrevious
            split at dec
            · rename_i guard
              have upper : s.pc % phaseLength n < 3 * n + 2 := Nat.mod_lt s.pc (phaseLength_pos n)
              have rem : s.pc % phaseLength n = 3 * n + 1 := by omega
              have eq := Nat.mod_add_div s.pc (phaseLength n)
              rw [rem, Nat.add_comm, Nat.mul_comm (phaseLength n)] at eq
              exact ⟨by simpa using live, eq.symm, Option.some.inj dec, guard⟩
            · cases dec

theorem done_step_iff {n : Nat} {ε : ℝ} (c : Config n (Address n) (Option ℝ) Local)
    (i : Fin n) :
    (((program n ε).stepConfig c i).locals i).done = true ↔
      (c.locals i).done = true ∨ ∃ v, (program n ε).stepDecision c i = some v := by
  classical
  rw [Program.stepDecision_eq_op_decision]
  let s := c.locals i
  let off := s.pc % phaseLength n
  by_cases done : s.done = true
  · simp [Program.stepConfig, program, stepOp, Op.decision?, s, done]
  by_cases write : off = 0
  · simp [Program.stepConfig, program, stepOp, Op.decision?, s, off, done, write]
  by_cases current : off - 1 < n
  · simp [Program.stepConfig, program, stepOp, Op.decision?, s, off, done, write, current]
  by_cases next : off - 1 - n < n
  · simp [Program.stepConfig, program, stepOp, Op.decision?, s, off, done, write, current, next]
  by_cases prev : off - 1 - n - n < n
  · simp [Program.stepConfig, program, stepOp, Op.decision?, s, off, done, write, current, next, prev]
  by_cases decide : stopGuard n ε s (s.pc / phaseLength n) <;>
    simp [Program.stepConfig, program, stepOp, Op.decision?, s, off, done, write, current, next,
      prev, decide]

end DistributedAlgorithms.SharedMemory.ApproximateAgreement
