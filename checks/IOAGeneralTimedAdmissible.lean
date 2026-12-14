import DistributedAlgorithms.IOA.GeneralTimedAdmissible
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.GeneralTimed

namespace GeneralTimedAdmissibleChecks

open DistributedAlgorithms.IOA.GeneralTimedAdmissible

/-- A clock with an optional absolute limit and instantaneous signature actions. -/
def clock (bound : Option ℝ) (role : Bool → Role) :
    GeneralTimed.Automaton ℝ Bool where
  role := role
  initial s := s = 0
  initialized := ⟨0, rfl⟩
  discrete s a t := role a ≠ .absent ∧ t = s
  discrete_labeled h := h.1
  delay s d t := 0 < d ∧ t = s + d ∧ ∀ limit ∈ bound, t ≤ limit
  delay_pos h := h.1
  delay_add h₁ h₂ :=
    ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2.1, h₂.2.1], h₂.2.2⟩
  delay_split h pos lt :=
    ⟨_, ⟨pos, rfl, by intro limit mem; linarith [h.2.1, h.2.2 limit mem]⟩,
        ⟨by linarith, by linarith [h.2.1], h.2.2⟩⟩

def sending : Bool → Role := fun _ => .output
def receiving : Bool → Role := fun _ => .input

theorem compatible : GeneralTimed.Compatible (clock none sending) (clock none receiving) := by
  intro a
  simp [clock, sending, receiving]

theorem clock_state_eq_elapsed {bound : Option ℝ} {role : Bool → Role}
    (r : InfiniteRun (clock bound role)) (k : ℕ) :
    r.state k = elapsed r.event k := by
  induction k with
  | zero => exact r.initial
  | succ k ih =>
    have h := r.step k
    cases he : r.event k with
    | act a =>
      rw [he] at h
      change role a ≠ .absent ∧ r.state (k + 1) = r.state k at h
      simp [elapsed, he, Event.duration, h.2, ih]
    | wait d =>
      rw [he] at h
      change 0 < d ∧ r.state (k + 1) = r.state k + d ∧ _ at h
      simp [elapsed, he, Event.duration, h.2.1, ih]

theorem capped_not_admissible {role : Bool → Role}
    (r : InfiniteRun (clock (some 1) role)) : ¬ r.Admissible := by
  intro admissible
  have bounded (k : ℕ) : r.state k ≤ 1 := by
    induction k with
    | zero =>
      have hz : r.state 0 = 0 := r.initial
      rw [hz]
      norm_num
    | succ k ih =>
      have h := r.step k
      cases he : r.event k with
      | act a =>
        rw [he] at h
        change role a ≠ .absent ∧ r.state (k + 1) = r.state k at h
        simpa [h.2] using ih
      | wait d =>
        rw [he] at h
        change 0 < d ∧ r.state (k + 1) = r.state k + d ∧ _ at h
        exact h.2.2 1 (by simp)
  obtain ⟨k, hk⟩ := admissible 1
  rw [← clock_state_eq_elapsed r k] at hk
  exact (not_lt_of_ge (bounded k)) hk

/-- Two shared actions at the same time, followed by forever silent progress. -/
def sharedTrace (n : ℕ) : List (Bool × ℝ) :=
  if n = 0 then [(true, 0), (false, 0)] else []

noncomputable def blockEvents (subdivide : Bool) (n : ℕ) : List (Event Bool) :=
  (if n = 0 then [.act true, .act false] else []) ++
    if subdivide then [.wait (1 / 2), .wait (1 / 2)] else [.wait 1]

theorem block_run {role : Bool → Role} (present : ∀ a, role a ≠ .absent)
    (subdivide : Bool) (n : ℕ) :
    Execution (clock none role) (n : ℝ) (blockEvents subdivide n) ((n + 1 : ℕ) : ℝ) := by
  have advance {s t d : ℝ} (pos : 0 < d) (ht : t = s + d) :
      Step (clock none role) s (.wait d) t :=
    ⟨pos, ht, by simp⟩
  have waits : Execution (clock none role) (n : ℝ)
      (if subdivide then [.wait (1 / 2), .wait (1 / 2)] else [.wait 1])
      ((n + 1 : ℕ) : ℝ) := by
    cases subdivide
    · refine .cons (advance (by norm_num) ?_) (.nil _)
      push_cast
      rfl
    · refine .cons (t := (n : ℝ) + 1 / 2) (advance (by norm_num) rfl)
        (.cons (advance (by norm_num) ?_) (.nil _))
      push_cast
      linarith
  by_cases h : n = 0
  · simp only [blockEvents, ite_eq_left h, List.cons_append, List.nil_append]
    exact GeneralTimed.Execution.cons (event := .act true) ⟨present true, rfl⟩
      (GeneralTimed.Execution.cons (event := .act false) ⟨present false, rfl⟩ waits)
  · simpa [blockEvents, h] using waits

theorem block_observe {role : Bool → Role} (vis : ∀ a, visible role a = true)
    (subdivide : Bool) (n : ℕ) :
    observe role (n : ℝ) (blockEvents subdivide n) =
      (sharedTrace n, ((n + 1 : ℕ) : ℝ)) := by
  by_cases h : n = 0
  · subst n
    cases subdivide <;> norm_num [blockEvents, sharedTrace, observe, vis]
  · cases subdivide
    · simp [blockEvents, sharedTrace, observe, h]
    · simp [blockEvents, sharedTrace, observe, h]
      linarith

theorem sharedTrace_range {n : ℕ} {entry : Bool × ℝ}
    (h : entry ∈ sharedTrace n) : (n : ℝ) ≤ entry.2 ∧ entry.2 < ((n + 1 : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [sharedTrace] at h
    rcases h with he | he <;> subst entry <;> norm_num
  · simp [sharedTrace, hn] at h

theorem sharedTrace_order (n : ℕ) : GeneralTimedTrace.TimedOrdered (sharedTrace n) := by
  by_cases h : n = 0 <;> simp [sharedTrace, h, GeneralTimedTrace.TimedOrdered]

/-- The first real delay crosses an integer boundary without stopping there. -/
noncomputable def coarseRun : InfiniteRun (clock none sending) where
  state k := ((k - 2 : ℕ) : ℝ) * 2
  event k := if k = 0 then .act true else if k = 1 then .act false else .wait 2
  initial := by norm_num [clock]
  step k := by
    by_cases h₀ : k = 0
    · subst k
      simp [Step, clock, sending]
    by_cases h₁ : k = 1
    · subst k
      norm_num [Step, clock, sending]
    have hs : k + 1 - 2 = (k - 2) + 1 := by omega
    simp [h₀, h₁, Step, clock, hs]
    linarith

theorem coarseRun_admissible : coarseRun.Admissible := by
  intro bound
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  refine ⟨n + 2, ?_⟩
  rw [← clock_state_eq_elapsed coarseRun]
  simp [coarseRun]
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

noncomputable def linkedClock {role : Bool → Role} (present : ∀ a, role a ≠ .absent)
    (vis : ∀ a, visible role a = true) (subdivide : Bool) :
    LinkedUnitExecution (clock none role) where
  state n := (n : ℝ)
  events := blockEvents subdivide
  initial := by norm_num [clock]
  exec n := block_run present subdivide n
  endTime n := congrArg Prod.snd (block_observe vis subdivide n)
  strict n entry mem := by
    change entry ∈ (observe role (n : ℝ) (blockEvents subdivide n)).1 at mem
    rw [block_observe vis subdivide n] at mem
    exact (sharedTrace_range mem).2

theorem linkedClock_trace {role : Bool → Role} (present : ∀ a, role a ≠ .absent)
    (vis : ∀ a, visible role a = true) (subdivide : Bool) :
    (linkedClock present vis subdivide).trace = sharedTrace := by
  funext n
  exact congrArg Prod.fst (block_observe vis subdivide n)

theorem realizes_sharedTrace {role : Bool → Role} (present : ∀ a, role a ≠ .absent)
    (vis : ∀ a, visible role a = true) (subdivide : Bool) :
    HasAdmissibleTrace (clock none role) (projectUnitTrace role sharedTrace) := by
  apply (hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace _).2
  refine ⟨linkedClock present vis subdivide, ?_⟩
  rw [linkedClock_trace]
  funext n
  by_cases hn : n = 0 <;>
    simp [projectUnitTrace, GeneralTimedTrace.projectTimedTrace, sharedTrace, hn, vis]

/-- Accept two simultaneous shared actions in trace order, with different delay
subdivisions and an unbounded silent tail. -/
example : HasAdmissibleTrace
    (GeneralTimed.product (clock none sending) (clock none receiving) compatible) sharedTrace := by
  apply (hasAdmissibleTrace_product_iff compatible _).2
  refine ⟨?_, realizes_sharedTrace (by decide) (by decide) false,
    realizes_sharedTrace (by decide) (by decide) true⟩
  intro n
  refine ⟨sharedTrace_order n, ?_, fun _ mem => sharedTrace_range mem⟩
  intro entry _
  change visible (fun a => combinedRole (sending a) (receiving a)) entry.1 = true
  rfl

/-- A finite clock cap rules out all admissible traces, even a silent one. -/
example : ¬ HasAdmissibleTrace (clock (some 1) receiving) (fun _ => []) := by
  rintro ⟨r, hr, _⟩
  exact capped_not_admissible r hr

/-- The same cap rules out the proposed product behavior via its projection. -/
example : ¬ HasAdmissibleTrace
    (GeneralTimed.product (clock none sending) (clock (some 1) receiving)
      (by intro a; simp [clock, sending, receiving])) sharedTrace := by
  let compat : GeneralTimed.Compatible (clock none sending) (clock (some 1) receiving) :=
    by intro a; simp [clock, sending, receiving]
  intro h
  obtain ⟨r, hr, _⟩ := ((hasAdmissibleTrace_product_iff compat _).1 h).2.2
  exact capped_not_admissible r hr

/-- The coarse execution crosses the first cut in the middle of a delay.
Normalization still assigns both actions to the first interval. -/
example : (Normalization.normalizeRun coarseRun coarseRun_admissible).trace 0 =
    [(true, 0), (false, 0)] := by
  rw [Normalization.normalizeRun_trace]
  have passed : ((0 + 1 : ℕ) : ℝ) ≤ elapsed coarseRun.event 3 := by
    rw [← clock_state_eq_elapsed coarseRun]
    norm_num [coarseRun]
  rw [runUnitTrace_eq_prefixObsInRange coarseRun coarseRun_admissible 0 3 passed]
  norm_num [prefixObsInRange, InfiniteRun.observation, elapsed, coarseRun,
    Event.duration, visible, clock, sending]

/-- Time one belongs to the second interval. The product characterization rejects
a proposed observation that puts it in the first interval. -/
example : ¬ HasAdmissibleTrace
    (GeneralTimed.product (clock none sending) (clock none receiving) compatible)
    (fun n => if n = 0 then [(true, 1)] else []) := by
  intro h
  have wellFormed := ((hasAdmissibleTrace_product_iff compatible _).1 h).1
  have invalid := (wellFormed 0).2.2 (true, 1) (by simp)
  norm_num at invalid

#print axioms runUnitTrace_eq_prefixObsInRange
#print axioms Normalization.normalizeRun_trace
#print axioms normalize_flatten_boundedObs
#print axioms Flattening.flattenLinked_admissible
#print axioms Flattening.flattenLinked_unitTrace
#print axioms hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace
#print axioms hasAdmissibleTrace_product_iff
#print axioms project_admissible_left
#print axioms project_admissible_right
#print axioms paste_admissible

end GeneralTimedAdmissibleChecks
