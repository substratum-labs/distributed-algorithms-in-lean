import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.ClosedUserAgreement
import DistributedAlgorithms.SharedMemory.LocalReplay
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Order

/-! Lynch, *Distributed Algorithms*, §9.5, pp. 250–251. Timestamps measure
step opportunities in the shared-memory model, which charges no contention
overhead. The space of a shared variable is specified by its value domain. -/
namespace DistributedAlgorithms.SharedMemory.Complexity

open IOA ClosedUserAgreement
open AtomicFirstAgreement (Action)
open scoped NNReal ENNReal

variable {n : ℕ} {V : Type} {r : Run n V}

/-- Only the algorithm coordinate carries the process deadline. Each user
coordinate keeps its fairness task without a finite time bound. -/
def bounds (ℓ : Duration) : (tasks (n := n) (V := V)).Task → Option Duration
  | ⟨none, _⟩ => some ℓ
  | ⟨some _, _⟩ => none

/-- An enabled process gets a step opportunity by its deadline. The closing
event can be a process step (access or decision) or leave the task disabled. -/
theorem process_opportunity (run : r.IsFairExecution tasks) (ℓ : Duration)
    (T : Path.Clock run (bounds ℓ)) (i : Fin n) (k : ℕ)
    (on : tasks.Enabled ⟨none, i⟩ (r.stateAt k)) :
    ∃ j ≥ k, ∃ a s, r.events.get? j = some (a, s) ∧
      (AtomicFirstAgreement.owner a = some i ∨ ¬ tasks.Enabled ⟨none, i⟩ s) ∧
      T.val (j+1) ≤ T.val k + ℓ.val := by
  obtain ⟨j, after, ⟨a, s, hit, close⟩, due⟩ := T.property.wait ⟨none, i⟩ k ℓ rfl on
  exact ⟨j, after, a, s, hit, close, due⟩

/-- The closed product has finitely many process and user tasks. Half a
process deadline fits twice in every bounded task's waiting interval. -/
theorem clock_nonempty (run : r.IsFairExecution tasks) (ℓ : Duration) :
    Nonempty (Path.Clock run (bounds ℓ)) := by
  let fibers (c : Option (Fin n)) : Fintype ((partition (V := V) c).Task) := by
    cases c with
    | none => exact inferInstanceAs (Fintype (Fin n))
    | some _ => exact inferInstanceAs (Fintype Unit)
  let _ : Fintype (tasks (n := n) (V := V)).Task := Sigma.instFintype
  apply Path.clock_nonempty_of_finite_tasks run (bounds ℓ) ⟨ℓ.val / 2, half_pos ℓ.property⟩
  rintro ⟨_ | i, c⟩ b hit
  · cases hit
    exact (add_halves ℓ.val).le
  · cases hit

/-- Worst event time is the least upper bound of the timestamps assigned to
that occurrence by the clocks of this one fair execution. -/
theorem event_time_isLUB (run : r.IsFairExecution tasks) (ℓ : Duration)
    (e : r.EventOccurrence) :
    IsLUB (Set.range fun T : Path.Clock run (bounds ℓ) => (T.val (e.val+1) : ℝ≥0∞))
      (Path.timeUntil run (bounds ℓ) (clock_nonempty run ℓ) e) :=
  isLUB_iSup

/-- Subtract within each clock, then take the supremum over clocks. -/
theorem elapsed_time_isLUB (run : r.IsFairExecution tasks) (ℓ : Duration)
    (start finish : r.EventOccurrence) :
    IsLUB (Set.range fun T : Path.Clock run (bounds ℓ) =>
        ((T.val (finish.val+1) - T.val (start.val+1) : ℝ≥0) : ℝ≥0∞))
      (Path.timeBetween run (bounds ℓ) (clock_nonempty run ℓ) start finish) :=
  isLUB_iSup

/-- Access events through a boundary, counted on the untimed execution. -/
def accessCount (r : Run n V) : ℕ → ℕ :=
  r.events.count fun e => match e.1 with
    | .access _ => some ()
    | _ => none

private def snapshot (p : AtomicFirstAgreement.State 1 Unit) : State 1 Unit
  | none => p
  | some i => expected (p.proc i)

private abbrev received := AtomicFirstAgreement.receive (AtomicFirstAgreement.start (n := 1)) 0 ()
private abbrev accessed := AtomicFirstAgreement.access received 0
private abbrev decided := AtomicFirstAgreement.finish accessed 0

def exampleEvents : List (Action 1 Unit × State 1 Unit) :=
  [(.init 0 (), snapshot received), (.access 0, snapshot accessed), (.decide 0 (), snapshot decided)]

/-- One user supplies its input, the process accesses the cell, and the user
receives the decision. Each event carries its actual product post-state. -/
def exampleRun : Run 1 Unit := Path.ofList (snapshot AtomicFirstAgreement.start) exampleEvents

theorem example_fair : exampleRun.IsFairExecution tasks := by
  constructor
  · constructor
    · intro c
      cases c <;> rfl
    · intro k a t hit
      have present : familyRole component a ≠ .absent := by
        change system.role a ≠ .absent
        rw [closed_role]
        cases a <;> intro h <;> cases h
      rcases k with _ | _ | _ | k <;> cases hit
      all_goals
        refine ⟨present, ?_⟩
        intro c
        cases c with
        | none =>
          first | exact AtomicFirstAgreement.Step.init ..
                | exact AtomicFirstAgreement.Step.access _ _ rfl
                | exact AtomicFirstAgreement.Step.decide _ _ _ rfl rfl
        | some i =>
          obtain rfl := Subsingleton.elim i 0
          first | rfl | exact ⟨rfl, Or.inl rfl, rfl⟩ | exact ⟨rfl, rfl⟩
  · apply (exampleRun.fair_iff_of_finite tasks (xs := exampleEvents) rfl).2
    rintro ⟨c, task⟩ enabled
    have on := (family_task_enabled_iff compatible partition _ c task).1 enabled
    cases c with
    | none =>
      obtain ⟨a, t, member, st⟩ := on
      change AtomicFirstAgreement.Step decided a t at st
      cases st with
      | init => cases member
      | access i ready | decide i _ ready =>
        obtain rfl := Subsingleton.elim i 0
        cases ready
    | some i =>
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨a, t, member, st⟩ := on
      cases task
      rcases user_member member with ⟨v, rfl⟩ | rfl
      · obtain ⟨_, h | h, _⟩ := st <;> cases h
      · obtain ⟨_, h, _⟩ := st
        cases h

def exampleDeadline : Duration := ⟨2, by norm_num⟩

private noncomputable def exampleTime (d : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | k+1 => k * d

/-- Give init time zero and separate each successive process step by d time
units. The clock beyond the final event is immaterial. -/
noncomputable def exampleClock (d : ℝ≥0) (fits : d ≤ 2) :
    Path.Clock example_fair (bounds exampleDeadline) := by
  refine ⟨exampleTime d, rfl, monotone_nat_of_le_succ ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact zero_le
    | succ k => exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) zero_le
  · intro infinite
    exact (Bool.false_ne_true (infinite 3)).elim
  · rintro ⟨_ | i, task⟩ k b hb on
    · cases hb
      change Fin 1 at task
      obtain rfl := Subsingleton.elim task (0 : Fin 1)
      rcases k with _ | _ | _ | k
      · exact ⟨1, by decide, ⟨_, _, rfl, Or.inl rfl⟩, by simpa [exampleTime, exampleDeadline] using fits⟩
      · exact ⟨1, le_rfl, ⟨_, _, rfl, Or.inl rfl⟩, by simpa [exampleTime, exampleDeadline] using fits⟩
      · refine ⟨2, le_rfl, ⟨_, _, rfl, Or.inl rfl⟩, ?_⟩
        simpa [exampleTime, exampleDeadline, two_mul] using add_le_add_left fits d
      · obtain ⟨T⟩ := clock_nonempty example_fair exampleDeadline
        obtain ⟨j, after, ⟨a, s, hit, _⟩, _⟩ := T.property.wait _ _ _ rfl on
        rw [exampleRun.events.none_of_le (i := 3) rfl (by omega)] at hit
        contradiction
    · cases hb

/-- Timestamp of event k on the example clock (observed for k = 0, 1, 2). -/
theorem exampleClock_stamp (d : ℝ≥0) (fits : d ≤ 2) (k : ℕ) :
    (exampleClock d fits).val (k+1) = k * d := by
  simp [exampleClock, exampleTime]

/-- Measure from input (event 0) through decision (event 2). The very same
three-event execution has one access and admits both elapsed durations. -/
theorem one_access_two_timings :
    accessCount exampleRun 3 = 1 ∧
    ∃ fast slow : Path.Clock example_fair (bounds exampleDeadline),
      fast.val 3 - fast.val 1 = 2 ∧ slow.val 3 - slow.val 1 = 4 := by
  refine ⟨rfl, exampleClock 1 (by norm_num), exampleClock 2 le_rfl, ?_, ?_⟩
  all_goals norm_num [exampleClock_stamp]

/-- The slower clock attains the worst input-to-decision duration on this
particular execution. Each of the two enabled process steps costs at most ℓ. -/
theorem example_elapsed_time :
    Path.timeBetween example_fair (bounds exampleDeadline) (clock_nonempty example_fair exampleDeadline)
      ⟨0, rfl⟩ ⟨2, rfl⟩ = 4 := by
  have lub := elapsed_time_isLUB example_fair exampleDeadline ⟨0, rfl⟩ ⟨2, rfl⟩
  apply le_antisymm
  · apply lub.2
    rintro _ ⟨T, rfl⟩
    have next_due (k : ℕ) (a : Action 1 Unit) (member : AtomicFirstAgreement.owner a = some 0)
        (hit : ∃ s, exampleRun.events.get? k = some (a, s)) : T.val (k+1) ≤ T.val k + 2 := by
      obtain ⟨s, hs⟩ := hit
      have enabled : tasks.Enabled ⟨none, (0 : Fin 1)⟩ (exampleRun.stateAt k) :=
        ⟨a, s, member, example_fair.1.2 k a s hs⟩
      obtain ⟨j, after, _, _, _, _, due⟩ :=
        process_opportunity example_fair exampleDeadline T 0 k enabled
      exact (T.property.mono (Nat.succ_le_succ after)).trans due
    have access := next_due 1 (.access 0) rfl ⟨_, rfl⟩
    have decision := next_due 2 (.decide 0 ()) rfl ⟨_, rfl⟩
    have total : T.val 3 ≤ 4 + T.val 1 := calc
      _ ≤ (T.val 1 + 2) + 2 := decision.trans (add_le_add_left access 2)
      _ = _ := by rw [add_assoc, add_comm (T.val 1)]; norm_num
    exact ENNReal.coe_le_coe.mpr (tsub_le_iff_right.mpr total : T.val 3 - T.val 1 ≤ 4)
  · obtain ⟨_, _, slow, _, span⟩ := one_access_two_timings
    apply lub.1
    exact ⟨slow, by simpa using congrArg (fun d : ℝ≥0 => (d : ℝ≥0∞)) span⟩

/-- Static shared space records the number of names and, at each name, the
cardinality of its value domain. Both components can be infinite. -/
def sharedSpace {Name : Type} (Value : Name → Type) : Cardinal × (Name → Cardinal) :=
  (Cardinal.mk Name, fun x => Cardinal.mk (Value x))

/-- Read the shared declaration from the Chapter 9 model. Neither a process
state nor a heap valuation or execution is an argument. -/
def signatureSpace (M : LocalReplay.Signature n) := sharedSpace M.Value

/-- Vary the number of cells and their individual capacities independently. -/
theorem finite_space (locations values : ℕ) :
    sharedSpace (fun _ : Fin locations => Fin values) =
      ((locations : Cardinal), fun _ => (values : Cardinal)) := by
  simp [sharedSpace]

theorem nat_cell_space : sharedSpace (fun _ : Unit => ℕ) = (1, fun _ => Cardinal.aleph0) := by
  simp [sharedSpace, Cardinal.mk_nat]

end DistributedAlgorithms.SharedMemory.Complexity
