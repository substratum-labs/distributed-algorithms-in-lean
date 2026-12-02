import DistributedAlgorithms.SharedMemory.Complexity
import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

namespace DistributedAlgorithms.SharedMemory.Complexity.Checks

open IOA ClosedUserAgreement
open scoped NNReal ENNReal

/-- The user owns init even though init changes the process's state. The
process owns both access and decide under the same deadline. -/
example (ℓ : Duration) (i : Fin n) (v : V) :
    bounds (V := V) ℓ ⟨none, i⟩ = some ℓ ∧
    bounds (V := V) ℓ ⟨some i, ()⟩ = none ∧
    tasks.member ⟨some i, ()⟩ (.init i v) ∧
    (¬ tasks.member ⟨none, i⟩ (.init i v)) ∧
    tasks.member ⟨none, i⟩ (.access i : AtomicFirstAgreement.Action n V) ∧
    tasks.member ⟨none, i⟩ (.decide i v) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · exact Or.inl (by simp [user, target, userRole])
  · intro h
    cases h

private abbrev input : exampleRun.EventOccurrence := ⟨0, rfl⟩
private abbrev decision : exampleRun.EventOccurrence := ⟨2, rfl⟩

/-- The decision serves the enabled process task without another access. -/
example : tasks.Enabled ⟨none, (0 : Fin 1)⟩ (exampleRun.stateAt 2) ∧
    exampleRun.TaskOccurs tasks ⟨none, (0 : Fin 1)⟩ 2 ∧
    accessCount exampleRun 2 = accessCount exampleRun 3 := by
  obtain ⟨s, hit⟩ : ∃ s, exampleRun.events.get? 2 = some (.decide 0 (), s) := ⟨_, rfl⟩
  exact ⟨⟨.decide 0 (), s, rfl, example_fair.1.2 2 _ s hit⟩, ⟨_, s, hit, rfl⟩, rfl⟩

/-- Lower bounds witnessed by clocks of the actual initialized execution.
The input-to-decision duration uses the same clock at both endpoints. -/
theorem witnessed_times :
    4 ≤ Path.timeUntil example_fair (bounds exampleDeadline)
        (clock_nonempty example_fair exampleDeadline) decision ∧
    4 ≤ Path.timeBetween example_fair (bounds exampleDeadline)
        (clock_nonempty example_fair exampleDeadline) input decision := by
  let T := exampleClock 2 le_rfl
  have stamp : (T.val 3 : ℝ≥0∞) = 4 := by
    norm_num [T, exampleClock_stamp]
  have span : ((T.val 3 - T.val 1 : ℝ≥0) : ℝ≥0∞) = 4 := by
    norm_num [T, exampleClock_stamp]
  exact ⟨(event_time_isLUB example_fair exampleDeadline decision).1 ⟨T, stamp⟩,
    (elapsed_time_isLUB example_fair exampleDeadline input decision).1 ⟨T, span⟩⟩

/-- Hold the number of names fixed and widen a cell. Then hold each cell's
capacity fixed and add a second name. -/
example :
    sharedSpace (fun _ : Fin 1 => Fin 2) = (1, fun _ => 2) ∧
    sharedSpace (fun _ : Fin 1 => Fin 4) = (1, fun _ => 4) ∧
    sharedSpace (fun _ : Fin 2 => Fin 2) = (2, fun _ => 2) :=
  ⟨finite_space 1 2, finite_space 1 4, finite_space 2 2⟩

/-- A heterogeneous heap can contain both a bit and an unbounded counter. -/
example :
    let value : Bool → Type := fun x => if x then ℕ else Bool
    (sharedSpace value).1 = 2 ∧
    (sharedSpace value).2 false = 2 ∧ (sharedSpace value).2 true = Cardinal.aleph0 := by
  simp [sharedSpace, Cardinal.mk_nat]

/-- The split-register declaration has one cell for every process population.
Its empty value is an additional possibility besides the two input bits. -/
example (n : ℕ) : signatureSpace (SplitRegisterAgreement.signature n Bool) =
    (1, fun _ => 3) := by
  change sharedSpace (fun _ : Unit => Option Bool) = _
  simp [sharedSpace]

#print axioms bounds
#print axioms process_opportunity
#print axioms clock_nonempty
#print axioms event_time_isLUB
#print axioms elapsed_time_isLUB
#print axioms accessCount
#print axioms exampleEvents
#print axioms exampleRun
#print axioms exampleDeadline
#print axioms example_fair
#print axioms exampleClock
#print axioms exampleClock_stamp
#print axioms one_access_two_timings
#print axioms example_elapsed_time
#print axioms witnessed_times
#print axioms sharedSpace
#print axioms signatureSpace
#print axioms finite_space
#print axioms nat_cell_space

end DistributedAlgorithms.SharedMemory.Complexity.Checks
