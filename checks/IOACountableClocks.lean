import DistributedAlgorithms.IOA.Pasting

open DistributedAlgorithms.IOA

namespace PastingClockChecks

/-- Component i has one private tick named i. Its poststate records the tick count. -/
def clock (i : Nat) : Automaton Nat Nat where
  role a := if a = i then .internal else .absent
  initial s := s = 0
  step s a t := a = i ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled := by rintro _ _ _ ⟨rfl, _⟩; simp
  input_enabled := by intro s a h; split at h <;> contradiction

theorem clocks_compatible : FamilyCompatible clock where
  pairwise := by
    intro i j ne a
    by_cases hi : a = i <;> by_cases hj : a = j <;> simp_all [clock]
  finite_participation := by
    intro a
    refine ⟨[a], fun i => ?_⟩
    by_cases eq : a = i <;> simp_all [clock, eq_comm]

def ticks (i : Nat) : Path Nat Nat :=
  ⟨0, Word.ofStream (fun n => (i, n + 1))⟩

theorem ticks_execute (i : Nat) : (ticks i).IsExecution (clock i) := by
  refine ⟨rfl, ?_⟩
  intro n a t he
  change some (i, n + 1) = some (a, t) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨rfl, by cases n <;> rfl⟩

theorem empty_observation (i : Nat) :
    (ticks i).observable (clock i) = Word.ofList [] := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  apply Word.filterMap_eq_nil
  intro n
  simp [ticks, Word.ofStream, clock, external, Option.guard]

/-- Recovering every prescribed path forces each clock's nth tick to occupy a
global position, with that clock's new value recorded in the product state. -/
theorem every_tick_occurs {r : Path (Nat → Nat) Nat}
    (projects : ∀ i, r.project (clock i) (fun s => s i) = ticks i) (i n : Nat) :
    ∃ m s, r.events.get? m = some (i, s) ∧ s i = n + 1 := by
  have event : (r.project (clock i) (fun s => s i)).events.get? n = some (i, n + 1) := by
    rw [projects]
    rfl
  obtain ⟨m, s, step, _, _, value⟩ := (Path.project_event_iff ..).mp event
  exact ⟨m, s, step, value⟩

/-- A single execution has empty trace and realizes the nth tick of every clock. -/
theorem all_clocks_tick :
    ∃ r : Path (Nat → Nat) Nat, r.IsExecution (familyProduct clock clocks_compatible) ∧
      r.observable (familyProduct clock clocks_compatible) = Word.ofList [] ∧
      ∀ i n : Nat, ∃ m s, r.events.get? m = some (i, s) ∧ s i = n + 1 := by
  have letters : (Word.ofList ([] : List Nat)).Over (external (familyProduct clock clocks_compatible)) := by
    intro n a he
    simp [Word.ofList] at he
  obtain ⟨r, run, trace, projects⟩ :=
    family_execution_pasting clocks_compatible letters ticks ticks_execute
      (fun i => by simp [empty_observation])
  exact ⟨r, run, trace, every_tick_occurs projects⟩

#print axioms all_clocks_tick

end PastingClockChecks
