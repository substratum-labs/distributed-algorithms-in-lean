import DistributedAlgorithms.IOA.GeneralTimedFamilyPasting
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace DistributedAlgorithms.Checks.GTAFamily

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.GeneralTimed
open DistributedAlgorithms.IOA.GeneralTimedAdmissible

inductive Label where
  | shared
  | privateFirst
  | absent
  deriving DecidableEq

def testRole (i : Fin 3) : Label → Role
  | .shared => if i = 0 then .output else .input
  | .privateFirst => if i = 0 then .internal else .absent
  | .absent => .absent

def worker (i : Fin 3) : GeneralTimed.Automaton Nat Label where
  role := testRole i
  initial n := n = 0
  initialized := ⟨0, rfl⟩
  discrete s a t := testRole i a ≠ .absent ∧ t = s + 1
  discrete_labeled := And.left
  delay s d t := 0 < d ∧ t = s
  delay_pos := And.left
  delay_add h₁ h₂ := ⟨add_pos h₁.1 h₂.1, h₂.2.trans h₁.2⟩
  delay_split h he hed := ⟨_, ⟨he, rfl⟩, sub_pos.mpr hed, h.2⟩


theorem testCompat (i j : Fin 3) (h : i ≠ j) : GeneralTimed.Compatible (worker i) (worker j) := by
  intro a
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact (h (hi.trans hj.symm)).elim
  all_goals cases a <;> simp [worker, testRole, hi, hj]

theorem self_incompatible : ¬ GeneralTimed.Compatible (worker 0) (worker 0) := by
  intro h
  exact (h .shared).1 rfl rfl


def testEvent : Nat → Event Label
  | 0 => .act .privateFirst
  | 1 | 2 => .act .shared
  | _ => .wait 1

def testState (n : Nat) (i : Fin 3) : Nat :=
  (if i = 0 ∧ n ≠ 0 then 1 else 0) + min 2 (n - 1)

theorem elapsed_testEvent (k : Nat) :
    elapsed testEvent (k + 3) = k := by
  induction k with
  | zero => norm_num [elapsed, testEvent, Event.duration]
  | succ k ih =>
    change elapsed testEvent (k + 3) + (testEvent (k + 3)).duration = (k + 1 : Nat)
    rw [ih]
    norm_num [testEvent, Event.duration]


theorem testFamily : GeneralTimedFamily.FamilyCompatible worker where
  finite := ⟨Finset.univ.toList, fun i => by simp⟩
  pairwise := testCompat

theorem sharedRole : GeneralTimedFamily.familyRole worker .shared = .output := by
  simp [GeneralTimedFamily.familyRole, show ∃ i, (worker i).role .shared = .output from ⟨0, rfl⟩]

theorem privateRole : GeneralTimedFamily.familyRole worker .privateFirst = .internal := by
  have hn : ¬ ∃ i, (worker i).role .privateFirst = .output := by
    rintro ⟨i, hi⟩
    by_cases hz : i = 0 <;> simp [worker, testRole, hz] at hi
  simp [GeneralTimedFamily.familyRole, hn, show ∃ i, (worker i).role .privateFirst = .internal from
    ⟨0, rfl⟩]

noncomputable def testRun : InfiniteRun (GeneralTimedFamily.product worker testFamily) where
  state := testState
  event := testEvent
  initial := fun _ => by simp [worker, testState]
  step k := by
    rcases k with _ | _ | _ | k
    · change GeneralTimedFamily.familyRole worker .privateFirst ≠ .absent ∧ _
      refine ⟨by simp [privateRole], fun i => ?_⟩
      by_cases hi : i = 0 <;> simp [GeneralTimed.Participates, worker, testRole, testState, hi]
    · change GeneralTimedFamily.familyRole worker .shared ≠ .absent ∧ _
      refine ⟨by simp [sharedRole], fun i => ?_⟩
      by_cases hi : i = 0 <;> simp [GeneralTimed.Participates, worker, testRole, testState, hi]
    · change GeneralTimedFamily.familyRole worker .shared ≠ .absent ∧ _
      refine ⟨by simp [sharedRole], fun i => ?_⟩
      by_cases hi : i = 0 <;> simp [GeneralTimed.Participates, worker, testRole, testState, hi]
    · change 0 < (1 : Real) ∧ ∀ i, 0 < (1 : Real) ∧ testState (k + 4) i = testState (k + 3) i
      exact ⟨zero_lt_one, fun i => ⟨zero_lt_one, by simp [testState]⟩⟩

theorem testAdmissible : testRun.Admissible := by
  intro bound
  obtain ⟨k, hk⟩ := exists_nat_gt bound
  exact ⟨k + 3, by simpa only [testRun, elapsed_testEvent] using hk⟩

/-- Private activity at global index zero remains only in the owner. -/
example :
    (∃ n, GeneralTimedFamily.retainedIndex testRun testAdmissible 0 n = 0) ∧
      ¬ (∃ n, GeneralTimedFamily.retainedIndex testRun testAdmissible 1 n = 0) := by
  rw [GeneralTimedFamily.retainedIndex_range_iff, GeneralTimedFamily.retainedIndex_range_iff]
  change testRole 0 .privateFirst ≠ .absent ∧ ¬ (testRole 1 .privateFirst ≠ .absent)
  exact ⟨by decide, by decide⟩

/-- Shared labels cannot advance just one coordinate of a three-member product. -/
example : ¬ Step (GeneralTimedFamily.product worker testFamily)
    (testState 0) (.act .shared) (testState 1) := by
  intro h
  have hp := ((GeneralTimedFamily.product_step_iff testFamily (.act .shared)).mp h).2 1
  change GeneralTimed.Participates (worker 1) (testState 0 1) .shared (testState 1 1) at hp
  simp [GeneralTimed.Participates, worker, testRole, testState] at hp

/-- A wait cannot change a component's state. -/
example : ¬ Step (GeneralTimedFamily.product worker testFamily)
    (testState 0) (.wait 1) (testState 1) := by
  intro h
  have hp := ((GeneralTimedFamily.product_step_iff testFamily (.wait 1)).mp h).2 0
  change (0 : Real) < 1 ∧ 1 = (0 : Nat) at hp
  exact Nat.one_ne_zero hp.2

def emptyFamily (i : Empty) : GeneralTimed.Automaton Unit Label := i.elim

theorem emptyCompatible : GeneralTimedFamily.FamilyCompatible emptyFamily where
  finite := ⟨[], fun i => i.elim⟩
  pairwise i := i.elim

/-- The empty family accepts positive waits and rejects a zero-duration wait. -/
example :
    Step (GeneralTimedFamily.product emptyFamily emptyCompatible)
      (fun _ => ()) (.wait 1) (fun _ => ()) ∧
    ¬ Step (GeneralTimedFamily.product emptyFamily emptyCompatible)
      (fun _ => ()) (.wait 0) (fun _ => ()) := by
  exact ⟨⟨zero_lt_one, fun i => i.elim⟩, fun h => (lt_irrefl (0 : Real)) h.1⟩

theorem firstBucket :
    runUnitTrace testRun testAdmissible 0 = [(.shared, 0), (.shared, 0)] := by
  rw [runUnitTrace_eq_prefixObsInRange testRun testAdmissible 0 4 (by
    have h := le_of_eq (elapsed_testEvent 1).symm
    simpa only [testRun] using h)]
  norm_num [prefixObsInRange, InfiniteRun.observation, testRun, testEvent, elapsed,
    Event.duration, GeneralTimedFamily.product, sharedRole, privateRole, visible]

/-- Both coincident visible occurrences survive projection to an input participant. -/
example :
    runUnitTrace (GeneralTimedFamily.projectInfiniteRun testRun testAdmissible 1)
      (GeneralTimedFamily.projectInfiniteRun_admissible testRun testAdmissible 1) 0 =
      [(.shared, 0), (.shared, 0)] := by
  rw [GeneralTimedFamily.projectInfiniteRun_runUnitTrace]
  simp [projectUnitTrace, firstBucket, GeneralTimedTrace.projectTimedTrace,
    visible, worker, testRole]

open DistributedAlgorithms.IOA.GeneralTimedTrace

/-- A common finish time does not require the three workers to use the same
delay subdivision. The private action is absent from the visible trace. -/
example : HasFiniteTrace (GeneralTimedFamily.product worker testFamily)
    ([((.shared : Label), 1)], 2) := by
  apply (GeneralTimedFamily.hasFiniteTrace_family_iff testFamily _).2
  refine ⟨by norm_num, by simp [TimedOrdered], ?_, ?_⟩
  · intro entry h
    simp only [List.mem_singleton] at h
    subst entry
    simp [GeneralTimedFamily.product, visible, sharedRole]
  · intro i
    have shared : (worker i).discrete 0 .shared 1 := by
      change testRole i .shared ≠ .absent ∧ 1 = 0 + 1
      by_cases hi : i = 0 <;> simp [testRole, hi]
    have vis : visible (worker i).role .shared = true := by
      by_cases hi : i = 0 <;> simp [worker, visible, testRole, hi]
    by_cases hi : i = 0
    · have privateStep : (worker i).discrete 0 .privateFirst 1 := by
        simp [worker, testRole, hi]
      have sharedAfter : (worker i).discrete 1 .shared 2 := by
        simp [worker, testRole, hi]
      refine ⟨0, [.act .privateFirst, .wait (1/2), .wait (1/2), .act .shared, .wait 1], 2,
        ⟨rfl, .cons privateStep (.cons ⟨by norm_num, rfl⟩ (.cons ⟨by norm_num, rfl⟩
          (.cons sharedAfter (.cons ⟨zero_lt_one, rfl⟩ (.nil 2)))))⟩, ?_⟩
      norm_num [projectObservation, projectTimedTrace, observe, worker, visible, testRole, hi]
    · refine ⟨0, [.wait 1, .act .shared, .wait 1], 1,
        ⟨rfl, .cons ⟨zero_lt_one, rfl⟩ (.cons shared (.cons ⟨zero_lt_one, rfl⟩ (.nil 1)))⟩, ?_⟩
      norm_num [projectObservation, projectTimedTrace, observe, vis]

/-- Empty families still cannot run for a negative amount of time. -/
example : ¬ HasFiniteTrace (GeneralTimedFamily.product emptyFamily emptyCompatible)
    ([], -1) := by
  intro h
  have htime := ((GeneralTimedFamily.hasFiniteTrace_family_iff emptyCompatible _).1 h).1
  norm_num at htime

/-- Global absence cannot be concealed by projecting the label away at every worker. -/
example : ¬ HasFiniteTrace (GeneralTimedFamily.product worker testFamily)
    ([((.absent : Label), 0)], 0) := by
  intro h
  have vis := ((GeneralTimedFamily.hasFiniteTrace_family_iff testFamily _).1 h).2.2.1
    (.absent, 0) (by simp)
  simp [GeneralTimedFamily.product, GeneralTimedFamily.familyRole, worker, testRole, visible] at vis

/-- An empty family can still let time diverge. -/
example : HasAdmissibleTrace (GeneralTimedFamily.product emptyFamily emptyCompatible)
    (fun _ => []) := by
  apply (GeneralTimedFamily.hasAdmissibleTrace_family_iff emptyCompatible _).2
  refine ⟨?_, fun i => i.elim⟩
  intro n
  simp [TimedOrdered]

/-- Pasting uses the order of occurrences inside each bucket. -/
example : ¬ HasAdmissibleTrace (GeneralTimedFamily.product worker testFamily)
    (fun n => if n = 0 then [(.shared, 1 / 2), (.shared, 0)] else []) := by
  intro h
  have ordered := ((GeneralTimedFamily.hasAdmissibleTrace_family_iff testFamily _).1 h).1 0 |>.1
  norm_num [TimedOrdered] at ordered

/-- The component traces with two coincident occurrences assemble into one
admissible trace with both occurrences still present. -/
example : ∃ β, HasAdmissibleTrace (GeneralTimedFamily.product worker testFamily) β ∧
    β 0 = [(.shared, 0), (.shared, 0)] := by
  let β := runUnitTrace testRun testAdmissible
  have projected (i : Fin 3) : HasAdmissibleTrace (worker i) (projectUnitTrace (worker i).role β) :=
    GeneralTimedFamily.hasAdmissibleTrace_project testFamily i ⟨testRun, testAdmissible, rfl⟩
  exact ⟨β, (GeneralTimedFamily.hasAdmissibleTrace_family_iff testFamily β).2
    ⟨(Normalization.normalizeRun testRun testAdmissible).trace_wellFormed |> fun h => by
      rw [Normalization.normalizeRun_trace] at h
      exact h, projected⟩, firstBucket⟩


private noncomputable def familySteps (i : Fin 3) : List (Event Label × Nat) :=
  if i = 0 then
    [(.act .privateFirst, 1), (.wait (1 / 2), 1), (.wait (1 / 2), 1),
      (.act .shared, 2), (.act .shared, 3), (.wait 1, 3)]
  else
    [(.wait 1, 0), (.act .shared, 1), (.act .shared, 2), (.wait 1, 2)]

private def familyEndpoint (i : Fin 3) : Nat := if i = 0 then 3 else 2

private def familyObservation : List (Label × Real) × Real :=
  ([(.shared, 1), (.shared, 1)], 2)

private theorem prescribedPaths (i : Fin 3) :
    ExecutionPath (worker i) 0 (familySteps i) (familyEndpoint i) := by
  by_cases hi : i = 0
  · simp only [familySteps, familyEndpoint, ite_eq_left hi]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil _))))))
    all_goals norm_num [Step, worker, testRole, hi]
  · simp only [familySteps, familyEndpoint, ite_eq_right hi]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil _))))
    all_goals norm_num [Step, worker, testRole, hi]

private theorem prescribedObservation (i : Fin 3) :
    observe (worker i).role 0 (pathEvents (familySteps i)) =
      projectObservation (worker i) familyObservation := by
  by_cases hi : i = 0 <;>
    norm_num [familySteps, familyObservation, observe, pathEvents, projectObservation,
      projectTimedTrace, worker, visible, testRole, hi]

/-- All three supplied paths survive pasting, including the private action, the
unequal wait boundaries, and both shared occurrences at time 1. -/
example : ∃ steps : List (Event Label × (Fin 3 → Nat)),
    ExecutionPath (GeneralTimedFamily.product worker testFamily)
      (fun _ => 0) steps familyEndpoint ∧
    observe (GeneralTimedFamily.product worker testFamily).role 0 (pathEvents steps) =
      familyObservation ∧
    ∀ i, PathRefines (worker i) 0 (GeneralTimedFamily.projectPath i steps) (familySteps i) := by
  apply GeneralTimedFamily.paste_timed_execution_path_family testFamily prescribedPaths
  · norm_num [familyObservation]
  · norm_num [familyObservation, TimedOrdered]
  · intro entry hm
    have heq : entry = (.shared, 1) := by simpa [familyObservation] using hm
    rw [heq]
    simp [GeneralTimedFamily.product, sharedRole, visible]
  · exact fun i => (prescribedObservation i).symm

/-- With no components, a positive-duration observation still has a legal path. -/
example : ∃ steps : List (Event Label × (Empty → Unit)),
    ExecutionPath (GeneralTimedFamily.product emptyFamily emptyCompatible)
      (fun _ => ()) steps (fun _ => ()) ∧
    observe (GeneralTimedFamily.product emptyFamily emptyCompatible).role 2
      (pathEvents steps) = ([], 3) := by
  obtain ⟨steps, hp, hobs, _⟩ :=
    GeneralTimedFamily.paste_timed_execution_path_family emptyCompatible
      (s := fun _ => ()) (t := fun _ => ()) (localSteps := fun i => i.elim)
      (fun i => i.elim) 2 ([], 3) (by norm_num)
      (by simp [TimedOrdered]) (by simp) (fun i => i.elim)
  exact ⟨steps, hp, hobs⟩

/-- Projecting a nonparticipant's private action cannot advance the local state. -/
example :
    ¬ PathRefines (worker 1) 0
      (GeneralTimedFamily.projectPath (1 : Fin 3)
        [(.act .privateFirst, fun _ => 1)]) [] := by
  intro illegal
  change PathRefines (worker 1) 0 [(.act .privateFirst, 1)] [] at illegal
  cases illegal

/-- The first member acts privately at time 1, then takes a wait that crosses time 2. -/
private noncomputable def boundaryEvent (i : Fin 3) (k : Nat) : Event Label :=
  if i = 0 then
    match k with
    | 0 => .wait 1
    | 1 => .act .privateFirst
    | 2 => .wait (3 / 2)
    | _ => .wait 1
  else .wait 1

private def boundaryState (i : Fin 3) (k : Nat) : Nat :=
  if i = 0 ∧ 2 ≤ k then 1 else 0

private noncomputable def boundaryRun (i : Fin 3) : InfiniteRun (worker i) where
  state := boundaryState i
  event := boundaryEvent i
  initial := by simp [boundaryState, worker]
  step k := by
    by_cases hi : i = 0
    · rcases k with _ | _ | _ | k
      · simp [boundaryEvent, boundaryState, hi, Step, worker]
      · simp [boundaryEvent, boundaryState, hi, Step, worker, testRole]
      · norm_num [boundaryEvent, boundaryState, hi, Step, worker]
      · simp [boundaryEvent, boundaryState, hi, Step, worker]
    · simp [boundaryEvent, boundaryState, hi, Step, worker]

private theorem boundary_elapsed (i : Fin 3) (k : Nat) :
    elapsed (boundaryEvent i) (k + 3) = (if i = 0 then 5/2 else 3) + (k : Real) := by
  by_cases hi : i = 0
  · induction k with
    | zero => norm_num [elapsed, boundaryEvent, Event.duration, hi]
    | succ k ih =>
        change elapsed (boundaryEvent i) (k + 3) +
          (boundaryEvent i (k + 3)).duration = _
        rw [ih]
        simp [boundaryEvent, Event.duration, hi]
        ring
  · induction k with
    | zero => norm_num [elapsed, boundaryEvent, Event.duration, hi]
    | succ k ih =>
        change elapsed (boundaryEvent i) (k + 3) +
          (boundaryEvent i (k + 3)).duration = _
        rw [ih]
        simp [boundaryEvent, Event.duration, hi]
        ring

private theorem boundaryAdmissible (i : Fin 3) : (boundaryRun i).Admissible := by
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt t
  refine ⟨k + 3, ?_⟩
  change t < elapsed (boundaryEvent i) (k + 3)
  rw [boundary_elapsed]
  split <;> linarith

private theorem boundaryTrace (i : Fin 3) :
    runUnitTrace (boundaryRun i) (boundaryAdmissible i) = fun _ => [] := by
  have hnone : ∀ k, (boundaryRun i).observation k = none := by
    intro k
    by_cases hi : i = 0
    · rcases k with _ | _ | _ | k <;>
        simp [InfiniteRun.observation, boundaryRun, boundaryEvent, hi, worker, testRole, visible]
    · simp [InfiniteRun.observation, boundaryRun, boundaryEvent, hi]
  have hpref : ∀ l u N, prefixObsInRange (boundaryRun i) l u N = [] := by
    intro l u N
    induction N with
    | zero => rfl
    | succ N ih => simp [prefixObsInRange, hnone, ih]
  funext n
  unfold runUnitTrace
  apply hpref

/-- The pasting witness retains the private action and its exact successor despite
the empty observation shared by all components. -/
example : ∃ P : GeneralTimedFamily.AdmissibleExecutionPasting testFamily boundaryRun (fun _ => []),
    ∃ n, (.act .privateFirst, 1) ∈ P.localSteps 0 n := by
  obtain ⟨P⟩ := GeneralTimedFamily.paste_admissible_execution_family testFamily
    boundaryRun boundaryAdmissible (fun _ => [])
    (fun _ => ⟨List.Pairwise.nil, by simp, by simp⟩)
    (fun i => by rw [boundaryTrace]; rfl)
  have hj := Nat.find_spec (P.pos_cofinal 0 1)
  generalize hjEq : Nat.find (P.pos_cofinal 0 1) = j at hj
  cases j with
  | zero =>
    rw [P.pos_zero 0] at hj
    omega
  | succ n =>
    have hbefore : (P.pos 0 n).1 ≤ 1 := by
      apply Nat.le_of_not_gt
      exact Nat.find_min (P.pos_cofinal 0 1) (hjEq.symm ▸ Nat.lt_succ_self n)
    refine ⟨P, n, ?_⟩
    exact (P.source_walk 0 n).mem_origAct hbefore hj (by simp [boundaryRun, boundaryEvent])

/-- A residual wait at the unit cut must finish at the exact old endpoint. -/
example : Normalization.SourceWalk (boundaryRun 0) (2, some (1/2)) 1
    [(.wait (1/2), 1)] (3, none) 1 := by
  apply Normalization.SourceWalk.finishWait (d := 3/2)
  · simp [boundaryRun, boundaryEvent]
  · norm_num
  · norm_num
  · norm_num [worker, boundaryRun, boundaryState]
  · exact .nil _ _

/-- A wait-only segment cannot stand in for the private action. -/
example : ¬ Normalization.SourceWalk (boundaryRun 0) (1, none) 0
    [(.wait 1, 1)] (2, none) 1 := by
  intro walk
  have act := walk.mem_origAct (k := 1) (a := .privateFirst)
    (by decide) (by decide) (by simp [boundaryRun, boundaryEvent])
  simp at act

end DistributedAlgorithms.Checks.GTAFamily

#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.product
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.project_finiteRun
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.project_admissible_infiniteRun
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.hasAdmissibleTrace_project

#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.hasFiniteTrace_family_iff
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.hasAdmissibleTrace_family_iff

#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.paste_timed_execution_path_family
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.paste_finite_run_path_family

#print axioms DistributedAlgorithms.IOA.GeneralTimedAdmissible.Normalization.normalizeRunPath_sourceWalk
#print axioms DistributedAlgorithms.IOA.GeneralTimedAdmissible.Normalization.cursorSeq_cofinal
#print axioms DistributedAlgorithms.IOA.GeneralTimedAdmissible.Flattening.flattenLinkedPath_slicePath_full
#print axioms DistributedAlgorithms.IOA.GeneralTimedFamily.paste_admissible_execution_family
