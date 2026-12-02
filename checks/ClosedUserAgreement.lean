import DistributedAlgorithms.SharedMemory.ClosedUserAgreement

namespace DistributedAlgorithms.SharedMemory.ClosedUserAgreement.Checks

open IOA
open AtomicFirstAgreement (Action receive access finish start)

/-- An unexpected input in done preserves the decision and sets the sticky bit.
In that state both init and dummy are enabled, and another decision stutters. -/
example (i : Fin n) (v w : V) :
    let doneUser : User V := ⟨.done, some v, false⟩
    let failed : User V := ⟨.done, some v, true⟩
    (user i).step doneUser (.decide i w) failed ∧
    (user i).step failed (.dummy i) failed ∧ (user i).step failed (.init i w) failed ∧
    (user i).step failed (.decide i w) failed :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, Or.inr rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example (i : Fin n) (v : V) :
    ¬ (user i).step (send (requesting : User V)) (.init i v) requesting ∧
    ¬ (user i).step requesting (.dummy i : Action n V) requesting := by
  constructor
  · rintro ⟨_, (h | h), _⟩ <;> cases h
  · rintro ⟨_, h, _⟩; cases h

private def snapshot (p : AtomicFirstAgreement.State 2 Nat) : State 2 Nat
  | none => p
  | some i => expected (p.proc i)

private def p₁ := receive (start (n := 2)) 0 (4 : Nat)
private def p₂ := receive p₁ 1 9
private def p₃ := access p₂ 1
private def p₄ := access p₃ 0
private def p₅ := finish p₄ 0
private def p₆ := finish p₅ 1

private def schedule : List (Action 2 Nat × State 2 Nat) :=
  [(.init 0 4, snapshot p₁), (.init 1 9, snapshot p₂), (.access 1, snapshot p₃),
   (.access 0, snapshot p₄), (.decide 0 9, snapshot p₅), (.decide 1 9, snapshot p₆)]

private def race := Path.ofList (snapshot start) schedule

private theorem race_legal : race.IsExecution system := by
  have present (a : Action 2 Nat) : familyRole component a ≠ .absent := by
    change system.role a ≠ .absent
    rw [closed_role]
    cases a <;> intro e <;> cases e
  constructor
  · intro c
    cases c <;> rfl
  · intro k a t hit
    rcases k with _ | _ | _ | _ | _ | _ | k <;> cases hit
    all_goals
      refine ⟨present _, ?_⟩
      intro c
      cases c with
      | none =>
        first | exact AtomicFirstAgreement.Step.init ..
              | exact AtomicFirstAgreement.Step.access _ _ rfl
              | exact AtomicFirstAgreement.Step.decide _ _ _ rfl rfl
      | some i =>
        have which : i = 0 ∨ i = 1 := by omega
        rcases which with rfl | rfl
        all_goals first | rfl | exact ⟨rfl, Or.inl rfl, rfl⟩ | exact ⟨rfl, rfl⟩

/-- The second process accesses first. Both users finish with 9, and at the
terminal boundary every inherited task is disabled. -/
theorem race_fair : race.IsFairExecution tasks := by
  refine ⟨race_legal, (race.fair_iff_of_finite tasks (xs := schedule) rfl).2 ?_⟩
  rintro ⟨c, task⟩ enabled
  have on := (family_task_enabled_iff compatible partition _ c task).1 enabled
  cases c with
  | none =>
    obtain ⟨a, t, member, st⟩ := on
    change AtomicFirstAgreement.Step p₆ a t at st
    cases st with
    | init => cases member
    | access i ready | decide i _ ready =>
      have which : i = 0 ∨ i = 1 := by omega
      rcases which with rfl | rfl <;> contradiction
  | some i =>
    obtain ⟨a, t, member, st⟩ := on
    cases task
    rcases user_member member with ⟨v, rfl⟩ | rfl
    · obtain ⟨_, h, _⟩ := st
      have which : i = 0 ∨ i = 1 := by omega
      rcases which with rfl | rfl <;> rcases h with h | h <;> cases h
    · obtain ⟨_, h, _⟩ := st
      have which : i = 0 ∨ i = 1 := by omega
      rcases which with rfl | rfl <;> cases h

theorem race_word : race.observable system =
    Word.ofList [.init 0 4, .init 1 9, .decide 0 9, .decide 1 9] := by
  rw [race.observable_of_finite system (xs := schedule) rfl]
  simp [schedule, trace, external, closed_role]

example : Q.accepts (Word.ofList (α := Action 2 Nat)
    [.init 0 4, .init 1 9, .decide 0 9, .decide 1 9]) :=
  fair_satisfies.2 _ ⟨race, race_fair, race_word⟩

/-- The same closed start is a legal zero-step execution. A finite stop
before either user acts fails ordinary task fairness. -/
example : let empty := Path.ofList (snapshot start) ([] : List (Action 2 Nat × State 2 Nat))
    empty.IsExecution system ∧ ¬ empty.IsFairExecution tasks := by
  intro empty
  refine ⟨⟨race_legal.1, ?_⟩, ?_⟩
  · intro k a t he
    simp [empty, Path.ofList, Word.ofList] at he
  · intro fair
    obtain ⟨k, v, t, he⟩ := fair_supply fair 0
    simp [empty, Path.ofList, Word.ofList] at he

/-- The open algorithm can accept overwrites. Closing the users already
excludes two proposals from the same endpoint on ordinary traces. -/
example : ¬ IsTrace system (Word.ofList (α := Action 2 Nat) [.init 0 4, .init 0 9]) := by
  intro tr
  have impossible : 0 = 1 := (trace_safety tr).2 (i := 0) ⟨4, rfl⟩ ⟨9, rfl⟩
  contradiction

/-- With no proposal value a healthy requesting user has a disabled task.
This is the precise enabledness witness needed from Nonempty in fair_supply. -/
example (i : Fin n) : ¬ (userTasks (V := Empty) i).Enabled () requesting := by
  rintro ⟨a, t, member, step⟩
  rcases user_member member with ⟨v, _⟩ | rfl
  · cases v
  · obtain ⟨_, error, _⟩ := step
    cases error

#print axioms compatible
#print axioms closed_role
#print axioms open_error_fair
#print axioms reachable_sync
#print axioms error_free
#print axioms init_unique
#print axioms decision_order
#print axioms fair_supply
#print axioms fair_response
#print axioms projected_word
#print axioms trace_safety
#print axioms fair_trace_outcome
#print axioms fair_satisfies
#print axioms race_fair
#print axioms race_word

end DistributedAlgorithms.SharedMemory.ClosedUserAgreement.Checks
