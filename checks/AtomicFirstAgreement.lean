import DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

namespace DistributedAlgorithms.SharedMemory.AtomicFirstAgreement.Checks

open IOA

private def schedule : List (Action 1 Nat × State 1 Nat) :=
  let a := receive start 0 4
  let b := receive a 0 9
  let c := access b 0
  let d := receive c 0 11
  let e := finish d 0
  [(.init 0 4, a), (.init 0 9, b), (.access 0, c), (.init 0 11, d),
   (.decide 0 9, e), (.init 0 13, receive e 0 13)]

private def overwritten := Path.ofList start schedule

/-- Overwrites in access, decide and done. Only the access-time input enters x. -/
theorem overwrite_fair : overwritten.IsFairExecution tasks := by
  refine ⟨⟨rfl, ?_⟩, (overwritten.fair_iff_of_finite tasks (xs := schedule) rfl).2 ?_⟩
  · intro k a t hit
    rcases k with _ | _ | _ | _ | _ | _ | k <;> cases hit
    · exact Step.init ..
    · exact Step.init ..
    · exact Step.access _ _ rfl
    · exact Step.init ..
    · exact Step.decide _ _ _ rfl rfl
    · exact Step.init ..
  · rintro i ⟨a, t, member, st⟩
    change Step _ _ _ at st
    cases st with
    | init => cases member
    | access j ready | decide j _ ready =>
      have zero := Subsingleton.elim j (0 : Fin 1)
      subst j
      contradiction

theorem overwrite_word : overwritten.observable system =
    Word.ofList [.init 0 4, .init 0 9, .init 0 11, .decide 0 9, .init 0 13] :=
  overwritten.observable_of_finite system (xs := schedule) rfl

example : (overwritten.stateAt 6).x = some 9 ∧
    (overwritten.stateAt 6).proc 0 = ⟨.done, some 13, some 9⟩ := ⟨rfl, rfl⟩

example : Clauses (Word.ofList (α := Action 1 Nat)
    [.init 0 4, .init 0 9, .init 0 11, .decide 0 9, .init 0 13]) :=
  fair_trace_clauses ⟨overwritten, overwrite_fair, overwrite_word⟩

-- Enabledness is defined even off the reachable part of the state space.
example : let s : State 1 Empty := ⟨none, fun _ => ⟨.access, none, none⟩⟩
    system.step s (.access 0) (access s 0) := Step.access _ _ rfl

example {n V} (s : State n V) (i j : Fin n) (ne : j ≠ i) (v : V) :
    (receive s i v).proc j = s.proc j ∧ (access s i).proc j = s.proc j ∧
    (finish s i).proc j = s.proc j := by simp [receive, access, finish, Function.update_of_ne ne]

example {n V} (s : State n V) (i : Fin n) {v : V} (known : s.x = some v) :
    (access s i).x = some v ∧ ((access s i).proc i).output = some v := by simp [access, known]

private def pendingState : Nat → State 1 Nat
  | 0 => start
  | k+1 => receive (pendingState k) 0 k

private def pending : Run 1 Nat :=
  ⟨start, Word.ofStream fun k => (.init 0 k, pendingState (k+1))⟩

private theorem pending_at (k : Nat) : pending.stateAt k = pendingState k := by cases k <;> rfl

/-- Infinitely many inputs never satisfy the continually enabled process task. -/
theorem pending_unfair : pending.IsExecution system ∧ ¬ pending.Fair tasks := by
  have phase k : ((pendingState (k+1)).proc 0).phase = .access := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change nextPhase ((pendingState (k+1)).proc 0).phase = .access
      rw [ih]
      rfl
  constructor
  · refine ⟨rfl, ?_⟩
    intro k a t hit
    cases hit
    rw [pending_at]
    exact Step.init ..
  · intro fair
    rcases (pending.fair_iff_of_infinite tasks rfl).1 fair (0 : Fin 1) with acts | disabled
    · obtain ⟨_, _, h⟩ := acts 0
      cases h
    · obtain ⟨k, hk, off⟩ := disabled 1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact off ⟨.access 0, _, rfl, Step.access _ _ (by rw [pending_at, phase])⟩

#print axioms register_stable
#print axioms agreement
#print axioms validity
#print axioms decision_unique
#print axioms own_input
#print axioms fair_reaches_done
#print axioms first_input_progress
#print axioms trace_safety
#print axioms trace_first_input
#print axioms fair_trace_clauses
#print axioms fair_satisfies
#print axioms fair_trace_transfer
#print axioms overwrite_fair
#print axioms overwrite_word
#print axioms pending_unfair

end DistributedAlgorithms.SharedMemory.AtomicFirstAgreement.Checks
