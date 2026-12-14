import DistributedAlgorithms.SharedMemory.FischerS

open DistributedAlgorithms.SharedMemory.FischerS

private def solo : Fin 1 := 0

private def soloState : Nat → State 1
  | 0 => State.initWith 1 (some solo)
  | k + 1 => stepState (soloState k) solo

private def soloTrace : Nat → List (Fin 1 × Action)
  | 0 => []
  | k + 1 => soloTrace k ++ [(solo, localAction (soloState k) solo)]

private theorem soloExec (k : Nat) : Exec (soloState 0) (soloTrace k) (soloState k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
      exact ih.snoc ((step_iff _ _ _ _).2 ⟨rfl, rfl⟩)

-- A real solo run reaches critical and completes all four public events.
example : (soloState 9).pc solo = .crit := by decide
example : (soloState 13).pc solo = .rem := by decide
example : obsTraceOf solo (soloTrace 13) = [.req, .enter, .exit, .ret] := by decide

example : ValidObsSeq .R (obsTraceOf solo (soloTrace 13)) .R := by
  simpa only [show (soloState 13).pc solo = .rem by decide, PC.region] using
    (exec_wellFormed_from_init (State.initWith_isInit 1 (some solo)) (soloExec 13) solo).1

-- Reading y as free cannot be fused with the subsequent write.
example {s t : State 2} (h : Step s proc0 .readYFree t) :
    t.y = false ∧ t.pc proc0 = .setY := by
  cases h with
  | readYFree _ hy => exact ⟨hy, by simp⟩

-- The modeled controls reach a trap with both contenders trying.
example :
    Reachable (trapState proc0 proc1) ∧
      (trapState proc0 proc1).y = true ∧
      ((trapState proc0 proc1).pc proc0).isTrying ∧
      ((trapState proc0 proc1).pc proc1).isTrying := by
  have ⟨hr, _, hstay⟩ := twoProcess_deadlock_trap_witness none
  have ⟨_, hy, hp, hq, _⟩ := hstay [] _ (.nil _)
  exact ⟨hr, hy, hp, hq⟩

-- An arbitrary legal continuation from the trap cannot enter the critical region.
example {tr s} (h : Exec (trapState proc0 proc1) tr s) : ∀ i, s.pc i ≠ .crit := by
  have ⟨_, _, hstay⟩ := twoProcess_deadlock_trap_witness none
  obtain ⟨_, _, _, _, hcrit, _⟩ := hstay tr s h
  exact hcrit

#print axioms inner_mutual_exclusion
#print axioms innerExec_wellFormed_from_init
#print axioms exec_project
#print axioms fischerS_mutual_exclusion
#print axioms exec_wellFormed_from_init
#print axioms exec_to_trapState
#print axioms twoProcess_deadlock_trap_witness
#print axioms inner_twoProcess_deadlock_trap_witness
#print axioms soloExec
