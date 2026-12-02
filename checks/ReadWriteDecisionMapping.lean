import DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping
import Mathlib.Tactic.FinCases

open DistributedAlgorithms.SharedMemory ReadWriteWaitFree ReadWriteDecisionMapping

/-! Concrete checks for one-coordinate edges and a two-process read/write boundary. -/


section ConcreteChecks

private def vec2 (a b : Bool) : Fin 2 → Bool :=
  fun i => if i.val = 0 then a else b

/-- Concrete 1-coordinate Hamming edge: `(false, false)` and `(false, true)` differ
only at port 1. -/
theorem check_one_coord_edge :
    DiffersAtOne (vec2 false false) (vec2 false true) := by
  refine ⟨⟨1, by omega⟩, by decide, ?_⟩
  intro k hk
  fin_cases k <;> simp_all [vec2]

/-- Concrete 2-coordinate change is NOT a graph edge: `(false, false)` and `(true, true)`. -/
theorem check_two_coord_not_edge :
    ¬ DiffersAtOne (vec2 false false) (vec2 true true) :=
  not_differsAtOne_of_two_coords
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by decide) (by decide) (by decide)

/-- Concrete 2-coordinate change does NOT satisfy `DiffersAtMostOne`. -/
theorem check_two_coord_not_most_one :
    ¬ DiffersAtMostOne (vec2 false false) (vec2 true true) :=
  not_differsAtMostOne_of_two_coords
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by decide) (by decide) (by decide)

/-- The 2-element set `{(false, false), (true, true)}` is disconnected in the
Hamming-1 graph. -/
theorem check_disconnected_two_coord_pair :
    ¬ VectorGraphConnected (fun y : Fin 2 → Bool =>
        y = vec2 false false ∨ y = vec2 true true) := by
  intro hconn
  have hreach := hconn (vec2 false false) (vec2 true true) (Or.inl rfl) (Or.inr rfl)
  have hstay : ∀ x y,
      VectorReach (fun z : Fin 2 → Bool => z = vec2 false false ∨ z = vec2 true true) x y →
      x = vec2 false false → y = vec2 false false := by
    intro x y hr
    induction hr with
    | refl _ => exact id
    | step _ hz hedge ih =>
        intro hx
        have hy := ih hx
        subst hy
        rcases hz with rfl | rfl
        · rfl
        · exact False.elim (check_two_coord_not_edge hedge)
  have hEq := hstay _ _ hreach rfl
  have h0 : vec2 true true ⟨0, by omega⟩ = vec2 false false ⟨0, by omega⟩ :=
    congrFun hEq ⟨0, by omega⟩
  cases h0

/-- Adding the single-coordinate bridge `(false, true)` connects `(false, false)` and
`(true, true)` in the Hamming-1 graph. -/
theorem check_connected_with_bridge :
    VectorGraphConnected (fun y : Fin 2 → Bool =>
        y = vec2 false false ∨ y = vec2 false true ∨ y = vec2 true true) := by
  have e01 : DiffersAtOne (vec2 false false) (vec2 false true) := check_one_coord_edge
  have e12 : DiffersAtOne (vec2 false true) (vec2 true true) := by
    refine ⟨⟨0, by omega⟩, by decide, ?_⟩
    intro k hk
    fin_cases k <;> simp_all [vec2]
  intro x y hx hy
  let S : (Fin 2 → Bool) → Prop := fun z =>
    z = vec2 false false ∨ z = vec2 false true ∨ z = vec2 true true
  have r01 : VectorReach S (vec2 false false) (vec2 false true) :=
    VectorReach.step (VectorReach.refl (Or.inl rfl)) (Or.inr (Or.inl rfl)) e01
  have r12 : VectorReach S (vec2 false true) (vec2 true true) :=
    VectorReach.step (VectorReach.refl (Or.inr (Or.inl rfl))) (Or.inr (Or.inr rfl)) e12
  have r02 : VectorReach S (vec2 false false) (vec2 true true) := r01.trans r12
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact VectorReach.refl (Or.inl rfl)
  · exact r01
  · exact r02
  · exact r01.symm
  · exact VectorReach.refl (Or.inr (Or.inl rfl))
  · exact r12
  · exact r02.symm
  · exact r12.symm
  · exact VectorReach.refl (Or.inr (Or.inr rfl))

/-- Local state for a concrete 2-process read/write boundary witness. -/
inductive BoundaryState where
  | start (input : Bool)
  | ready (dec : Bool)
  | done

/-- Concrete 2-process atomic read/write program illustrating the single-coordinate
boundary between opposite step orders `[0, 1]` and `[1, 0]`:
actor 0 writes its input to the shared register and decides its input;
actor 1 reads the register and decides the observed value if present, else its own input. -/
def boundaryProg : Program 2 Unit (Option Bool) BoundaryState Bool where
  initState _ b := .start b
  initHeap _ := none
  stepOp i s :=
    if i.val = 0 then
      match s with
      | .start b => .write () (some b) (.ready b)
      | .ready b => .decide b .done
      | .done => .noop .done
    else
      match s with
      | .start b => .read () (fun v => match v with | some d => .ready d | none => .ready b)
      | .ready d => .decide d .done
      | .done => .noop .done

/-- On input `(false, true)`, scheduling actor 0 before actor 1 attains `(false, false)`. -/
theorem boundaryProg_attained_00 :
    Attained boundaryProg (vec2 false true) (vec2 false false) := by
  refine ⟨[⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩], ?_⟩
  have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
  have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by decide
  have hev :
      boundaryProg.runEvents (boundaryProg.initConfig (vec2 false true))
        [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩] =
      [.write ⟨0, by omega⟩ () (some false),
       .decide ⟨0, by omega⟩ false,
       .read ⟨1, by omega⟩ () (some false),
       .decide ⟨1, by omega⟩ false] := by
    simp [boundaryProg, Program.runEvents, Program.stepEvent, Program.stepConfig,
          Program.initConfig, vec2, Function.update_of_ne h10, Function.update_of_ne h01]
  intro i
  have hi : i = (0 : Fin 2) ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · refine ⟨.decide ⟨0, by omega⟩ false, ?_, by simp [Event.decisionOf?, vec2]⟩
    rw [hev]
    simp
  · refine ⟨.decide ⟨1, by omega⟩ false, ?_, by simp [Event.decisionOf?, vec2]⟩
    rw [hev]
    simp

/-- On input `(false, true)`, scheduling actor 1 before actor 0 attains `(false, true)`. -/
theorem boundaryProg_attained_01 :
    Attained boundaryProg (vec2 false true) (vec2 false true) := by
  refine ⟨[⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩], ?_⟩
  have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
  have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by decide
  have hev :
      boundaryProg.runEvents (boundaryProg.initConfig (vec2 false true))
        [⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] =
      [.read ⟨1, by omega⟩ () none,
       .decide ⟨1, by omega⟩ true,
       .write ⟨0, by omega⟩ () (some false),
       .decide ⟨0, by omega⟩ false] := by
    simp [boundaryProg, Program.runEvents, Program.stepEvent, Program.stepConfig,
          Program.initConfig, vec2, Function.update_of_ne h10, Function.update_of_ne h01]
  intro i
  have hi : i = (0 : Fin 2) ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · refine ⟨.decide ⟨0, by omega⟩ false, ?_, by simp [Event.decisionOf?, vec2]⟩
    rw [hev]
    simp
  · refine ⟨.decide ⟨1, by omega⟩ true, ?_, by simp [Event.decisionOf?, vec2]⟩
    rw [hev]
    simp

/-- The two opposite-order boundary outputs of `boundaryProg` on `(false, true)` are
attained and linked by a single-coordinate Hamming-1 edge (disagreeing only at actor 1). -/
theorem boundaryProg_boundary_witness :
    Attained boundaryProg (vec2 false true) (vec2 false false) ∧
    Attained boundaryProg (vec2 false true) (vec2 false true) ∧
    DiffersAtOne (vec2 false false) (vec2 false true) :=
  ⟨boundaryProg_attained_00, boundaryProg_attained_01, check_one_coord_edge⟩

end ConcreteChecks



#check DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping.theorem_12_15
#print axioms DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping.theorem_12_15
