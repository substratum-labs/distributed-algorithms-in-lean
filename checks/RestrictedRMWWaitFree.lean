import DistributedAlgorithms.SharedMemory.RestrictedRMWWaitFree

open DistributedAlgorithms.SharedMemory.RestrictedRMWWaitFree

section DiscriminatingTests

/-- Single `ℕ` cell initialized to `0` with designated `one = 1` and ordinary addition. -/
def natCell : Unit → AdditiveCell.{0} :=
  fun _ => ⟨ℕ, 0, 1, (· + ·), Nat.add_comm, Nat.add_assoc⟩

/-! ### Test 1: Heap Equality vs. Distinct Local Old-Value Responses -/

private def fetchAndAddDistinguishProgram : StandardProgram 3 natCell ℕ where
  initState _ _ := 0
  stepOp i _ :=
    if i.val = 0 then .fetchAndAdd () (1 : Nat) id
    else if i.val = 1 then .fetchAndAdd () (2 : Nat) id
    else .noop 0

/-- Commuting `fetchAndAdd` steps produce the exact same heap and third-actor local state,
while the two stepping actors observe distinct old values depending on execution order. -/
theorem fetchAndAdd_commutes_heap_distinguishes_locals :
    let M := fetchAndAddDistinguishProgram.toMachine
    let c₀ := M.initConfig (fun _ => false)
    let i₀ : Fin 3 := ⟨0, by omega⟩
    let i₁ : Fin 3 := ⟨1, by omega⟩
    let i₂ : Fin 3 := ⟨2, by omega⟩
    let c₀₁ := M.runConfig c₀ [i₀, i₁]
    let c₁₀ := M.runConfig c₀ [i₁, i₀]
    c₀₁.heap = c₁₀.heap ∧
    c₀₁.locals i₂ = c₁₀.locals i₂ ∧
    c₀₁.locals i₀ ≠ c₁₀.locals i₀ ∧
    c₀₁.locals i₁ ≠ c₁₀.locals i₁ := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · funext u
    cases u
    rfl
  · intro h
    change (0 : ℕ) = 2 at h
    cases h
  · intro h
    change (1 : ℕ) = 0 at h
    cases h

private def swapOverwriteDistinguishProgram : StandardProgram 3 natCell ℕ where
  initState _ _ := 0
  stepOp i _ :=
    if i.val = 0 then .swap () (1 : Nat) id
    else if i.val = 1 then .swap () (2 : Nat) id
    else .noop 0

/-- Overwriting `swap` produces the exact same heap and third-actor local state after `[i₀, i₁]`
and `[i₁]`, while actor `i₁` observes distinct old values (`1` vs `0`). -/
theorem swap_overwrites_heap_distinguishes_local :
    let M := swapOverwriteDistinguishProgram.toMachine
    let c₀ := M.initConfig (fun _ => false)
    let i₀ : Fin 3 := ⟨0, by omega⟩
    let i₁ : Fin 3 := ⟨1, by omega⟩
    let i₂ : Fin 3 := ⟨2, by omega⟩
    let c₀₁ := M.runConfig c₀ [i₀, i₁]
    let c₁ := M.runConfig c₀ [i₁]
    c₀₁.heap = c₁.heap ∧
    c₀₁.locals i₂ = c₁.locals i₂ ∧
    c₀₁.locals i₁ ≠ c₁.locals i₁ := by
  refine ⟨?_, rfl, ?_⟩
  · funext u
    cases u
    rfl
  · intro h
    change (1 : ℕ) = 0 at h
    cases h

end DiscriminatingTests

#print axioms AdditiveCell.toCellSpec_commutesOrOverwrites
#print axioms theorem_12_11
#print axioms theorem_12_11_subset
#print axioms fetchAndAdd_commutes_heap_distinguishes_locals
#print axioms swap_overwrites_heap_distinguishes_local
