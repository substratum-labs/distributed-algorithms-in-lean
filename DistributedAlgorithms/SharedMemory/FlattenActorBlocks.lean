import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

namespace DistributedAlgorithms.SharedMemory

open IOA
open ReadWriteWaitFree (Schedule Cofinal)

variable {n : Nat}

/-- Flatten a sequence of nonempty actor lists into an ordinary actor schedule. -/
noncomputable def flattenActorBlocks (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) : Schedule n := fun k =>
  ((Word.concatBlocks blocks nonempty).get? k).getD ((blocks 0).head (nonempty 0))

theorem flattenActorBlocks_at (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) (b i : Nat) (hi : i < (blocks b).length) :
    flattenActorBlocks blocks nonempty (Word.blockOffset blocks b + i) = (blocks b)[i] := by
  rw [flattenActorBlocks, Word.concatBlocks_get?_block nonempty b hi,
    List.getElem?_eq_getElem hi]
  rfl

private theorem schedule_take_eq_ofFn (σ : Schedule n) (r : Nat) :
    Schedule.take σ r = List.ofFn (fun i : Fin r => σ i.val) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Schedule.take, List.ofFn_succ_last, ih]; rfl

theorem flattenActorBlocks_take (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) (r : Nat) :
    Schedule.take (flattenActorBlocks blocks nonempty) (Word.blockOffset blocks r) =
      Word.blockPrefix blocks r := by
  rw [schedule_take_eq_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn, Word.blockPrefix_length]
  intro k hk _
  simp only [List.length_ofFn] at hk
  rw [List.getElem_ofFn, flattenActorBlocks, Word.concatBlocks_get?_of_lt nonempty hk]
  have len : k < (Word.blockPrefix blocks r).length := by
    simpa only [Word.blockPrefix_length] using hk
  rw [List.getElem?_eq_getElem len]
  rfl

/-- Flattening preserves exactly which actors occur cofinally. -/
theorem flattenActorBlocks_cofinal_iff (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) (i : Fin n) :
    Cofinal (flattenActorBlocks blocks nonempty) i ↔
      ∀ b, ∃ t ≥ b, i ∈ blocks t := by
  constructor
  · intro cofinal b
    obtain ⟨k, hb, hi⟩ := cofinal (Word.blockOffset blocks b)
    obtain ⟨t, j, hj, rfl⟩ := Word.blockOffset_exists_index nonempty k
    have ht : b ≤ t := by
      by_contra hnt
      have le := Word.blockOffset_mono blocks (show t + 1 ≤ b by omega)
      rw [Word.blockOffset_succ] at le
      omega
    rw [flattenActorBlocks_at blocks nonempty t j hj] at hi
    exact ⟨t, ht, hi ▸ List.getElem_mem hj⟩
  · intro cofinal k
    obtain ⟨t, ht, hi⟩ := cofinal k
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hi
    have le := (Word.le_blockOffset nonempty t).trans (Nat.le_add_right _ j)
    exact ⟨Word.blockOffset blocks t + j, ht.trans le,
      (flattenActorBlocks_at blocks nonempty t j hj).trans eq⟩

end DistributedAlgorithms.SharedMemory
