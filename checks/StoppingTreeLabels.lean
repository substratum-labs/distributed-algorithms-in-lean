import DistributedAlgorithms.StoppingTreeLabels

namespace StoppingTreeLabelChecks
open DistributedAlgorithms.StoppingConsensus DistributedAlgorithms.StoppingTree

-- Only 0 has input true. Its last send reaches 1, whose last send reaches
-- 0 and 2. Process 2 processes all four rounds and stops in the next send.
private def input (i : Fin 4) : Bool := i == 0
private def stop (i : Fin 4) : Option Nat :=
  match i.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 4
  | _ => none

private def sends (_ : Nat) (j i : Fin 4) : Bool :=
  (j == 0 && i == 1) || (j == 1 && (i == 0 || i == 2))

private abbrev slot := treeRun input stop sends 3 4
private abbrev W := learnedValues input stop sends 3 4

private theorem root (i : Fin 4) : slot i [] = some (input i) :=
  lookup_root input stop sends 3 4 i

private theorem copy (l : List (Fin 4)) (j i : Fin 4)
    (due : l.length < 4 := by decide) (simple : (l ++ [j]).Nodup := by decide)
    (gate : live stop (l.length+1) i = true ∧ (j = i ∨ emitted stop sends l.length j i = true)
      := by decide) : slot i (l ++ [j]) = slot j l :=
  (final_child_eq input stop sends 3 i j l due simple).trans (ite_eq_left gate)

private theorem firstCopy : slot 1 [0] = some true := (copy [] 0 1).trans (root 0)
private theorem secondCopy : slot 2 [0,1] = some true := (copy [0] 1 2).trans firstCopy
private theorem thirdCopy : slot 3 [0,1,2] = some true := (copy [0,1] 2 3).trans secondCopy

private theorem missed (l : List (Fin 4)) (j i : Fin 4)
    (due : l.length < 4 := by decide) (simple : (l ++ [j]).Nodup := by decide)
    (processed : live stop (l.length+1) i = true := by decide)
    (noSend : j ≠ i ∧ emitted stop sends l.length j i = false := by decide) :
    slot i (l ++ [j]) = none :=
  (lemma_6_11_child_none_iff input stop sends 3 i j l due simple processed).mpr (.inr noSend)

-- Process 1 updated its first layer, then stopped. Its assigned value persists.
example : live stop 4 1 = false ∧ finalDecoration input stop sends 3 1 [0] = some (some true) := by
  refine ⟨by decide, ?_⟩
  rw [finalDecoration, ite_eq_left (by decide)]
  exact congrArg some firstCopy

-- A due send to 3 was missed. The sender's final root still has its input.
example : emitted stop sends 0 0 3 = false ∧ slot 0 [] = some true ∧
    finalDecoration input stop sends 3 3 [0] = some none := by
  refine ⟨by decide, root 0, ?_⟩
  rw [finalDecoration, ite_eq_left (by decide)]
  exact congrArg some (missed [] 0 3)

-- The 3-to-2 packet really contains three entries. Its [0] entry carries null.
example : treePacket stop sends 1 3 2 (treeRun input stop sends 3 1 3) =
      some [([0], none), ([1], some false), ([2], some false)] ∧
    slot 3 [0] = none ∧ finalDecoration input stop sends 3 2 [0,3] = some none := by
  refine ⟨by decide, missed [] 0 3, ?_⟩
  rw [finalDecoration, ite_eq_left (by decide)]
  exact congrArg some ((copy [0] 3 2).trans (missed [] 0 3))

-- The 3-to-2 send occurred, so the child's null certifies an assigned null at 3.
example : finalDecoration input stop sends 3 3 [0] = some none := by
  have assigned : finalDecoration input stop sends 3 2 ([0] ++ [3]) = some none := by
    rw [finalDecoration, ite_eq_left (by decide)]
    exact congrArg some ((copy [0] 3 2).trans (missed [] 0 3))
  exact (lemma_6_11_null_parent_or_missed input stop sends 3 assigned).resolve_right (by decide)

-- Process 3 missed 0 in the first round and copies that assigned null locally.
example : emitted stop sends 1 3 3 = false ∧
    finalDecoration input stop sends 3 3 [0,3] = some none ∧
    finalDecoration input stop sends 3 3 [0] = some none := by
  have assigned : finalDecoration input stop sends 3 3 ([0] ++ [3]) = some none := by
    rw [finalDecoration, ite_eq_left (by decide)]
    exact congrArg some ((copy [0] 3 3).trans (missed [] 0 3))
  exact ⟨by decide, assigned,
    (lemma_6_11_null_parent_or_missed input stop sends 3 assigned).resolve_right (by decide)⟩

-- In general, freezing before assignment leaves a raw empty child under either send outcome.
example {n : Nat} {V : Type} (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f : Nat) (i j : Fin n) (l : List (Fin n)) (due : l.length < f+1)
    (simple : (l ++ [j]).Nodup) (frozen : live s (l.length+1) i = false) :
    treeRun x s g f (f+1) i (l ++ [j]) = none :=
  (final_child_eq x s g f i j l due simple).trans (ite_eq_right (by simp [frozen]))

-- At send index 1, process 0 has already stopped. Both alternatives of the
-- unqualified raw-none implication fail for its child [0,1].
example : live stop 1 0 = false ∧ emitted stop sends 1 1 0 = true ∧ slot 0 [0,1] = none ∧
    finalDecoration input stop sends 3 0 [0,1] = none ∧
    ¬ (slot 1 [0] = none ∨ ((1 : Fin 4) ≠ 0 ∧ emitted stop sends 1 1 0 = false)) := by
  refine ⟨by decide, by decide, ?_, ite_eq_right (by decide), ?_⟩
  · exact (final_child_eq input stop sends 3 0 1 [0] (by decide) (by decide)).trans
      (ite_eq_right (by decide))
  · rw [firstCopy]
    decide

-- The prefix [0,1] ends at sender 1. Looking up [0] at observer 3 would fail.
example : slot 3 [0,1,2] = some true ∧ slot 1 [0] = some true ∧ slot 3 [0] = none :=
  ⟨thirdCopy, lemma_6_12_prefix input stop sends 3 (l := [0]) (j := 1) ⟨[2], rfl⟩ thirdCopy,
    missed [] 0 3⟩

-- Process 2 makes a local copy with no packet to itself. The parent supplies
-- an actual label omitting 2 for the same value in 2's tree.
example : treePacket stop sends 2 2 2 (treeRun input stop sends 3 2 2) = none ∧
    slot 2 [0,1,2] = some true ∧ (2 : Fin 4) ∉ [0,1] ∧ slot 2 [0,1] = some true :=
  ⟨by decide, (copy [0,1] 2 2).trans secondCopy, by decide, secondCopy⟩

private theorem inW {i : Fin 4} {l : List (Fin 4)} {a : Bool} (read : slot i l = some a) :
    a ∈ W i := by
  obtain ⟨_, member, bound⟩ := report_history input stop sends 3 4 i l a read
  exact List.mem_filterMap.mpr ⟨l, List.mem_flatMap.mpr
    ⟨l.length, List.mem_range.mpr (Nat.lt_succ_of_le bound), member⟩, read⟩

-- Compare one slot and both possible values of W at the very same deadline.
example : (events stop).length ≤ 3 ∧ stop 2 = some 4 ∧ live stop 4 2 = true ∧ live stop 4 3 = true ∧
    slot 2 [0,1] ≠ slot 3 [0,1] ∧ (∀ a, a ∈ W 2 ↔ a ∈ W 3) := by
  refine ⟨by decide, rfl, by decide, by decide, ?_, ?_⟩
  · rw [secondCopy, show slot 3 [0,1] = none from missed [0] 1 3]
    decide
  · intro a
    cases a with
    | false => exact ⟨fun _ => inW (root 3), fun _ => inW (root 2)⟩
    | true => exact ⟨fun _ => inW thirdCopy, fun _ => inW secondCopy⟩

-- An optional input can itself be none. Both its assignment and its decision
-- are present, with a distinct protocol default.
example : let x := fun _ : Fin 1 => (none : Option Bool)
    let s := fun _ : Fin 1 => (none : Option Nat)
    let g := fun (_ : Nat) (_ _ : Fin 1) => false
    finalDecoration x s g 0 0 [0] = some (some none) ∧ treeDecision x s g (some true) 0 0 = some none := by
  decide

-- The existing cost theorems apply to the concrete execution and its uncompressed entries.
example {n : Nat} {V : Type} (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat) :
    packetMessages x s g f t ≤ min t (f+1) * n * (n-1) := by
  simpa only [Nat.mul_assoc] using packetMessages_bound x s g f t

example {n : Nat} {V : Type} (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f h : Nat) (j : Fin n) : (bundle h j (treeRun x s g f h j)).length ≤ (n-1)^h :=
  bundle_length_le_pow h j _

#print axioms lookup_root
#print axioms final_child_eq
#print axioms lemma_6_11_child_some
#print axioms lemma_6_11_child_none_iff
#print axioms lemma_6_11_assigned_null
#print axioms lemma_6_11_null_parent_or_missed
#print axioms lemma_6_12_prefix
#print axioms lemma_6_12_origin
#print axioms lemma_6_12_omits_observer
#print axioms lemma_6_13_learned_values_agree

-- Ordinary EIGStop, Theorem 6.14 and the two communication units.
#print axioms decision_matches_full
#print axioms observation_matches_full
#print axioms DistributedAlgorithms.StoppingTree.agreement
#print axioms DistributedAlgorithms.StoppingTree.termination
#print axioms DistributedAlgorithms.StoppingTree.unanimous_validity
#print axioms packetMessages_bound
#print axioms bundle_length_le_pow

end StoppingTreeLabelChecks
