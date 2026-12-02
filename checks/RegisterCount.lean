import DistributedAlgorithms.MutualExclusion.RegisterCount

open DistributedAlgorithms.SharedMemory.LocalReplay (Signature)
open DistributedAlgorithms.IOA
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.RegisterCount

#check lemma_10_29
#check lemma_10_30
#check lemma_10_31
#check theorem_10_32
#print axioms lemma_10_29
#print axioms lemma_10_30
#print axioms lemma_10_31
#print axioms theorem_10_32

private def testSignature : Signature 1 where
  Var := Unit
  Value _ := Bool
  Proc _ := Unit
  User _ := Unit
  Port _ _ := Unit
  Local _ := Unit
  Access _ _ := Bool
  Private _ := Unit

private def testMachine : Machine testSignature where
  procStart _ _ := True
  varStart _ _ := True
  userStart _ _ := True
  procInit _ := ⟨(), trivial⟩
  varInit _ := ⟨false, trivial⟩
  userInit _ := ⟨(), trivial⟩
  port _ _ _ := True
  localStep _ _ _ := True
  ready _ _ := True
  outcome write _ old _ value := value = (if (show Bool from write) then true else old)
  accessTotal a _ _ old := ⟨(), if (show Bool from a) then true else old, rfl⟩
  userPort _ _ _ := True
  privateStep _ _ _ := True
  procInput _ _ := ⟨(), trivial⟩
  userInput _ _ := ⟨(), trivial⟩

private def testReadWrite : ReadWrite testMachine where
  kind write := if (show Bool from write) then .write else .read
  read_preserves := by
    intro _ _ a p v q w kind outcome
    cases a
    · exact outcome
    · cases kind
  write_oblivious := by
    intro _ _ a p v v' q w kind outcome
    cases a
    · cases kind
    · exact outcome

private def state (value : Bool) : Config (cyclic testSignature) :=
  (⟨fun _ => (), fun _ => value⟩, fun _ => .remainder)

private def writeTrue : Label testSignature := ⟨0, .access () true⟩

-- Writing true over true leaves the heap unchanged, yet this is a write.
example : (closed testMachine (cyclic testSignature)).step (state true) writeTrue (state true) ∧
    WritesVar testReadWrite writeTrue () ∧ (state true).1.heap = (state true).1.heap := by
  exact ⟨⟨⟨⟨trivial, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
    ⟨rfl, rfl⟩, rfl⟩

-- The identical write can replace false with true.
example : (closed testMachine (cyclic testSignature)).step (state false) writeTrue (state true) ∧
    (state false).1.heap ≠ (state true).1.heap := by
  refine ⟨⟨⟨⟨trivial, rfl, ?_⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, ?_⟩
  · intro y ne
    cases y
    exact (ne rfl).elim
  · intro h
    have eq := congrFun h ()
    cases eq

#check multi_writer_register_count
#print axioms drain_to_idle
#print axioms block_erases_covered_diff
#print axioms block_preserves_uncovered_diff
#print axioms exists_poised_outside_cover
#print axioms covering_induction
#print axioms multi_writer_register_count

private theorem write_true_step :
    (closed testMachine (cyclic testSignature)).step (state true) writeTrue (state true) :=
  ⟨⟨⟨trivial, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

-- The pending write can erase the difference even when it was a no-op
-- in the baseline memory.
example : ∃ (as bs : List (Label testSignature)) (u v : Config (cyclic testSignature)),
    Execution (closed testMachine (cyclic testSignature)) (state true) as u ∧
    Execution (closed testMachine (cyclic testSignature)) (state false) bs v ∧
    u.1.heap = v.1.heap := by
  let cover : PrefixCover testMachine testReadWrite 1 (state true) := {
    cell _ _ := ()
    inj := by
      intro i j _ _ _
      exact Subsingleton.elim i j
    poised := by
      intro i _
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      exact ⟨true, rfl, state true, write_true_step⟩ }
  obtain ⟨as, bs, u, v, hU, _, hV, _, agree, _, _⟩ :=
    block_erases_covered_diff testReadWrite (Nat.le_refl 1) cover
      (u := state false) (P := fun _ => True) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (by
        intro y hy
        cases y
        exact (hy ⟨0, by decide, rfl⟩).elim)
  exact ⟨as, bs, u, v, hU, hV, agree.2⟩

-- With the same two memory states and no pending write, the difference survives.
example : ∃ (as bs : List (Label testSignature)) (u v : Config (cyclic testSignature)),
    Execution (closed testMachine (cyclic testSignature)) (state true) as u ∧
    Execution (closed testMachine (cyclic testSignature)) (state false) bs v ∧
    v.1.heap () ≠ u.1.heap () := by
  let cover : PrefixCover testMachine testReadWrite 0 (state true) := {
    cell _ h := (Nat.not_lt_zero _ h).elim
    inj := fun h _ _ => (Nat.not_lt_zero _ h).elim
    poised := fun _ h => (Nat.not_lt_zero _ h).elim }
  exact block_preserves_uncovered_diff testReadWrite (Nat.zero_le 1) cover
    (u := state false) (fun _ h => (Nat.not_lt_zero _ h).elim)
    (by
      rintro ⟨i, h, _⟩
      exact Nat.not_lt_zero i.val h)
    (by
      change false ≠ true
      decide)
