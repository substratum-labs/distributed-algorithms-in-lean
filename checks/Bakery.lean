import DistributedAlgorithms

open DistributedAlgorithms.MutualExclusion
open Bakery

#check reg_write_iff
#check reg_read_iff
#check lemma_10_24
#check lemma_10_25
#check lemma_10_26
#check lemma_10_27
#check theorem_10_28

#print axioms lemma_10_24
#print axioms lemma_10_25
#print axioms lemma_10_26
#print axioms lemma_10_27
#print axioms theorem_10_28

private theorem peer_ne : (1 : Fin 2) ≠ 0 := by decide

-- A high choosing flag delays the first poll. The separate number poll,
-- once reached, uses only the number register and can pass a zero ticket.
example :
    ((Access.readWaitChoosing 1 peer_ne).result (.waitChoosing 1 1) true).1 =
      .waitChoosing 1 1 := rfl

example :
    ((Access.readWaitNum 1 peer_ne).result (.waitNum 1 1) 0).1 = .grant 1 := rfl

example :
    ((Access.readWaitNum (0 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)).result
      (.waitNum 0 3) 3).1 = .waitNum 0 3 := rfl

example : beginScan (n := 1) 0 = .writeNum 0 := (singleton_skips_scans 1).1

#check doorway_wait_free
#check fifo_after_doorway
#check bounded_bypass
#check early_arrival_inversion

#print axioms doorway_wait_free
#print axioms fifo_after_doorway
#print axioms bounded_bypass
#print axioms early_arrival_inversion

#check trying_time_bound
#print axioms trying_time_bound

-- The singleton cannot pay a residence charge to another process.
open scoped NNReal in
example (U : Collection (signature 1)) (ℓ c : DistributedAlgorithms.IOA.Duration) :
    TryingTimeBound (tasks (machine 1) U) ℓ c (25 * ℓ.val) := by
  simpa using trying_time_bound 1 U ℓ c
