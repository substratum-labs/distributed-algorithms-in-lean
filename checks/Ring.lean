import DistributedAlgorithms

#print axioms DistributedAlgorithms.Anonymous.no_unique_leader
#print axioms DistributedAlgorithms.LCR.packet_path
#print axioms DistributedAlgorithms.LCR.announces_iff
#print axioms DistributedAlgorithms.LCR.elects_maximum
#print axioms DistributedAlgorithms.LCR.quiet
#print axioms DistributedAlgorithms.LCR.messages_le_square

-- The clockwise order is 3 → 1 → 2 → 3. The send counts are 3, 1, 1, 0.
private def sample (i : Fin 3) : Nat := [3, 1, 2][i.val]'i.isLt
example : ([0, 1, 2, 3] : List Nat).map (DistributedAlgorithms.LCR.sends sample) = [3, 1, 1, 0] := by decide
example : DistributedAlgorithms.LCR.messages sample 5 = 5 := by decide
example : DistributedAlgorithms.LCR.outgoing sample 2 (DistributedAlgorithms.Ring.prev (0 : Fin 3)) = some 3 := by decide
example : DistributedAlgorithms.LCR.messages (fun _ : Fin 1 => 42) 4 = 1 := by decide

#print axioms DistributedAlgorithms.LCR.messages_le_triangular
#print axioms DistributedAlgorithms.LCR.messages_eq_triangular_of_descending
#print axioms DistributedAlgorithms.LCR.messages_descending_witness

-- A rotated descending ring with gaps: 4 → 1 → 9 → 6 → 4.
private def rotated (i : Fin 4) : Nat := [4, 1, 9, 6][i.val]'i.isLt
example : ([0, 1, 2, 3, 4] : List Nat).map (DistributedAlgorithms.LCR.sends rotated) =
    [4, 3, 2, 1, 0] := by decide
example : DistributedAlgorithms.LCR.messages rotated 7 = 10 := by decide
