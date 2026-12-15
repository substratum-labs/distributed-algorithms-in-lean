import DistributedAlgorithms.GeneralComparisonRingLowerBound

open DistributedAlgorithms.Ring
open DistributedAlgorithms.ComparisonRingLowerBound
open DistributedAlgorithms.RingReplication
open DistributedAlgorithms.GeneralComparisonRingLowerBound

#check general_message_lower_bound
#check general_message_lower_bound_log_explicit

#print axioms matchChildIdx_spec
#print axioms blockLen_root_eq_n
#print axioms DistributedAlgorithms.RingReplication.generalId_injective
#print axioms advance_pair_val
#print axioms generalId_level_peers
#print axioms round_charge_le_roundSends_of_peers
#print axioms sumNat_ringWeight_nine_pow
#print axioms general_message_lower_bound
#print axioms generalId_log_injective
#print axioms general_message_lower_bound_log_explicit

-- The two kinds have different widths even though the ring closes exactly.
example : paramA 6571 2 = 71 ∧ paramB 6571 2 = 91 := by decide

example : blockLen 6571 2 2 .B = 6571 :=
  blockLen_root_eq_n (by decide) (by decide)

-- From the final block, offset 90 is the last process and offset 91 is the first.
example : blockStart 6571 2 2 80 = 6480 := by decide
example : pathRank 2 80 > pathRank 2 0 ∧
    blockType 2 80 = .B ∧ blockType 2 0 = .B := by decide
example :
    (advance (⟨6480, by decide⟩ : Fin 6571) 90).val = 6570 ∧
    (advance (⟨6480, by decide⟩ : Fin 6571) 91).val = 0 := by decide

-- The seam between the final and initial blocks has the same types and order
-- as an internal pair. The table must preserve the descending comparison.
example :
    matchChildIdx .B .B .B false = 7 ∧
      childRank 7 > childRank 8 ∧ childType .B 7 = .B ∧ childType .B 8 = .B := by decide

-- In an odd ring large enough to have one complete interior band, a round
-- can cross from weight 81 to weight 9, and the weight vanishes at the cap.
example : paramMin 531443 3 = 727 := by decide
example : ringWeight 3 727 726 = 81 := by
  exact ringWeight_base (by decide)
example : ringWeight 3 727 727 = 9 := by
  exact ringWeight_on_band (d := 3) (μ := 727) (h := 0) (j := 0)
    (by decide) (by decide) (by decide)
example : ringWeight 3 727 6543 = 0 := by
  unfold ringWeight
  rw [ite_eq_right (by decide : ¬6543 < 9 ^ (3 - 2) * 727)]
