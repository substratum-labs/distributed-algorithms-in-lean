import DistributedAlgorithms.CoordinationInformation

open DistributedAlgorithms.CausalClipping
open DistributedAlgorithms.CoordinationInformation
open DistributedAlgorithms.Omission

private def pairEdge (u v : Fin 2) : Bool := u != v
private def lineEdge (u v : Fin 3) : Bool := u.val + 1 == v.val
private def reverseOrder : Mask 3 := fun t u _ => t == 1 - u.val

example : informationLevel pairEdge (fun _ => true) allBlocked 0 0 = 1 := by decide
example : informationLevel pairEdge (fun _ => false) allOpen 2 0 = 0 := by decide
example : informationLevel pairEdge (fun _ => true) allOpen 1 0 = 2 := by decide
example : informationLevel pairEdge (fun _ => true) allOpen 1 1 = 2 := by decide

example :
    informationLevel pairEdge (clipInput pairEdge allOpen 1 0 (fun _ => true))
      (clipMask pairEdge allOpen 1 0) 1 1 = 1 := by decide

example :
    informationLevel pairEdge (clipInput pairEdge allBlocked 0 0 (fun _ => true))
      (clipMask pairEdge allBlocked 0 0) 0 1 = 0 := by decide

example : informationLevel lineEdge (fun v => v == 0) allOpen 2 2 = 2 := by decide
example : informationLevel lineEdge (fun v => v == 0) reverseOrder 2 2 = 0 := by decide
example : minInformationLevel lineEdge (fun v => v == 0) allOpen 2 (by decide) = 1 :=
  by decide

#print axioms informationLevel
#print axioms hasHeight_iff_le_informationLevel
#print axioms informationLevel_eq_zero_iff
#print axioms informationLevel_clip
#print axioms exists_laggard_in_clipped
#print axioms minInformationLevel_le
#print axioms voteProb_le_informationLevel_mul
#print axioms allTrueProb_le_informationLevel_mul
#print axioms allTrueProb_le_minInformationLevel_mul
