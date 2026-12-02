import DistributedAlgorithms.TwoRoundViews
import DistributedAlgorithms.ByzantineCover
import DistributedAlgorithms.ByzantineWhole
open DistributedAlgorithms.ByzantineTree
open DistributedAlgorithms.TwoRoundViews
open DistributedAlgorithms.TwoRoundViews.Party

example : view ones a = ⟨true,true,false,false,false⟩ := by decide
example : view splitWorld a = ⟨true,true,false,false,false⟩ := by decide
example : view zeros c = ⟨false,true,false,true,true⟩ := by decide
example : view splitWorld c = ⟨false,true,false,true,true⟩ := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([0],some 3),([1],some 7)]) [0] = some 3 := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([1],some 7),([0],some 3)]) [0] = some 3 := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([0],some 3),([1],some 7),([1],some 7)]) [0] = none := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([0],some 3)]) [0] = none := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([0],some 3),([1],some 7),([2],some 9)]) [0] = none := by decide
example : parsePacket 1 (2 : Fin 3) (some [([0],none),([1],some 7)]) = some [([0],none),([1],some 7)] := by decide
example : parsePacket 1 (2 : Fin 3) (some [([0],none),([1],some 7),([1],some 7)]) = none := by decide
example : wholeLookup 1 (2 : Fin 3) (some [([0],none),([1],some 7)]) [0] = none := by decide
private def wires (_ : Nat) (_ _ : Fin 3) : Option (List (List (Fin 3) × Option Nat)) := none
example : wholeHistory (fun _ : Fin 3 => 4) (fun p => p != 2) wires 2 0 [2,1] = none := by decide
example : Covered (fun l : List (Fin 3) => l.length = 1) 1 [] := by simp [Covered]
example : Covered (fun l : List (Fin 3) => l = [0]) 0 [0] := by simp [Covered]
#print axioms no_decision_rules
#print axioms covered_iff_paths
#print axioms subtree_cover_common
#print axioms honest_ended_cover
#print axioms agreement_via_honest_cover
#print axioms whole_history_eq
#print axioms whole_agreement
#print axioms whole_unanimity
#print axioms whole_termination
-- An optional user value may itself be absent while the decoration is present.
example : wholeLookup 1 (2 : Fin 3)
    (some [([0], some (none : Option Nat)), ([1], some (some 7))]) [0] =
    some (none : Option Nat) := by decide
example : wholeLookup 1 (2 : Fin 3)
    (some [([0],some 3),([1,0],some 7)]) [0] = none := by decide
