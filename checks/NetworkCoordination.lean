import DistributedAlgorithms.NetworkCoordination
open DistributedAlgorithms DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission
open DistributedAlgorithms.NetworkCoordination

#print axioms no_agreement_of_distinct
#print axioms no_agreement_of_two_le
#print axioms singleton_satisfies

-- Every node sends; each recipient stores whether sender 2 reached it.
def fixture (loops : Bool) : Protocol 3 Bool Bool Bool where
  edge := fun u v => loops || u != v
  init := fun _ _ => false
  send := fun _ _ _ => some true
  update := fun _ _ inbox => (inbox 2).isSome

example : Omission.run (fixture false) (fun _ => false) (roundPrefix 1) 1 1 = true := by decide
example : Omission.run (fixture false) (fun _ => false) (midpoint 0 0) 1 1 = false := by decide
example : Omission.run (fixture false) (fun _ => false) (midpoint 0 0) 1 0 = true := by decide
example : Omission.run (fixture false) (fun _ => false) (roundPrefix 0) 1 0 = false := by decide
example : Omission.run (fixture true) (fun _ => false) (roundPrefix 1) 1 2 = true := by decide
example : Omission.run (fixture true) (fun _ => false) (midpoint 0 0) 1 2 = false := by decide
example (t : Nat) : Omission.run (fixture true) (fun _ => false) (roundPrefix 1) t 0 =
    Omission.run (fixture true) (fun _ => false) (midpoint 0 0) t 0 := first_edit _ _ _ _ _
example (t : Nat) : Omission.run (fixture true) (fun _ => false) (midpoint 0 0) t 1 =
    Omission.run (fixture true) (fun _ => false) (roundPrefix 0) t 1 := second_edit _ _ _ _ _ (by decide) _
