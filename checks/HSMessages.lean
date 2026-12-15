import DistributedAlgorithms.HSMessages

open DistributedAlgorithms.HS

set_option maxRecDepth 4096

-- The general theorem counts the evaluator's actual list entries at every boundary.
example {n : Nat} [NeZero n] (ids : Fin n → Nat) (distinct : Function.Injective ids)
    (t : Nat) :
    messageCount ids t ≤ 4 * n + 8 * n * Nat.clog 2 n :=
  messageCount_le_logarithmic ids distinct t

-- Coincident left and right destinations still consume two hop occurrences.
example : messageCount (n := 1) (fun _ => 9) 0 = 2 := by decide
example : messageCount (n := 1) (fun _ => 9) 5 = 2 := by decide
example : messageCount (n := 2) (fun i => if i.val = 0 then 9 else 2) 0 = 4 := by decide
example : messageCount (n := 2) (fun i => if i.val = 0 then 9 else 2) 10 = 10 := by decide

-- Non-power-of-two ring sizes can finish in a covering phase.
example : messageCount (n := 3) (fun i => if i.val = 1 then 9 else i.val) 15 = 23 := by decide
example : messageCount (n := 5) (fun i => if i.val = 0 then 1 else
    if i.val = 1 then 4 else if i.val = 2 then 2 else if i.val = 3 then 5 else 3) 25 = 55 := by decide

#print axioms DistributedAlgorithms.HS.execInv_execute
#print axioms DistributedAlgorithms.HS.prefixMessages_add_potential_le
#print axioms DistributedAlgorithms.HS.launchers_card_bound
#print axioms DistributedAlgorithms.HS.messageCount_eq_sum
#print axioms DistributedAlgorithms.HS.messageCount_le_logarithmic
#print axioms DistributedAlgorithms.HS.flight_sum_le_logarithmic
