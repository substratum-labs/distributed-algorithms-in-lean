import DistributedAlgorithms.SparseCorrespondence
import DistributedAlgorithms.SparseTraffic

open DistributedAlgorithms.SparseStopping

def never {n : Nat} : DistributedAlgorithms.StoppingConsensus.Schedule n := fun _ => none
def fragments {n : Nat} : DistributedAlgorithms.StoppingConsensus.PartialSends n := fun _ _ _ => false

def inputs (v : Fin 3) : Nat := v.val
example : (run inputs never fragments 2 1 2).witness = some 0 := by decide
example : payload inputs never fragments 2 1 2 = some 0 := by decide
example : payload inputs never fragments 2 2 2 = none := by decide

-- Last-round receipts affect the decision, but cannot be relayed after f = 0.
example : decision inputs never fragments 99 0 0 = some 99 := by decide
example : payload inputs never fragments 0 1 0 = none := by decide
example : decision (fun _ : Fin 1 => 7) never fragments 99 0 0 = some 7 := by decide

-- No disagreement means no second broadcast.
example : payload (fun _ : Fin 3 => 7) never fragments 2 1 0 = none := by decide

-- Port 0 crashes in its own send, reaching port 1 only; port 1 relays in round 1.
def stopFirst (v : Fin 3) : Option Nat := if v = 0 then some 0 else none
def part0 (_ : Nat) (u v : Fin 3) : Bool := u == 0 && v == 1
def twoInputs (v : Fin 3) : Nat := if v = 0 then 1 else 0
example : (run twoInputs stopFirst part0 2 1 1).witness = some 1 := by decide
example : (run twoInputs stopFirst part0 2 1 2).witness = none := by decide
example : payload twoInputs stopFirst part0 2 1 1 = some 1 := by decide
example : (run twoInputs stopFirst part0 2 2 2).witness = some 1 := by decide
example : payload twoInputs stopFirst part0 2 2 1 = none := by decide

-- A crash in the pending relay can withhold that witness from a live receiver.
def stopRelay (v : Fin 4) : Option Nat := if v = 0 then some 0 else if v = 1 then some 1 else none
def partRelay (t : Nat) (u v : Fin 4) : Bool := (t == 0 && u == 0 && v == 1) || (t == 1 && u == 1 && v == 2)
def relayInputs (v : Fin 4) : Nat := if v = 0 then 1 else 0
example : packet stopRelay partRelay 1 (payload relayInputs stopRelay partRelay 3 1) 1 2 = some 1 := by decide
example : packet stopRelay partRelay 1 (payload relayInputs stopRelay partRelay 3 1) 1 3 = none := by decide
example : payload relayInputs stopRelay partRelay 3 2 1 = none := by decide

#print axioms own_delivery
#print axioms witness_delivery
#print axioms packet_crash_round
#print axioms run_retains
#print axioms install_receipt_conflict

-- Compression keeps one conflict, while the basic evidence contains both.
example : (run inputs never fragments 4 1 2).witness = some 0 ∧
    DistributedAlgorithms.StoppingConsensus.run inputs never fragments 1 2 = [2, 0, 1] ∧
    decision inputs never fragments 99 4 2 =
      DistributedAlgorithms.StoppingConsensus.decision inputs never fragments 99 4 2 := by decide
-- This is one concrete separation, not a universal exact-cost claim.
example : messages inputs never fragments 2 3 = 12 ∧
    DistributedAlgorithms.StoppingConsensus.messages (never (n := 3)) fragments 3 = 18 := by decide

-- The observation horizon caps all traffic, even if a longer prefix is queried.
example : messages inputs never fragments 2 8 = messages inputs never fragments 2 3 := by decide
#print axioms pending_among_survivors
#print axioms witness_origin
#print axioms witness_in_full
#print axioms quiet_only_own
#print axioms decision_matches_full
#print axioms unique_rebroadcast
#print axioms sender_cost
#print axioms messages_bound
#print axioms agreement
#print axioms unanimous_validity
#print axioms termination
