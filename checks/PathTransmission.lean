import DistributedAlgorithms.PathTransmission

open DistributedAlgorithms.PathTransmission

-- First-match parsing must keep the first of two conflicting same-tag payloads.
example : parse (M := Nat) 1 [⟨1, 7⟩, ⟨1, 9⟩] = some 7 := by decide
-- Empty matches represent logical absence; arbitrary numeric tags remain executable.
example : parse (M := Nat) 1 [⟨99, 7⟩] = none := by decide

namespace PathTransmissionChecks
open DistributedAlgorithms.ConsistentBroadcast (count)

/-- One direct path, a two-hop path, and a three-hop path. -/
def mixed : Config 5 1 where
  source := 0
  destination := 4
  edge p q := decide (p ≠ q)
  paths i := if i = 0 then [0, 4] else if i = 1 then [0, 1, 4] else [0, 2, 3, 4]

def quiet (n : Nat) : Environment n Nat where
  good _ := true
  faulty _ _ _ := []

example : Valid mixed := by decide
example : InternallyDisjoint mixed := by decide
example : InjectivePaths mixed := by decide

/-- Destination vector in route-index order, for small executable observations. -/
def row {n f : Nat} (c : Config n f) (e : Environment n Nat) (input : Option Nat)
    (t : Nat) : List (Option Nat) :=
  (List.finRange (2 * f + 1)).map (run c e input t c.destination)

example : row mixed (quiet 5) (some 7) 0 = [none, none, none] := by decide
example : row mixed (quiet 5) (some 7) 1 = [some 7, none, none] := by decide
example : row mixed (quiet 5) (some 7) 2 = [some 7, some 7, none] := by decide
example : row mixed (quiet 5) (some 7) 3 = [some 7, some 7, some 7] := by decide
example : run mixed (quiet 5) (some 7) 1 1 1 = some 7 ∧
    run mixed (quiet 5) (some 7) 1 2 2 = some 7 ∧
    run mixed (quiet 5) (some 7) 2 3 2 = some 7 := by decide

/-- Direct physical-port enumeration: no use of the event counter. -/
def physicalCount {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (r : Nat) (old : State n f Nat) : Nat :=
  ((List.finRange n).map fun p =>
    if e.good p then ((List.finRange n).map fun q =>
      if p ≠ q then (port c e r old p q).length else 0).sum else 0).sum

def roundCounts {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (input : Option Nat) (rounds : Nat) : List Nat :=
  (List.range rounds).map fun r => (events c e r (run c e input (r - 1))).length

def physicalCounts {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (input : Option Nat) (rounds : Nat) : List Nat :=
  (List.range rounds).map fun r => physicalCount c e r (run c e input (r - 1))

example : roundCounts mixed (quiet 5) (some 7) 6 = [0, 3, 2, 1, 0, 0] := by decide
example : physicalCounts mixed (quiet 5) (some 7) 6 = [0, 3, 2, 1, 0, 0] := by decide
example : messages mixed (quiet 5) (some 7) 6 = 6 := by decide

/-- Bad predecessor 2 sends duplicates and an out-of-range tag. It also sends
matching tags on wrong predecessor ports and late traffic to finished routes. -/
def injected : Environment 5 Nat where
  good p := decide (p ≠ 2)
  faulty r p q :=
    if p = 2 ∧ r = 2 ∧ q = 3 then [⟨99, 100⟩, ⟨2, 9⟩, ⟨2, 11⟩]
    else if p = 2 ∧ q = 4 then [⟨0, 42⟩, ⟨1, 42⟩, ⟨2, 42⟩]
    else []

example : count (fun p => !injected.good p) = 1 := by decide
-- Full faulty list survives; first matching route 2 payload is 9, not 11.
example : port mixed injected 2 (run mixed injected (some 7) 1) 2 3 =
    [⟨99, 100⟩, ⟨2, 9⟩, ⟨2, 11⟩] := by decide
example : run mixed injected (some 7) 2 3 2 = some 9 := by decide
-- Sender 2's matching tag 1 is ignored when route 1 reads its predecessor 1.
example : parse 1 (port mixed injected 2 (run mixed injected (some 7) 1) 2 4) = some 42 ∧
    run mixed injected (some 7) 2 4 1 = some 7 := by decide
-- Honest vertex 3 forwards its old route-2 cache, not the global input 7.
example : port mixed injected 3 (run mixed injected (some 7) 2) 3 4 = [⟨2, 9⟩] := by decide
example : row mixed injected (some 7) 3 = [some 7, some 7, some 9] := by decide
-- Late matching traffic toward every already-finished route cannot overwrite it.
example : row mixed injected (some 7) 6 = [some 7, some 7, some 9] := by decide
example : decode 1 (run mixed injected (some 7) 6 4) = some 7 := by decide
example : roundCounts mixed injected (some 7) 6 = [0, 3, 1, 1, 0, 0] := by decide
example : physicalCounts mixed injected (some 7) 6 = [0, 3, 1, 1, 0, 0] := by decide
example : messages mixed injected (some 7) 6 = 5 := by decide

-- Silent input with one forged route: two absent votes beat the forged value.
example : row mixed injected none 4 = [none, none, some 9] := by decide
example : decode 1 (run mixed injected none 4 4) = none := by decide
-- The honest forward of a faulty injection counts, even with a silent source.
example : roundCounts mixed injected none 6 = [0, 0, 0, 1, 0, 0] := by decide
example : physicalCounts mixed injected none 6 = [0, 0, 0, 1, 0, 0] := by decide
example : messages mixed injected none 6 = 1 := by decide
example : messages mixed (quiet 5) none 6 = 0 := by decide

/-- Only an out-of-range tag on the designated bad port: scheduled write is none. -/
def outOfRange : Environment 5 Nat where
  good := injected.good
  faulty _ _ _ := [⟨99, 123⟩]

example : row mixed outOfRange (some 7) 4 = [some 7, some 7, none] := by decide
example : run mixed outOfRange (some 7) 2 3 2 = none := by decide
-- Empty matches overwrite even a pre-existing cache (raw one-step test).
example : step mixed outOfRange 2 (fun _ _ => some 55) 3 2 = none := by decide

/-- Repeating the direct path is a positive relay certificate. -/
def repeatedDirect : Config 2 1 where
  source := 0
  destination := 1
  edge p q := decide (p ≠ q)
  paths _ := [0, 1]

example : Valid repeatedDirect := by decide
example : InternallyDisjoint repeatedDirect := by decide
example : ¬ InjectivePaths repeatedDirect := by decide
example : row repeatedDirect (quiet 2) (some 8) 1 = [some 8, some 8, some 8] := by decide
example : decode 1 (run repeatedDirect (quiet 2) (some 8) 3 1) = some 8 := by decide
example : messages repeatedDirect (quiet 2) (some 8) 3 = 3 := by decide
example : physicalCounts repeatedDirect (quiet 2) (some 8) 4 = [0, 3, 0, 0] := by decide

/-- Zero-fault single-route specialization with arbitrary payload and time. -/
def zeroFaults : Config 3 0 where
  source := 0
  destination := 2
  edge p q := decide (p ≠ q)
  paths _ := [0, 1, 2]

example : Valid zeroFaults := by decide
example (input : Option Nat) (t : Nat) (ht : 2 ≤ t) :
    decode 0 (run zeroFaults (quiet 3) input t 2) = input := by
  exact reliable_transmission zeroFaults (quiet 3) input (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) t ht
example : messages zeroFaults (quiet 3) (some 3) 4 = 2 := by decide
example : physicalCounts zeroFaults (quiet 3) (some 3) 5 = [0, 1, 1, 0, 0] := by decide

/-- A shared faulty internal vertex corrupts a majority with just one fault. -/
def sharedBad : Config 3 1 where
  source := 0
  destination := 2
  edge p q := decide (p ≠ q)
  paths i := if i = 0 then [0, 2] else [0, 1, 2]

def sharedAttack : Environment 3 Nat where
  good p := decide (p ≠ 1)
  faulty _ _ _ := [⟨1, 9⟩, ⟨2, 9⟩]

example : Valid sharedBad := by decide
example : ¬ InternallyDisjoint sharedBad := by decide
example : count (fun p => !sharedAttack.good p) = 1 := by decide
example : count (fun i => !pathGood sharedBad sharedAttack i) = 2 := by decide
example : row sharedBad sharedAttack (some 7) 2 = [some 7, some 9, some 9] := by decide
example : decode 1 (run sharedBad sharedAttack (some 7) 2 2) = some 9 := by decide
example : physicalCounts sharedBad sharedAttack (some 7) 4 = [0, 3, 0, 0] := by decide

/-- Repeating a vertex can push arrival and events beyond the n−1 deadline. -/
def repeatedVertex : Config 3 0 where
  source := 0
  destination := 2
  edge p q := decide (p ≠ q)
  paths _ := [0, 1, 0, 2]

example : ¬ Valid repeatedVertex := by decide
example : row repeatedVertex (quiet 3) (some 7) 2 = [none] := by decide
example : row repeatedVertex (quiet 3) (some 7) 3 = [some 7] := by decide
example : messages repeatedVertex (quiet 3) (some 7) 3 = 3 := by decide
example : physicalCounts repeatedVertex (quiet 3) (some 7) 5 = [0, 1, 1, 1, 0] := by decide

-- Missing physical edges mask arbitrary bad packet lists.
def disconnected : Config 3 1 := { sharedBad with edge := fun _ _ => false }
example : port disconnected sharedAttack 2 (fun _ _ => some 7) 1 2 = [] := by decide
-- Raw self hops emit no events; round zero also remains physically empty.
def selfRoute : Config 2 0 where
  source := 0
  destination := 1
  edge _ _ := true
  paths _ := [0, 0, 1]
example : events selfRoute (quiet 2) 1 (fun _ _ => some 7) = [] := by decide
example : port mixed injected 0 (fun _ _ => some 7) 2 4 = [] := by decide

/-- Even adversarial data supplied for an honest identity is not appended. -/
def honestNoise : Environment 5 Nat where
  good _ := true
  faulty _ _ _ := [⟨0, 999⟩, ⟨1, 999⟩, ⟨2, 999⟩]
example : port mixed honestNoise 1 (initial mixed (some 7)) 0 4 = [⟨0, 7⟩] := by decide
example : row mixed honestNoise (some 7) 4 = [some 7, some 7, some 7] := by decide

/-- A nontrivial f=2 absence test: exactly f identical forged destination votes. -/
def twoFaults : Config 6 2 where
  source := 0
  destination := 5
  edge p q := decide (p ≠ q)
  paths i := if i = 0 then [0, 5]
    else [0, ⟨i.val, by have := i.isLt; omega⟩, 5]

def twoForgeries : Environment 6 Nat where
  good p := decide (p ≠ 1 ∧ p ≠ 2)
  faulty _ p _ := [⟨p.val, 9⟩]

example : Valid twoFaults := by decide
example : InternallyDisjoint twoFaults := by decide
example : count (fun p => !twoForgeries.good p) = 2 := by decide
example : row twoFaults twoForgeries none 5 = [none, some 9, some 9, none, none] := by decide
example : decode 2 (run twoFaults twoForgeries none 5 5) = none := by decide
example : messages twoFaults twoForgeries none 5 = 0 := by decide
example : physicalCounts twoFaults twoForgeries none 6 = [0, 0, 0, 0, 0, 0] := by decide

-- No threshold candidate: the decoder's explicitly specified default.
example : decode 1 (fun i => some (i.val + 10)) = none := by decide
-- Already-scheduled caches persist even if arbitrary raw old state differs elsewhere.
example : step mixed injected 5 (fun _ i => some (i.val + 10)) 4 0 = some 10 := by decide

-- Direct comparison, independent of the hard-coded expected count vectors above.
example : roundCounts mixed injected (some 7) 6 =
    physicalCounts mixed injected (some 7) 6 := by decide
example : roundCounts repeatedDirect (quiet 2) (some 8) 4 =
    physicalCounts repeatedDirect (quiet 2) (some 8) 4 := by decide
example : roundCounts repeatedVertex (quiet 3) (some 7) 5 =
    physicalCounts repeatedVertex (quiet 3) (some 7) 5 := by decide

end PathTransmissionChecks

#print axioms honest_path_position
#print axioms honest_path_persistent
#print axioms honest_path_delivery
#print axioms faulty_paths_le
#print axioms threshold_unique
#print axioms reliable_transmission
#print axioms events_unique_tags
#print axioms event_physical_port
#print axioms no_events_after
#print axioms messages_bound
#print axioms silent_messages
#print axioms transmission_guarantees
