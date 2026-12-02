import DistributedAlgorithms.CompactTraffic

open DistributedAlgorithms ByzantineLower ByzantineConnectivity NetworkSimulation WindowTraffic
open MultiplexedTransmission (Config Packet)

#print axioms CompactTraffic.encode_length
#print axioms CompactTraffic.baseline_encode_length
#print axioms CompactTraffic.decode_encode
#print axioms CompactTraffic.decode_goodPort
#print axioms CompactTraffic.decode_goodPort_eq_baseline
#print axioms CompactTraffic.bits_eq
#print axioms CompactTraffic.baseline_bits_eq
#print axioms CompactTraffic.bits_lt_baseline_iff
#print axioms CompactTraffic.bits_eq_zero_iff
#print axioms CompactTraffic.bits_of_silent
#print axioms CompactTraffic.bits_complete_windows_le

-- Shared record and prefix lemmas exposed by the baseline module.
#print axioms EncodedTraffic.readData_append
#print axioms EncodedTraffic.reportData_length
#print axioms EncodedTraffic.prefix_add
#print axioms EncodedTraffic.prefix_mul
#print axioms EncodedTraffic.prefix_entries
#print axioms EncodedTraffic.payloadBits_le

namespace CompactTrafficChecks

private abbrev rep := Function.Embedding.refl (List Bool)
private abbrev Reports := List (Packet (List Bool))

private def digits (bs : List Bool) : String :=
  String.ofList (bs.map fun b => if b then '1' else '0')

-- Each expected wire string and packet list is supplied by the fixture.
private def checkFrame (w v : Nat) (xs expected : Reports) (compact baseline : String) : Bool :=
  let cs := CompactTraffic.encode rep w v xs
  let bs := EncodedTraffic.encode rep w v xs
  xs == expected && digits cs == compact && digits bs == baseline &&
    CompactTraffic.decode w v cs == some expected && EncodedTraffic.decode w v bs == some expected

-- All tags have width zero. A single zero terminates an empty payload.
-- In the three-record frame the two identical reports straddle a different one.
private def emptyReport : Packet (List Bool) := ⟨0, 0, 0, []⟩
private def ordered : Reports := [emptyReport, ⟨0, 0, 0, [true, false]⟩, emptyReport]
#guard checkFrame 0 0 [] [] "" ""
#guard checkFrame 0 0 [emptyReport] [emptyReport] "0" "100"
#guard checkFrame 0 0 ordered ordered "0111000" "10111100100"

-- Malformed wire frames. Each two-bit tag can be cut short. A complete
-- first record cannot hide an incomplete second record.
#guard CompactTraffic.decode 2 2 [true] == none
#guard CompactTraffic.decode 2 2 [true, false, true] == none
#guard CompactTraffic.decode 2 2 [true, false, true, false, true] == none
#guard CompactTraffic.decode 2 2 [true, false, true, false, true, false] == none
#guard CompactTraffic.decode 2 2 [true, false, true, false, true, false, false, true] == none
#guard CompactTraffic.decode 0 0 [false, true] == none      -- dangling escape after a record
#guard CompactTraffic.decode 0 0 [false, true, false] == none  -- missing payload terminator

private def line (n f : Nat) : Config n f where
  edge p q := p.val + 1 == q.val || q.val + 1 == p.val
  paths s d _ :=
    if s ≤ d then (List.finRange n).filter fun p => decide (s ≤ p ∧ p ≤ d)
    else ((List.finRange n).filter fun p => decide (d ≤ p ∧ p ≤ s)).reverse

private def constantSend (n : Nat) (message : Option (List Bool)) : Protocol n Unit (List Bool) where
  init _ _ := ()
  send _ _ _ _ := message
  next _ _ _ _ := ()
  decide _ _ _ := none

private def costs {n : Nat} {S : Type} (w v : Nat) (K : Protocol n S Reports)
    (r : Run n Reports) (H : Nat) : Nat × Nat :=
  (CompactTraffic.bits rep w v K r H, EncodedTraffic.bits rep w v K r H)

-- On two honest ports, each empty payload costs three compact bits. The
-- next one-round window sends again. The route field has width zero.
private abbrev pair := masked (line 2 0).edge (compiled (constantSend 2 (some [])) (line 2 0))
private def honest : Run 2 Reports where
  input _ := false
  good _ := true
  faultyWire _ _ _ := none

#guard checkFrame 1 0 (goodPort pair honest 0 0 1) [⟨0, 1, 0, []⟩] "010" "10100"
#guard checkFrame 1 0 (goodPort pair honest 0 1 0) [⟨1, 0, 0, []⟩] "100" "11000"
#guard costs 1 0 pair honest 0 == (0, 0)
#guard costs 1 0 pair honest 1 == (6, 10)
#guard costs 1 0 pair honest 2 == (12, 20)

-- The three-node line has silent virtual sends. Faulty node 0 supplies a
-- packet list on physical port 0 → 1 in round 0. Node 1 can relay in round 1.
private abbrev physical := masked (line 3 1).edge (compiled (constantSend 3 none) (line 3 1))
private def inject (xs : Reports) : Run 3 Reports where
  input _ := false
  good p := p != 0
  faultyWire rho p q := if rho = 0 ∧ p = 0 ∧ q = 1 then some xs else none

private def relay (bs : List Bool) : Packet (List Bool) := ⟨0, 2, 1, bs⟩
private def otherRoute : Packet (List Bool) := ⟨0, 2, 2, []⟩
private def badTag : Packet (List Bool) := ⟨0, 2, 3, []⟩
private def mixed := inject [badTag, relay [true, false], relay [false], otherRoute]

-- Route 3 fits two bits but lies outside the compiler's routes 0, 1, 2.
-- This complete wire record parses. On injection the packet model ignores
-- that tag and takes the first matching payload for route 1.
#guard checkFrame 2 2 [badTag] [badTag] "0001110" "100011100"
#guard checkFrame 2 2 (goodPort physical mixed 0 0 1) [] "" ""
#guard checkFrame 2 2 (goodPort physical mixed 1 1 2) [relay [true, false], otherRoute]
  ("00011011100" ++ "0001010") ("100011011100" ++ "10001010" ++ "0")
#guard checkFrame 2 2 (goodPort physical mixed 2 1 2) [] "" ""
#guard costs 2 2 physical mixed 1 == (0, 0)
#guard costs 2 2 physical mixed 2 == (18, 21)
#guard costs 2 2 physical mixed 3 == (18, 21)

-- Same final hop and single legitimate route with payload lengths 0 and 9.
-- Either framing still pays two more bits for each represented payload bit.
#guard checkFrame 2 2 (goodPort physical (inject [relay []]) 1 1 2) [relay []]
  "0001100" "100011000"
#guard costs 2 2 physical (inject [relay []]) 2 == (7, 9)
#guard costs 2 2 physical (inject [relay (List.replicate 9 true)]) 2 == (25, 27)

end CompactTrafficChecks
