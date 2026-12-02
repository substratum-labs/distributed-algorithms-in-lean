import DistributedAlgorithms.EncodedTraffic

open DistributedAlgorithms ByzantineLower ByzantineConnectivity NetworkSimulation WindowTraffic
open MultiplexedTransmission (Config Packet)

#print axioms EncodedTraffic.decode_encode
#print axioms EncodedTraffic.goodPort_fits
#print axioms EncodedTraffic.decode_goodPort
#print axioms EncodedTraffic.encode_length
#print axioms EncodedTraffic.bits_eq
#print axioms EncodedTraffic.port_length_le_bits
#print axioms EncodedTraffic.bits_complete_windows_le
#print axioms EncodedTraffic.compiledEIG_bits_le
#print axioms EncodedTraffic.compiledEIG_bits_and_decision

namespace EncodedTrafficChecks

private abbrev rep := Function.Embedding.refl (List Bool)

-- A known bit pattern distinguishes least-significant-first from the reverse.
-- Both copies of an empty payload survive. Here 2 is a nonzero route tag.
private def packet : Packet (List Bool) := ⟨2, 1, 2, []⟩
private def report := [true, false, true, true, false, false, true, false]
#guard EncodedTraffic.encode rep 2 2 [packet, packet] == report ++ report ++ [false]
#guard EncodedTraffic.decode 2 2 (report ++ report ++ [false]) == some [packet, packet]
#guard EncodedTraffic.decode 2 2 [] == some []
#guard EncodedTraffic.decode 2 2 [false] == none
#guard EncodedTraffic.decode 2 2 report == none
#guard EncodedTraffic.decode 2 2 (report ++ [false, false]) == none
#guard EncodedTraffic.decode 2 2 [true, true] == none
#guard EncodedTraffic.decode 0 0 [true, true] == none

/-- Three nodes on a line. Every route index uses the same simple path.
For (0,2), all three route indices share the internal vertex 1. -/
def line : Config 3 1 where
  edge p q := p.val + 1 == q.val || q.val + 1 == p.val
  paths s d _ := if s = 0 ∧ d = 2 then [0, 1, 2] else
    if s = 2 ∧ d = 0 then [2, 1, 0] else [s, d]

def silent : Protocol 3 Unit (List Bool) where
  init _ _ := ()
  send _ _ _ _ := none
  next _ _ _ _ := ()
  decide _ _ _ := none

/-- Node 0 alone is faulty. Its first-hop injection names route 1 of (0,2).
The sender, recipient and round of physical delivery remain port metadata. -/
def injected (payload : List Bool) : Run 3 (List (Packet (List Bool))) where
  input _ := false
  good p := p != 0
  faultyWire rho p q := if rho = 0 ∧ p = 0 ∧ q = 1 then some [⟨0, 2, 1, payload⟩] else none

abbrev physical := masked line.edge (compiled silent line)

theorem relay_hypotheses (bs : List Bool) :
    MultiplexedTransmission.Valid line ∧ ¬ MultiplexedTransmission.InternallyDisjoint line ∧
      faultCount (injected bs) = 1 :=
  ⟨by decide, by decide, show faultCount (injected []) = 1 from by decide⟩

/-- The real cache at good node 1 forwards the arbitrary payload on the final
hop at rho=1. The next boundary at H=2 resets that cache. -/
theorem relay_port (bs : List Bool) :
    goodPort physical (injected bs) 1 1 2 = [⟨0, 2, 1, bs⟩] := by rfl

/-- Fixed n=3, f=1, H=2, widths (2,2), one budgeted fault, and silent virtual
sends. Varying only the injected data makes the honest prefix cost unbounded. -/
theorem unbounded_relay (k : Nat) :
    9 + 2 * k ≤ EncodedTraffic.bits rep 2 2 physical (injected (List.replicate k true)) 2 := by
  have h := EncodedTraffic.port_length_le_bits rep 2 2 physical
    (injected (List.replicate k true)) 1 1 2
  rw [relay_port, EncodedTraffic.encode_length] at h
  simpa [EncodedTraffic.payloadLength, rep, Nat.mul_comm] using h

#print axioms relay_hypotheses
#print axioms relay_port
#print axioms unbounded_relay

-- A zero prefix of a run that later emits. Separately, a positive silent prefix.
#guard EncodedTraffic.bits rep 2 2 physical (injected [true]) 0 == 0
#guard EncodedTraffic.bits rep 2 2 physical (injected [true]) 1 == 0
#guard EncodedTraffic.bits rep 2 2 physical (injected (List.replicate 9 true)) 2 == 27
#guard goodPort physical (injected [true]) 2 1 2 == []

end EncodedTrafficChecks
