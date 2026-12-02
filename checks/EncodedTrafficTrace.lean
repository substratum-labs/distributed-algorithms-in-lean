import DistributedAlgorithms.CompactTraffic

/-! Run `lake env lean --run checks/EncodedTrafficTrace.lean` for the CSV.
Every row reads the actual masked compiler port and the prefix through rho+1.
Compare the rows with the independent line-graph interpreter in checks/encoded_traffic_reference.py.
-/

open DistributedAlgorithms ByzantineLower ByzantineConnectivity NetworkSimulation WindowTraffic
open MultiplexedTransmission (Config Packet)

namespace EncodedTrafficTrace

private def line (n f : Nat) : Config n f where
  edge p q := p.val + 1 == q.val || q.val + 1 == p.val
  paths s d _ :=
    if s ≤ d then (List.finRange n).filter fun p => decide (s ≤ p ∧ p ≤ d)
    else ((List.finRange n).filter fun p => decide (d ≤ p ∧ p ≤ s)).reverse

private def odd (x : Nat) := x % 2 == 1

private def probe (n mode : Nat) : Protocol n Unit (List Bool) where
  init _ _ := ()
  send s d epoch _ :=
    match mode with
    | 1 => some []
    | 2 => some [odd s.val, odd d.val, odd epoch]
    | _ => none
  next _ _ _ _ := ()
  decide _ _ _ := none

private def forged (n f : Nat) : List (Packet (List Bool)) :=
  let pairs := (List.range n).flatMap fun s => (List.range n).flatMap fun d =>
    if s = d then [] else (List.range (2*f + 1)).flatMap fun i =>
      [⟨s, d, i, List.replicate 9 true⟩, ⟨s, d, i, [false]⟩]
  -- Right virtual endpoints for the long relay, but an out-of-range route.
  ⟨0, n-1, 2*f + 1, [false, true]⟩ :: pairs

private def wire (n f : Nat) (bad : Int) (mode : Nat) : Run n (List (Packet (List Bool))) where
  input _ := false
  good p := Int.ofNat p.val != bad
  faultyWire _ _ _ := if mode = 3 then some (forged n f) else none

-- At zero horizon there is no charge even with immediate nonempty sends.
-- A separate all-silent run stays at zero through two complete windows.
private def twoNodeBits (mode H : Nat) : Nat :=
  let c := line 2 0
  let K := masked c.edge (compiled (probe 2 mode) c)
  EncodedTraffic.bits (Function.Embedding.refl _) 1 0 K (wire 2 0 (-1) mode) H

#guard twoNodeBits 1 0 == 0
#guard twoNodeBits 1 1 == 10
#guard twoNodeBits 0 2 == 0

private def bitstring : List Bool → String
  | [] => "-"
  | b :: bs => String.ofList ((b :: bs).map fun bit => if bit then '1' else '0')

private def packets : Option (List (Packet (List Bool))) → String
  | none => "invalid"
  | some [] => "-"
  | some xs => String.intercalate ";" (xs.map fun a =>
      let payload := String.ofList (a.payload.map fun bit => if bit then '1' else '0')
      s!"{a.source}/{a.destination}/{a.route}/{payload}")

def rows (compact : Bool) : IO Unit := do
  let rep := Function.Embedding.refl (List Bool)
  for n in [2, 3] do
    let w := if n = 2 then 1 else 2
    for f in [0, 1] do
      let v := if f = 0 then 0 else 2
      let c := line n f
      for bad in [(-1 : Int), 0] do
        for mode in [:4] do
          let K := masked c.edge (compiled (probe n mode) c)
          let r := wire n f bad mode
          for rho in [:2 * (n - 1)] do
            let total := EncodedTraffic.bits rep w v K r (rho + 1)
            let compactTotal := if compact then CompactTraffic.bits rep w v K r (rho + 1) else 0
            for p in List.finRange n do
              for q in List.finRange n do
                if p ≠ q then
                  let reports := goodPort K r rho p q
                  let bs := EncodedTraffic.encode rep w v reports
                  let key := s!"{n},{f},{bad},{mode},{rho},{p.val},{q.val},{bitstring bs}"
                  if compact then
                    let cs := CompactTraffic.encode rep w v reports
                    let before := packets (EncodedTraffic.decode w v bs)
                    let after := packets (CompactTraffic.decode w v cs)
                    IO.println s!"{key},{bitstring cs},{before},{after},{total},{compactTotal}"
                  else
                    IO.println s!"{key},{total}"

end EncodedTrafficTrace

def main (args : List String) : IO Unit := do
  match args with
  | [] => EncodedTrafficTrace.rows false
  | ["compact"] => EncodedTrafficTrace.rows true
  | _ => throw (IO.userError "expected no argument or compact")
