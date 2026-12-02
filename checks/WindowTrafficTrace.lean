import DistributedAlgorithms.WindowTraffic

/-! Run with `lake env lean --run checks/WindowTrafficTrace.lean`.
Each CSV row gives n, faulty node (−1 for none), mode, physical horizon,
report entries and nonempty envelopes. Both counters read the masked protocol.
-/

open DistributedAlgorithms ByzantineLower ByzantineConnectivity NetworkSimulation WindowTraffic
open MultiplexedTransmission (Config Packet)

namespace WindowTrafficTrace

private def line (n : Nat) : Config n 0 where
  edge p q := p.val + 1 == q.val || q.val + 1 == p.val
  paths s d _ :=
    if s ≤ d then (List.finRange n).filter fun p => decide (s ≤ p ∧ p ≤ d)
    else ((List.finRange n).filter fun p => decide (d ≤ p ∧ p ≤ s)).reverse

private def probe (n mode : Nat) : Protocol n Unit (List Bool) where
  init _ _ := ()
  send s d t _ :=
    match mode with
    | 0 => some []
    | 2 => if (s.val + 2 * d.val + t) % 3 != 0 then some [] else none
    | _ => none
  next _ _ _ _ := ()
  decide _ _ _ := none

private def forged (n : Nat) : List (Packet (List Bool)) :=
  (List.range n).flatMap fun s => (List.range n).flatMap fun d =>
    if s = d then [] else [⟨s, d, 0, []⟩, ⟨s, d, 0, []⟩]

private def wire (n : Nat) (bad : Int) (mode : Nat) : Run n (List (Packet (List Bool))) where
  input _ := false
  good p := Int.ofNat p.val != bad
  faultyWire _ _ _ := if mode = 3 then some (forged n) else none

private def totals (n : Nat) (bad : Int) (mode H : Nat) : Nat × Nat :=
  let c := line n
  let K := masked c.edge (compiled (probe n mode) c)
  let r := wire n bad mode
  (entries K r H, envelopes K r H)

-- L=1 executes a hop and resets every round. Mode 2 changes the next source row.
#guard (List.range 4).map (totals 2 (-1) 2) == [(0,0), (2,2), (3,3), (4,4)]

-- Six real reports with empty payloads share four first-hop envelopes.
-- The two final-hop sends are charged before each reset.
#guard (List.range 7).map (totals 3 (-1) 0) ==
  [(0,0), (6,4), (8,6), (14,10), (16,12), (22,16), (24,18)]
#guard totals 3 (-1) 1 6 == (0,0)

-- Both good endpoints send to the faulty middle node. Its sends are excluded.
#guard (List.range 3).map (totals 3 1 0) == [(0,0), (4,2), (4,2)]

-- Silent virtual senders, but the good middle node accepts a forged end-to-end
-- tag and forwards one copy. The two injected copies themselves cost zero.
#guard (List.range 7).map (totals 3 0 3) ==
  [(0,0), (0,0), (1,1), (1,1), (2,2), (2,2), (3,3)]

def rows : IO Unit := do
  for n in [2, 3] do
    for bad in (-1 : Int) :: (List.range n).map Int.ofNat do
      for mode in [:4] do
        for H in [:3 * (n - 1) + 1] do
          let (reports, bundles) := totals n bad mode H
          IO.println s!"{n},{bad},{mode},{H},{reports},{bundles}"

end WindowTrafficTrace

def main : IO Unit := WindowTrafficTrace.rows
