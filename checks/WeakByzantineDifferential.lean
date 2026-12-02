import DistributedAlgorithms.WeakByzantine

open DistributedAlgorithms.ByzantineLower DistributedAlgorithms.WeakByzantine

private def packet : Nat → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private def scenario (mask inputs wire01 wire10 later : Nat) : Run 2 Bool where
  input p := inputs.testBit p.val
  good p := mask.testBit p.val
  faultyWire t sender receiver :=
    if t = 0 ∧ sender ≠ receiver then
      packet (if sender = 0 then wire01 else wire10)
    else
      packet ((t + sender.val + receiver.val + later) % 3)

private def encode : Option Bool → Int
  | none => -1
  | some b => b.toNat

def main : IO Unit := do
  let mut caseId := 0
  for mask in [:4] do
    for inputs in [:4] do
      for wire01 in [:3] do
        for wire10 in [:3] do
          for later in [:3] do
            let r := scenario mask inputs wire01 wire10 later
            for t in [:6] do
              let emissions := cumulativeHonestSends r t
              for p in List.finRange 2 do
                let (own, stored) := state twoProtocol r t p
                let observation := observe twoProtocol r t p
                let row : List Int := [caseId, t, p.val, own.toNat, encode stored,
                  encode observation, emissions]
                IO.println row
            caseId := caseId + 1
