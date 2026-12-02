import DistributedAlgorithms.CommitTemporal
import Lean.Data.Json

/-! One JSON fixture per line: [population, round masks]. A set bit at
u*n+v denotes an occupied directed port. Each output row gives the number of
earlier packets and the origin mask of each receiver at this boundary. -/

namespace CommitLowerBoundsTrace

open Lean (Json toJson fromJson?)
open DistributedAlgorithms.CommitTemporal

def maskTraffic (n : Nat) (masks : Array Nat) : Traffic n := fun t =>
  ports fun u v => (masks[t]?.getD 0).testBit (u.val*n + v.val)

def rows (n : Nat) (masks : Array Nat) : List (Nat × List Nat) :=
  let traffic := maskTraffic n masks
  (List.range (masks.size+1)).map fun t =>
    (packetCount traffic t, (List.finRange n).map fun q =>
      ((List.finRange n).filter (fun s => reaches traffic t s q)).map (fun s => 2^s.val) |>.sum)

#guard rows 3 #[72, 6] == [(0,[1,2,4]), (2,[7,2,4]), (4,[7,7,7])]
#guard rows 3 #[6, 72] == [(0,[1,2,4]), (2,[1,3,5]), (4,[7,3,5])]
#guard rows 3 #[78] == [(0,[1,2,4]), (4,[7,3,5])]
#guard rows 3 #[0, 0] == [(0,[1,2,4]), (0,[1,2,4]), (0,[1,2,4])]
#guard rows 1 #[1, 0, 1] == [(0,[1]), (0,[1]), (0,[1]), (0,[1])]

-- Two distinguished origins reach four receivers with n+m−2 = 4 packets.
#guard (rows 4 #[16, 14]).getLast? == some (4,[3,3,7,11])
-- Sending on the same port twice costs two packets.
#guard rows 2 #[2, 2] == [(0,[1,2]), (1,[1,3]), (2,[1,3])]

def trace (line : String) : Except String Json := do
  let .arr #[size, masks] ← Json.parse line | throw "expected [n, round masks]"
  let n : Nat ← fromJson? size
  unless 1 ≤ n && n ≤ 4 do throw "expected one to four participants"
  return toJson (rows n (← fromJson? masks))

end CommitLowerBoundsTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match CommitLowerBoundsTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)
