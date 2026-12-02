import DistributedAlgorithms.ConvergeApproxAgreement
import Lean.Data.Json

/-! # Exact boundary traces for Lynch §7.2

One JSON object per honest observer per boundary. Round zero precedes receipt
of the first vector. In a positive round each slot records the actual wire,
its optional payload, network memory on either side of delivery, and the
effective slot. Rows after an observer's tag-send round describe the total
network history. Its physical saved values and estimate freeze at the end
of that round. All values and tolerances are rational strings.
The adapter reads the same run, transmit, slots, deadline and observe as the
real theorem, instantiated at ℚ. -/

namespace ConvergeTrace

open DistributedAlgorithms.ConvergeApproxAgreement
open Lean (Json toJson)

private def four (inputs : Fin 4 → ℚ) (ε : ℚ) (hε : 0 < ε)
    (traffic : ℕ → Fin 4 → Wire ℚ) : Execution 4 1 ℚ where
  input := inputs
  ε := ε
  positive := hε
  size := by decide
  bad := {3}
  budget := by decide
  faulty r q _ := traffic r q
  fallback _ _ _ := 0

def unequal := four ![0, 2, 4, 0] 2 (by decide) fun r q =>
  if r = 1 then .estimate (![2, 64, -8, 0] q) else .silent

def wideTolerance := four ![1, 2, 3, 0] 3 (by decide) fun _ _ => .estimate 2

def exactThreshold := four ![0, 2, 4, 0] 2 (by decide) fun _ _ => .estimate 8

def zeroWidth := four (fun _ => 2) 1 (by decide) fun _ _ => .estimate 2

def noFault {n : ℕ} (hn : 0 < n) (input : Fin n → ℚ) : Execution n 0 ℚ where
  input := input
  bad := ∅
  faulty _ _ _ := .silent
  fallback _ _ _ := 0
  ε := 1
  positive := by decide
  size := hn
  budget := by simp

def stride : Execution 9 2 ℚ where
  input := ![0, 0, 2, 6, 6, 9, 12, 0, 0]
  bad := {7, 8}
  faulty _ _ p := .estimate (if p = 7 then -4 else 30)
  fallback _ _ _ := 0
  ε := 12
  positive := by decide
  size := by decide
  budget := by decide

/-- Sender 3 tags only at observer 0, then tries to overwrite the tag.
Observer-specific defaults are visible at the two other honest slots. -/
def taggedFault : Execution 4 1 ℚ :=
  { four ![0, 2, 4, 0] 2 (by decide) (fun r q =>
      if r = 1 then match q.val with
        | 0 => .halt 7
        | 1 => .malformed
        | _ => .silent
      else .estimate 99) with
    fallback _ q _ := if q = 1 then -1 else -2 }

/-- Honest diameter is already zero at boundary zero; every full first
vector has width 64. No honest observer stops until boundary five. -/
def lateUnanimous := four (fun _ => 0) 2 (by decide) fun _ _ => .estimate 64

-- Hand-computed rational comparisons at the normal run entry points.
#guard ([0, 1, 2] : List (Fin 4)).map (firstSlots unequal · 3) == [2, 64, -8]
#guard ([0, 1, 2] : List (Fin 4)).map (fullWidth unequal) == [4, 64, 12]
#guard ([0, 1, 2] : List (Fin 4)).map (deadline unequal) == [1, 5, 3]
#guard ([0, 1, 2] : List (Fin 4)).map (run unequal 1).value == [2, 3, 1]
#guard ([0, 1, 2] : List (Fin 4)).map (observe unequal 1) == [some 2, none, none]
#guard ([0, 1, 2] : List (Fin 4)).map (observe unequal 3) == [some 2, none, some (3/2)]
#guard ([0, 1, 2] : List (Fin 4)).map (observe unequal 5) == [some 2, some (3/2), some (3/2)]
#guard transmit unequal 1 (run unequal 1) 1 0 == .halt 2
#guard transmit unequal 2 (run unequal 2) 1 0 == .silent
#guard (run unequal 2).memory 1 0 == some 2 && slots unequal 2 (run unequal 2) 1 0 == 2
#guard (run unequal 2).memory 1 3 == none && slots unequal 2 (run unequal 2) 1 3 == 0
#guard firstSlots taggedFault 1 3 == -1 && firstSlots taggedFault 2 3 == -2
#guard transmit taggedFault 1 (run taggedFault 1) 0 3 == .estimate 99 &&
  slots taggedFault 1 (run taggedFault 1) 0 3 == 7
#guard firstDeadline lateUnanimous == 5 && diameter lateUnanimous (run lateUnanimous 0).value == 0

-- Negative controls. Trimming before measuring width would accept round one
-- at observer 1. Strict inequality at an exact power would reject round two.
#guard (4 - 2 : ℚ) ≤ unequal.ε * 2 && deadline unequal 1 != 1
#guard fullWidth exactThreshold 0 == exactThreshold.ε * 2^2 && deadline exactThreshold 0 == 2
-- The sorted slots are [-4,0,0,2,6,6,9,12,30]. Taking every interior
-- rank, or starting the stride one position late, gives a different mean.
#guard (List.finRange (count 9 2)).map (selected (firstSlots stride 0) stride.size) == [0, 6, 9]
#guard let actual := (run stride 1).value 0
       actual == 5 && actual != (0+2+6+6+9)/5 && actual != (2+6+12)/3

-- The untagged protocol defaults all three unexpected wires separately.
-- A fresh estimate on the same faulty link counts in the following round.
#guard ([0, 1, 2] : List (Fin 4)).map (fun q => Iteration.slots taggedFault 0 taggedFault.input q 3)
  == [-2, -1, -2]
#guard firstDeadline taggedFault == 2 && Iteration.run taggedFault 1 0 == 1 &&
  (run taggedFault 1).value 0 == 3 && Iteration.slots taggedFault 1 (Iteration.run taggedFault 1) 0 3 == 99

-- All local deadlines here are one. Continued equivocation halves the
-- nonterminating diameter again in rounds two and three.
#guard let e := { wideTolerance with faulty := fun _ q _ => .estimate (if q = 0 then 1 else 3) }
       lastDeadline e == 1 && (run e 3).value 0 == 3/2 &&
       Iteration.run e 2 0 == 2 && Iteration.run e 3 0 == 9/4 &&
       (List.range 4).map (fun r => diameter e (Iteration.run e r)) == [2, 1, 1/2, 1/4]
#guard let e := noFault (n := 3) (by decide) ![0, 1, 4]
       (List.finRange 3).all fun q => Iteration.run e 3 q == 5/3

-- Observer 0 sends its tag in round two. Observer 2 tags in round four,
-- when only the network history for recipient 0 can still gain an entry.
#guard let decided := localState unequal 1 0
       let stopped := localState unequal 2 0
       let later := localState unequal 4 0
       !decided.halted && decided.saved 0 == none && stopped.saved 0 == some 2 &&
       stopped.halted && later.halted && later.estimate == stopped.estimate &&
       (List.finRange 4).all (fun p => later.saved p == stopped.saved p) &&
       later.saved 2 == none && (run unequal 4).memory 0 2 == some (3/2) &&
       (List.finRange 4).all (fun q => transmit unequal 4 (run unequal 4) q 0 == .silent)

private def wireFields : Wire ℚ → String × Option ℚ
  | .silent => ("silent", none)
  | .malformed => ("malformed", none)
  | .estimate v => ("estimate", some v)
  | .halt v => ("halt", some v)

private def slotRow (e : Execution n f ℚ) (t : ℕ) (s next : State n ℚ) (q p : Fin n) : Json :=
  let (tag, payload) := wireFields (transmit e t s q p)
  Json.mkObj [("sender", toJson p.val), ("wire", toJson tag),
    ("payload", toJson (payload.map toString)),
    ("memoryBefore", toJson ((s.memory q p).map toString)),
    ("effective", toJson (toString (slots e t s q p))),
    ("memoryAfter", toJson ((next.memory q p).map toString))]

private def trace (label : String) (e : Execution n f ℚ) (last : ℕ) : IO Unit := do
  for r in List.range (last+1) do
    let current := run e r
    for q in List.finRange n do
      if q ∉ e.bad then
        let deliveries := match r with
          | 0 => []
          | t+1 => (List.finRange n).map (slotRow e t (run e t) current q)
        IO.println (Json.mkObj [("case", toJson label), ("n", toJson n), ("f", toJson f),
          ("epsilon", toJson (toString e.ε)), ("round", toJson r), ("observer", toJson q.val),
          ("value", toJson (toString (current.value q))),
          ("deadline", if r = 0 then Json.null else toJson (deadline e q)),
          ("decision", toJson ((observe e r q).map toString)), ("slots", toJson deliveries)]).compress

def emit : IO Unit := do
  trace "unequal" unequal 7
  trace "epsilon-ge-width" wideTolerance 3
  trace "singleton" (noFault (n := 1) (by decide) (fun _ => -7)) 3
  trace "no-fault" (noFault (n := 3) (by decide) ![0, 1, 4]) 3
  trace "exact-threshold" exactThreshold 3
  trace "zero-width" zeroWidth 2
  trace "late-unanimous" lateUnanimous 5
  trace "stride-repeats" stride 3
  trace "faulty-tag" taggedFault 3

end ConvergeTrace

def main := ConvergeTrace.emit
