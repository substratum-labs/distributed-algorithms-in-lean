import DistributedAlgorithms.PolyByzRepetition
open DistributedAlgorithms.PolyByz

private def solo (b : Bool) : Network 1 := ⟨fun _ => b, fun _ => true, fun _ _ _ => []⟩
example : fired (solo true) 0 0 0 = true := by decide
example : fired (solo false) 0 0 0 = false := by decide
example : (decisionAt (solo true) 0 1 0, decisionAt (solo true) 0 2 0,
    decisionAt (solo true) 0 3 0) = (none, some true, some true) := by decide
example : decision (solo false) 0 0 = false := by decide

#print axioms agreement
#print axioms honest_unanimity
#print axioms honest_at_most_once
#print axioms no_future
#print axioms later_increases
#print axioms traffic_polynomial
#print axioms silent_wire_echoes

private def repeats : Network 4 where
  good := fun p => p.val != 0
  input := fun _ => false
  faulty := fun t p _ =>
    if p.val == 0 && (t == 1 || t == 3) then
      [.init ⟨p,t,()⟩, .init ⟨p,t,()⟩]
    else []

set_option maxRecDepth 4096 in
example : (fired repeats 1 0 1, fired repeats 1 1 1,
    known repeats 1 4 1 0, decision repeats 1 1) = (false,false,true,false) := by decide

set_option maxRecDepth 4096 in
example : traffic repeats 1 4 = 18 := by decide

/-- Seed 12 of the independently simulated selective-port schedule. -/
private def selective : Network 4 where
  good := fun p => p.val != 0
  input := fun p => p.val == 1
  faulty := fun t p q =>
    if p.val != 0 then [] else
    ([1,3] : List Nat).flatMap fun r =>
      let tag : DistributedAlgorithms.ConsistentBroadcast.Tag 4 Unit := ⟨p,r,()⟩
      (if t == r && (12 + 3*q.val + 5*p.val + 7*t) % 11 < 5 then [.init tag] else []) ++
      (if t > r && (12 + 5*t + 7*r + 2*p.val + 3*p.val + q.val) % 13 < 6 then [.echo tag] else [])

set_option maxRecDepth 4096 in
example : (fired selective 1 0 1, fired selective 1 1 1, fired selective 1 1 2,
    known selective 1 2 1 0, known selective 1 2 3 0,
    decision selective 1 1, traffic selective 1 4) =
    (true,false,true,true,false,true,36) := by decide

private def sourceRow (w : Network 4) (t : Nat) (q : Fin 4) : List Bool :=
  (List.finRange 4).map (known w 1 t q)

set_option maxRecDepth 4096 in
example : (sourceRow selective 2 1, sourceRow selective 2 2, sourceRow selective 2 3,
    sourceRow selective 4 1, sourceRow selective 4 2, sourceRow selective 4 3) =
    ([true,true,false,false], [true,true,false,false], [false,true,false,false],
     [true,true,true,false], [true,true,true,false], [true,true,true,false]) := by decide

set_option maxRecDepth 4096 in
example : (sourceRow repeats 4 1, sourceRow repeats 4 2, sourceRow repeats 4 3) =
    ([true,false,false,false], [true,false,false,false], [true,false,false,false]) := by decide
#print axioms traffic_by_bearing
#print axioms traffic_cubic_if_bearing

private def allPositive : Network 4 := ⟨fun _ => true, fun _ => true, fun _ _ _ => []⟩
set_option maxRecDepth 4096 in
example : (sourceRow allPositive 2 0, decision allPositive 1 0,
    decisionAt allPositive 1 3 0, decisionAt allPositive 1 4 0,
    decisionAt allPositive 1 5 0) =
    ([true,true,true,true], true, none, some true, some true) := by decide

set_option maxRecDepth 4096 in
example : (sourceRow selective 3 1, sourceRow selective 3 2, sourceRow selective 3 3,
    fired selective 1 1 3) =
    ([true,true,false,false], [true,true,false,false], [true,true,false,false], false) := by decide
