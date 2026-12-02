import DistributedAlgorithms.PolyByzEvaluation

namespace PolyByzChecks
open DistributedAlgorithms.PolyByz DistributedAlgorithms.ConsistentBroadcast

/-- A seven-process fixture with two Byzantine senders using asymmetric ports. -/
def fixture7 : Network 7 where
  good p := decide (p.val < 5)
  input p := decide (p.val < 3)
  faulty r p q :=
    (List.range 3).flatMap fun stage =>
      (List.finRange 7).flatMap fun origin =>
        let tag : Tag 7 Unit := ⟨origin, 2*stage+1, ()⟩
        (if p = origin ∧ r = tag.round ∧ q.val % 2 = 0 then [.init tag] else []) ++
        (if tag.round < r ∧ r ≤ 6 ∧ (p.val+q.val+stage) % 2 = 0 then [.echo tag] else [])

/-- A compact executable observation of activation, sources, decision, and wire copies. -/
def fixture7Result : List (List Bool) × List (List Bool) × List (Option Bool) × Nat :=
  let ss := fastStages fixture7 2 3
  let sourceTable := fastKnowsTable fixture7 2 ss 6
  let sources := fun q => lookup (lookup sourceTable q)
  let decisions := materialize fun q => decide (5 ≤ count (sources q))
  (ss.map fun s => (List.finRange 7).map s.2,
   (List.finRange 7).map fun q => (List.finRange 7).map (sources q),
   (List.finRange 7).map fun q => some (lookup decisions q),
   (ss.map fun s => ((List.finRange 7).map fun p =>
      fastTagCost (instanceFor fixture7 s p) 2 6).sum).sum)

#eval fixture7Result

-- Independently simulated schedule: activations at rounds 1 and 3, all seven
-- sources at every honest observer, and 336 separate physical copies by D=6.
#eval do
  let (activations, sources, decisions, copies) := fixture7Result
  unless activations == [[true,true,true,false,false,false,false],
      [false,false,false,true,true,false,false], List.replicate 7 false] &&
      sources.take 5 == List.replicate 5 (List.replicate 7 true) &&
      decisions.take 5 == List.replicate 5 (some true) && copies == 336 do
    throw (IO.userError "seven-process fixture disagrees with the independent schedule")

#print axioms fastRun_eq
#print axioms fastStages_eq
#print axioms fastDecisionAtTable_eq
#print axioms fastTraffic_eq_traffic

end PolyByzChecks
