import DistributedAlgorithms.PolyByzBundles
import DistributedAlgorithms.PolyByzRepetition
import DistributedAlgorithms.PolyByzEvaluation

open DistributedAlgorithms.PolyByz DistributedAlgorithms.ConsistentBroadcast
open DistributedAlgorithms.PolyByzBundles

private def solo (b : Bool) : Network 1 := ⟨fun _ => b, fun _ => true, fun _ _ _ => []⟩

-- Local INIT and ECHO remain visible, while every wire count is zero.
example : port (solo true) 0 1 0 0 = [.init ⟨0,1,()⟩] := by decide
example : port (solo true) 0 2 0 0 = [.echo ⟨0,1,()⟩] := by decide
example : (envelopeCount (solo true) 0 0, envelopeCount (solo true) 0 2,
    envelopeCount (solo true) 0 3) = (0,0,0) := by decide
example : (decisionAt (solo true) 0 1 0, decisionAt (solo true) 0 2 0,
    decisionAt (solo true) 0 3 0) = (none, some true, some true) := by decide
example : envelope (solo false) 0 2 0 0 = none := by decide
example : envelopeCount (solo true) 0 2 ≤ 1^3 := envelope_cubic _ _ _ (by decide)

-- Invalid starts, another origin, future tags and duplicates share a faulty
-- envelope with valid INIT/ECHO packets. Its complete list must survive.
private def mixedBytes : List (Packet 4 Unit) :=
  [.init ⟨0,1,()⟩, .init ⟨0,0,()⟩, .echo ⟨0,1,()⟩, .echo ⟨0,2,()⟩,
   .init ⟨0,1,()⟩, .init ⟨1,1,()⟩, .echo ⟨3,9,()⟩]
private def mixed : Network 4 where
  input p := p.val == 1
  good p := p.val != 0
  faulty _ _ _ := mixedBytes

example : port mixed 1 2 0 3 = mixedBytes := by decide
example : envelope mixed 1 2 0 3 = some mixedBytes := by decide
example : (project (.echo ⟨0,2,()⟩) (port mixed 1 2 0 3),
    project (.echo ⟨0,1,()⟩) (port mixed 1 2 0 3)) = (true,true) := by decide
example : gotInit (instanceFor mixed (0, fired mixed 1 0) 1) 2 = true := by decide
-- An honest non-origin never supplies someone else's INIT.
example : project (.init ⟨0,1,()⟩) (port mixed 1 1 1 2) = false := by decide
example : charged mixed 1 2 0 3 = false := by decide
example : envelopeCount mixed 1 0 = 0 := by decide

private def silent : Network 4 := ⟨fun _ => false, fun _ => true, fun _ _ _ => []⟩
set_option maxRecDepth 4096 in
example : (envelopeCount silent 1 4, port silent 1 0 1 2) = (0,[]) := by decide
example : port mixed 1 9 0 3 = mixedBytes := by decide
set_option maxRecDepth 4096 in
example : port mixed 1 5 1 2 = [] := by decide

-- At round 2 process 1 accepts origins 0 and 3 but has not yet echoed 0.
-- Round 3 therefore carries its delayed ECHO and its first honest INIT.
private def combined : Network 4 where
  good p := p.val != 0
  input p := p.val == 3
  faulty r p q :=
    if p.val != 0 then [] else
      (if r == 1 && 2 ≤ q.val then [.init ⟨0,1,()⟩] else []) ++
      (if r == 2 then [.echo ⟨0,1,()⟩] else [])

private def assertEqual [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

-- Enumerate all physical sender/receiver ports, not only the honest ones.
#eval do
  for i in [:2] do
    for o in List.finRange 4 do
      let e := instanceFor mixed (i, fired mixed 1 i) o
      for p in List.finRange 4 do
        for q in List.finRange 4 do
          let expected := if mixed.good p then
            (if p == o then e.initiated else false)
            else project (.init e.tag) (mixed.faulty e.tag.round p q)
          assertEqual "mixed INIT projection" (project (.init e.tag) (port mixed 1 e.tag.round p q)) expected
          for r in [e.tag.round+1:5] do
            let k := r-e.tag.round-1
            assertEqual "mixed ECHO projection"
              (project (.echo e.tag) (port mixed 1 r p q))
              (echoPort e 1 k (run e 1 k) p q)
  IO.println "Mixed valid/invalid tags: all admissible INIT/ECHO projections matched."

#eval do
  assertEqual "late first activation" (fired combined 1 1 1) true
  assertEqual "INIT and older ECHO share one envelope" (envelope combined 1 3 1 2)
    (some [.echo ⟨0,1,()⟩, .init ⟨1,3,()⟩])
  assertEqual "combined envelope is charged once" (charged combined 1 3 1 2) true
  IO.println "A new INIT and an older ECHO share one lossless envelope."

private def repeats7 : Network 7 := repeatedOrigins (fun p => decide (2 ≤ p.val))

-- The six faulty-origin tags cause 180 individual honest ECHO copies, packed
-- into 90 nonempty envelopes on rounds 2, 4 and 6. All honest inputs are zero.
#eval do
  assertEqual "repeated-tag copies" (fastTraffic repeats7 2 6) 180
  assertEqual "repeated-fault envelope count" (envelopeCount repeats7 2 6) 90
  assertEqual "final-stage ECHO envelope" (port repeats7 2 6 2 3)
    [.echo ⟨0,5,()⟩, .echo ⟨1,5,()⟩]
  assertEqual "empty round" (port repeats7 2 5 2 3) []
  assertEqual "before deadline" (envelopeCount repeats7 2 5) 60
  assertEqual "after deadline" (envelopeCount repeats7 2 7) 90
  assertEqual "local self-copy" (port repeats7 2 6 2 2) (port repeats7 2 6 2 3)
  assertEqual "self uncharged" (charged repeats7 2 6 2 2) false
  assertEqual "deadline latch" ((fastDecisionAt repeats7 2 5 2),
    fastDecisionAt repeats7 2 6 2, fastDecisionAt repeats7 2 7 2)
    (none, some false, some false)
  IO.println "Repeated faults: 180 tag copies, 90 envelopes; empty/self/deadline checks passed."

#print axioms tag_injective
#print axioms init_mem_reports
#print axioms echo_mem_reports
#print axioms init_sender_projection
#print axioms init_projection
#print axioms echo_projection
#print axioms faulty_port
#print axioms envelope_lossless
#print axioms honest_self_copy
#print axioms self_not_charged
#print axioms empty_not_charged
#print axioms envelope_stable
#print axioms envelope_bound
#print axioms envelope_cubic
#print axioms honest_calls_bound
#print axioms bearing_bound
#print axioms traffic_by_faults
#print axioms repeated_traffic
#print axioms no_uniform_cubic
