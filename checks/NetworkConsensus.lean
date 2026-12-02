import DistributedAlgorithms.NetworkConsensus

open DistributedAlgorithms
open ByzantineLower ByzantineTree ByzantineConnectivity NetworkConsensus

namespace NetworkConsensusChecks

def require (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println (name ++ ": passed") else throw (IO.userError (name ++ ": FAILED"))

def allGood {n : Nat} (bits : Nat) : Run n (Message n) where
  input p := bits.testBit p.val
  good _ := true
  faultyWire _ _ _ := none

-- Finite packet equality, without requiring equality on function-valued trees.
example : DecidableEq (Message 4) := inferInstance
example : (eigProtocol (n := 4) false 1).init 2 true [] = some true := rfl
example : (eigProtocol (n := 4) false 1).init 2 true [2] = none := by decide
example : (eigProtocol (n := 4) false 1).send 2 0 0 (eigInit 2 true) =
    some [([], some true)] := by decide
example : (eigProtocol (n := 4) false 1).send 2 0 0 (eigInit 2 true) =
    (eigProtocol (n := 4) false 1).send 2 3 0 (eigInit 2 true) := rfl

-- Whole-packet rejection is different from per-key first-match parsing.
example : wholeLookup (n := 4) 0 3 (some [([], some true), ([], some false)]) [] = none := by decide
example : wholeLookup (n := 4) 0 3 (some [([1], some true)]) [] = none := by decide
example : wholeLookup (n := 4) 1 3 (some [([0], some true)]) [0] = none := by decide
example : wholeLookup (n := 4) 1 3
    (some [([0], some true), ([1], some true), ([2], some true), ([3], some true)]) [0] = none := by decide
example : parsePacket (n := 4) (V := Bool) 0 3 (some [([], none)]) = some [([], none)] ∧
    parsePacket (n := 4) (V := Bool) 0 3 none = none := by decide
example : wholeLookup (n := 4) 1 3
    (some [([2], some true), ([0], none), ([1], some false)]) [1] = some false := by decide

/-- Modes exercise omission, valid nulls, duplicate packets, malformed keys,
and equivocation by round and recipient. The last mode carries valid non-null data. -/
def corrupt (bits : Nat) (bad : Fin 4) (mode : Nat) : Run 4 (Message 4) where
  input p := bits.testBit p.val
  good p := p != bad
  faultyWire t p q :=
    let packet := honestBundle t p (fun _ => some (p == bad && (q.val + t) % 2 == 1))
    if mode = 0 then none
    else if mode = 1 then some (honestBundle t p (fun _ => none))
    else if mode = 2 then some (packet ++ packet)
    else if mode = 3 then some [([p, p], some true)]
    else some packet

theorem corrupt_faultCount (bits : Nat) (bad : Fin 4) (mode : Nat) :
    faultCount (corrupt bits bad mode) = 1 := by
  have counts : ∀ b : Fin 4, (List.finRange 4).countP (fun p => !(p != b)) = 1 := by decide
  exact counts bad

-- Per-recipient equivocation is read through the actual remote ports.
example : state (eigProtocol false 1) (corrupt 0 3 4) 1 0 [3] = some false ∧
    state (eigProtocol false 1) (corrupt 0 3 4) 1 1 [3] = some true := by decide
example : state (eigProtocol false 1) (corrupt 0 3 0) 1 1 [3] = none := by decide
example : state (eigProtocol false 1) (corrupt 0 3 2) 1 1 [3] = none := by decide
example : state (eigProtocol false 1) (corrupt 0 3 3) 1 1 [3] = none := by decide
-- Self copies the local parent even when the supplied self slot lies.
example : eigNext (n := 4) 1 0 (eigInit 1 true) (fun _ => none) [1] = some true := by decide
-- Repeated-name and wrong-depth labels keep their old value.
example : eigNext (n := 4) 1 1 (fun _ => some true) (fun _ => none) [3, 3] = some true ∧
    eigNext (n := 4) 1 1 (fun _ => some true) (fun _ => none) [3] = some true := by decide

/-- Deliberately wrong adapter, used only as a negative fixture. -/
def swappedWire (r : Run 4 (Message 4)) : Nat → Fin 4 → Fin 4 → Option (Message 4) :=
  fun t receiver sender => r.faultyWire t receiver sender

-- Swapping sender and receiver changes an honest observer's actual tree.
example : wholeWire (corrupt 0 3 4) 0 1 3 = some [([], some true)] ∧
    swappedWire (corrupt 0 3 4) 0 1 3 = some [([], some false)] := by decide
example : state (eigProtocol false 1) (corrupt 0 3 4) 1 1 [3] ≠
    wholeHistory (corrupt 0 3 4).input (corrupt 0 3 4).good
      (swappedWire (corrupt 0 3 4)) 1 1 [3] := by decide
-- Ghosts are intentionally not covered: their self port is local in Run,
-- whereas wholeHistory treats a faulty self as an arbitrary faulty report.
example : state (eigProtocol false 1) (corrupt 0 3 4) 1 3 [3] = some false ∧
    wholeHistory (corrupt 0 3 4).input (corrupt 0 3 4).good
      (wholeWire (corrupt 0 3 4)) 1 3 [3] = some true := by decide

-- Initial, predeadline, deadline, and later fixed-depth decisions.
example : observe (eigProtocol (n := 2) false 0) (allGood 3) 0 0 = none := by decide
example : observe (eigProtocol (n := 2) false 0) (allGood 3) 1 0 = some true := by decide
example : observe (eigProtocol (n := 2) false 0) (allGood 3) 3 0 = some true := by decide
example : observe (eigProtocol false 1) (corrupt 7 3 4) 1 0 = none := by decide
example : observe (eigProtocol false 1) (corrupt 7 3 4) 2 0 = some true := by decide

/-- Bounded executable matrix: both defaults, all 16 inputs, all four single
fault identities, five packet modes, every good observer and boundaries 0..3.
Checks agreement, honest unanimity, persistence, wholeObserve, and prefix trees. -/
def completeCase (d : Bool) (bits : Nat) (bad : Fin 4) (mode : Nat) : Bool :=
  let r := corrupt bits bad mode
  let P := eigProtocol d 1
  let good := (List.finRange 4).filter r.good
  let values := good.map (fun q => observe P r 2 q)
  let labels := [[]] ++ StoppingTree.paths 4 1 ++ StoppingTree.paths 4 2 ++ [[0, 0], [3, 3, 3]]
  values.all (fun v => v.isSome && v == values.headD none) &&
    good.all (fun q =>
      observe P r 0 q == none && observe P r 1 q == none &&
      observe P r 2 q == observe P r 3 q &&
      observe P r 3 q == wholeObserve d 1 3 r.input r.good (wholeWire r) q &&
      labels.all (fun label => state P r 2 q label ==
        wholeHistory r.input r.good (wholeWire r) 2 q label) &&
      [false, true].all (fun v => !(good.all (fun p => r.input p == v)) ||
        observe P r 2 q == some v))

#eval require "complete K4/f1: 640 cases, all good observers"
  ([false, true].all fun d => (List.range 16).all fun bits =>
    (List.finRange 4).all fun bad => (List.range 5).all fun mode => completeCase d bits bad mode)

-- A prefix remains fixed even though a deeper admissible level is installed.
#eval require "deadline prefix retained while deeper levels update"
  (let r := corrupt 7 3 4
   let P := eigProtocol false 1
   state P r 2 0 [0, 1, 2] == none && state P r 3 0 [0, 1, 2] == some true &&
   (StoppingTree.paths 4 2).all (fun label => state P r 2 0 label == state P r 3 0 label) &&
   observe P r 2 0 == observe P r 4 0)

/-- Explicit finite all-pairs routes; no Menger choice is evaluated. -/
def tiny : MultiplexedTransmission.Config 2 0 where
  edge p q := p != q
  paths s d _ := if s = d then [s] else [s, d]

def line : MultiplexedTransmission.Config 3 0 where
  edge p q := decide (p.val + 1 = q.val ∨ q.val + 1 = p.val)
  paths s d _ := if s = d then [s]
    else if s = 0 ∧ d = 2 then [0, 1, 2]
    else if s = 2 ∧ d = 0 then [2, 1, 0] else [s, d]

def k4 : MultiplexedTransmission.Config 4 1 where
  edge p q := p != q
  paths s d i := if s = d then [s] else if i = 0 then [s, d]
    else [s, ((List.finRange 4).filter (fun p => p != s && p != d)).getD (i.val - 1) s, d]

theorem tiny_valid : MultiplexedTransmission.Valid tiny := by decide
theorem tiny_disjoint : MultiplexedTransmission.InternallyDisjoint tiny := by decide
theorem line_valid : MultiplexedTransmission.Valid line := by decide
theorem line_disjoint : MultiplexedTransmission.InternallyDisjoint line := by decide
theorem k4_valid : MultiplexedTransmission.Valid k4 := by decide
theorem k4_disjoint : MultiplexedTransmission.InternallyDisjoint k4 := by decide

example : line.edge 0 2 = false ∧ (line.paths 0 2 0).length = 3 ∧
    (line.paths 0 1 0).length = 2 := by decide
example : SolvesOn tiny.edge (compiledEIG false tiny) 0 :=
  compiledEIG_solvesOn false tiny tiny_valid tiny_disjoint (by decide) (by decide)
example : SolvesOn line.edge (compiledEIG false line) 0 :=
  compiledEIG_solvesOn false line line_valid line_disjoint (by decide) (by decide)
example : SolvesOn k4.edge (compiledEIG false k4) 1 :=
  compiledEIG_solvesOn false k4 k4_valid k4_disjoint (by decide) (by decide)

def physicalGood {n : Nat} (bits : Nat) : Run n (PhysicalMessage n) where
  input p := bits.testBit p.val
  good _ := true
  faultyWire _ _ _ := none

-- n=2/f0 really executes hop 1 in physical round zero, even with no loops.
example : (compiledEIG false tiny).send 0 1 0 ((compiledEIG false tiny).init 0 true) =
    some [⟨0, 1, 0, [([], some true)]⟩] := by decide
example : (compiledEIG false tiny).send 0 0 0 ((compiledEIG false tiny).init 0 true) = none := by decide
example : observe (masked tiny.edge (compiledEIG false tiny)) (physicalGood 3) 1 0 = some true := by decide

#eval require "n=2/f0: L=1, all inputs and both defaults, persistent boundaries"
  ([false, true].all fun d => (List.range 4).all fun bits =>
    (List.finRange 2).all fun q =>
      let P := masked tiny.edge (compiledEIG d tiny)
      let r := physicalGood bits
      observe P r 0 q == none &&
      observe P r 1 q == observe (eigProtocol d 0) (allGood bits) 1 q &&
      (observe P r 1 q).isSome && observe P r 2 q == observe P r 1 q)

-- These are actual physical observations: the intermediate boundaries are
-- silent, while each later macro boundary retains the virtual decision.
#eval require "noncomplete line/f0: all 8 inputs, physical deadline 2"
  ((List.range 8).all fun bits => (List.finRange 3).all fun q =>
    let P := masked line.edge (compiledEIG false line)
    let r := physicalGood bits
    let expected := some (decide (((List.finRange 3).filter (fun p => bits.testBit p.val)).length ≥ 2))
    observe P r 0 q == none && observe P r 1 q == none &&
    observe P r 2 q == expected && observe P r 3 q == none &&
    observe P r 4 q == expected)

/-- Actual physical faulty envelopes: omission, duplicate route tags, malformed
whole-packet payloads, wrong channel tags and receiver/round-dependent reports.
The relay parser takes the first route tag; EIG then validates its whole payload. -/
def physicalBad : Run 4 (PhysicalMessage 4) where
  input _ := false
  good p := p != 3
  faultyWire rho p q :=
    let packet := honestBundle (rho / 3) p (fun _ => some (q.val % 2 == 1))
    if (rho + q.val) % 4 = 0 then none else some
      [⟨p.val, q.val, 0, packet⟩, ⟨p.val, q.val, 0, []⟩,
       ⟨p.val, q.val, 1, packet⟩, ⟨p.val, q.val, 2, packet⟩,
       ⟨99, q.val, 0, packet⟩, ⟨0, 1, 99, packet⟩, ⟨0, 1, 1, [([0, 0], some true)]⟩]

example : faultCount physicalBad = 1 := by decide
example : physicalBad.faultyWire 0 3 1 ≠ physicalBad.faultyWire 0 1 3 := by decide
example : NetworkSimulation.DecidesBy (masked k4.edge (compiledEIG false k4)) physicalBad 6 :=
  compiledEIG_deadline false k4 k4_valid k4_disjoint (by decide) physicalBad (by decide)

#eval require "compiled K4/f1: actual physical observations at deadline 6"
  (([0, 1, 2] : List (Fin 4)).all fun q =>
    let P := masked k4.edge (compiledEIG false k4)
    observe P physicalBad 3 q == none && observe P physicalBad 5 q == none &&
    observe P physicalBad 6 q == some false)

-- A concrete all-pairs certificate family also goes through the executable
-- certificate assembler, including harmless uncertified diagonal routes.
def lineCertificates (s d : Fin 3) (distinct : s ≠ d) :
    VertexConnectivity.Certificate line.edge 0 s d where
  config := line.channel s d
  source_eq := rfl
  destination_eq := rfl
  edge_eq := rfl
  valid := line_valid s d distinct
  disjoint := line_disjoint s d distinct
  injective := by intro i j _; apply Fin.ext; omega

example : (certificatesConfig line.edge lineCertificates).paths 0 0 0 = [0] := by decide
example : (certificatesConfig line.edge lineCertificates).paths 0 2 0 = [0, 1, 2] := by decide
#eval require "supplied certificates execute on the noncomplete line"
  (observe (masked line.edge (compiledEIG false (certificatesConfig line.edge lineCertificates)))
    (physicalGood 7) 2 2 == some true)

-- Symbolic APIs: no equality hypothesis on arbitrary existential witnesses.
example {n f : Nat} (E : Adjacency n) (hs : Symmetric E) (hn : 2 ≤ n) :
    (∃ S : Type, ∃ M : Type, ∃ P : Protocol n S M, SolvesOn E P f) ↔
      3 * f < n ∧ RobustConnectivity E (2 * f) := exists_protocol_iff E hs hn

example (E : Adjacency 3) (hs : Symmetric E) :
    ¬ (∃ S : Type, ∃ M : Type, ∃ P : Protocol 3 S M, SolvesOn E P 1) := by
  intro h
  have impossible := ((exists_protocol_iff E hs (by decide)).mp h).1
  omega

-- n=1 genuinely breaks the equivalence: an unrestricted protocol exists,
-- but robustness is false. n=0 and n=1 do not satisfy the theorem's gate.
example : ¬ (2 ≤ 0) ∧ ¬ (2 ≤ 1) := by decide
example (E : Adjacency 1) (f : Nat) :
    (∃ S : Type, ∃ M : Type, ∃ P : Protocol 1 S M, SolvesOn E P f) ∧
      ¬ RobustConnectivity E (2 * f) :=
  ⟨⟨Bool, Unit, singletonProtocol, singleton_solvesOn E f⟩, singleton_not_robust E (2 * f)⟩

#print axioms state_eq_wholeHistory
#print axioms state_prefix_stable
#print axioms resolve_eq_deadline
#print axioms observe_eq_wholeObserve
#print axioms eig_solves
#print axioms eig_deadline
#print axioms compiledEIG
#print axioms compiledEIG_solvesOn
#print axioms compiledEIG_at_deadline
#print axioms compiledEIG_deadline
#print axioms certificatesConfig
#print axioms graphConfig
#print axioms graphConfig_valid
#print axioms graphEIG_solvesOn
#print axioms exists_protocol_iff

end NetworkConsensusChecks
