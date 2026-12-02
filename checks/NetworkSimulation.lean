import DistributedAlgorithms.NetworkSimulation

open DistributedAlgorithms
open ByzantineLower NetworkSimulation

namespace NetworkSimulationChecks

def tiny : MultiplexedTransmission.Config 2 0 where
  edge _ _ := true
  paths s d _ := [s, d]

def sensitive : Protocol 2 Nat Nat where
  init p bit := 10 * p.val + if bit then 1 else 0
  send s d t b := some (1000 * t + 100 * s.val + 10 * d.val + b)
  next q t b inbox := b + 10000 * t + 1000 * q.val +
    (inbox 0).getD 7 + 3 * (inbox 1).getD 11
  decide _ t b := if t = 0 ∨ t = 2 then some (b % 2 == 0) else none

def quiet : Run 2 (List (MultiplexedTransmission.Packet Nat)) where
  input _ := false
  good _ := true
  faultyWire _ _ _ := none

-- L=1: the first real send is at physical round zero, and carries hop 1.
example : (compiled sensitive tiny).send 0 1 0
    ((compiled sensitive tiny).init 0 false) = some [⟨0, 1, 0, 10⟩] := by decide

example : MultiplexedTransmission.Valid tiny := by decide
example : MultiplexedTransmission.InternallyDisjoint tiny := by decide
example : (compiled sensitive tiny).send 0 0 0
    ((compiled sensitive tiny).init 0 false) = none := by decide
example : (physicalState sensitive tiny quiet 1 0).base = 330 ∧
    (physicalState sensitive tiny quiet 1 1).base = 1380 := by decide
-- The just-decoded value and the next window's stored cache are different.
example : preReset sensitive tiny quiet 0 1 0 1 0 = some 10 ∧
    (physicalState sensitive tiny quiet 1 1).cache 0 1 0 = none ∧
    (physicalState sensitive tiny quiet 1 0).cache 0 1 0 = some 1340 := by decide

/-- Every method distinguishes identities and virtual time. Sends also
distinguish recipients and alternate one channel between absence and presence. -/
def changing (n : Nat) : Protocol n Nat Nat where
  init p bit := 10 * p.val + if bit then 1 else 0
  send s d t b := if s.val = 2 ∧ d.val = 0 ∧ t % 2 = 0 then none
    else some (1000 * t + 100 * s.val + 10 * d.val + b)
  next q t b received := 17 * b + 10000 * t + 1000 * q.val +
    ((List.finRange n).map fun s => (s.val + 1) * (received s).getD 7).sum
  decide q t b := if t = q.val ∨ t = q.val + 2 then some (b % 2 == 0) else none

def line : MultiplexedTransmission.Config 3 0 where
  edge p q := decide (p.val + 1 = q.val ∨ q.val + 1 = p.val)
  paths s d _ := if s = d then [s]
    else if s = 0 ∧ d = 2 then [0, 1, 2]
    else if s = 2 ∧ d = 0 then [2, 1, 0] else [s, d]

def allGood (n : Nat) (bits : Nat := 0) : Run n (List (MultiplexedTransmission.Packet Nat)) where
  input p := bits / 2 ^ p.val % 2 == 1
  good _ := true
  faultyWire _ _ _ := none

example : MultiplexedTransmission.Valid line := by decide
example : MultiplexedTransmission.InternallyDisjoint line := by decide
example : line.edge 0 2 = false ∧ (line.paths 0 2 0).length = 3 ∧
    (line.paths 0 1 0).length = 2 := by decide
-- The direct channel arrives at hop 1; the other needs hop 2.
example : (physicalState (changing 3) line (allGood 3) 1 1).cache 0 1 0 = some 10 ∧
    (physicalState (changing 3) line (allGood 3) 1 2).cache 0 2 0 = none ∧
    preReset (changing 3) line (allGood 3) 0 2 0 2 0 = some 20 := by decide
-- Boundary zero is visible, intermediate boundaries are silent, and a
-- decision at virtual zero need not persist at virtual one.
example : observe (ByzantineConnectivity.masked line.edge (compiled (changing 3) line))
    (allGood 3) 0 0 = some true := by decide
example : ∀ q, observe (ByzantineConnectivity.masked line.edge (compiled (changing 3) line))
    (allGood 3) 1 q = none := by decide
example : observe (ByzantineConnectivity.masked line.edge (compiled (changing 3) line))
    (allGood 3) 2 0 = none := by decide

/-- All three K4 routes: direct, via the smaller other identity, via the
larger other identity. Diagonal edges intentionally exist. -/
def k4 : MultiplexedTransmission.Config 4 1 where
  edge _ _ := true
  paths s d i := if s = d then [s] else if i = 0 then [s, d]
    else [s, ((List.finRange 4).filter (fun p => p != s && p != d)).getD (i.val - 1) s, d]

theorem k4_valid : MultiplexedTransmission.Valid k4 := by decide
theorem k4_disjoint : MultiplexedTransmission.InternallyDisjoint k4 := by decide

-- Virtual destinations 1, 2, 3 share actual physical recipient 1.
example : (compiled (changing 4) k4).send 0 1 0
    ((compiled (changing 4) k4).init 0 false) =
      some [⟨0, 1, 0, 10⟩, ⟨0, 2, 1, 20⟩, ⟨0, 3, 1, 30⟩] := by decide
-- On the next physical hop, original sources 0 and 2 share sender 1's port
-- to 3. Their virtual source tags are retained, not replaced by physical 1.
example : (compiled (changing 4) k4).send 1 3 1
    (physicalState (changing 4) k4 (allGood 4) 1 1) =
      some [⟨0, 3, 1, 30⟩, ⟨2, 3, 2, 250⟩] := by decide

/-- Per-recipient, per-round corruption; omissions, empty envelopes, unknown
channel/route tags, conflicting duplicates and replayed values. All virtual
tags are available to the adversary, including channels it does not own. -/
def poison (rho : Nat) (p q : Fin 4) : List (MultiplexedTransmission.Packet Nat) :=
  let value := 900000 + 10000 * rho + 100 * p.val + q.val
  [⟨99, q.val, 0, value⟩, ⟨p.val, 99, 0, value + 1⟩, ⟨p.val, q.val, 99, value + 2⟩] ++
    (List.finRange 4).flatMap fun s => (List.finRange 4).flatMap fun d =>
      [⟨s.val, d.val, 0, value⟩, ⟨s.val, d.val, 0, 42⟩,
       ⟨s.val, d.val, 1, value + 3⟩, ⟨s.val, d.val, 2, 42⟩]

def corrupt (bits : Nat) (bad : Fin 4) : Run 4 (List (MultiplexedTransmission.Packet Nat)) where
  input p := bits / 2 ^ p.val % 2 == 1
  good p := p != bad
  faultyWire rho p q := if (rho + p.val + q.val) % 5 = 0 then none
    else if (rho + p.val + q.val) % 5 = 1 then some [] else some (poison rho p q)

theorem corrupt_faultCount (bits : Nat) (bad : Fin 4) : faultCount (corrupt bits bad) = 1 := by
  have counts : ∀ b : Fin 4, (List.finRange 4).countP (fun p => !(p != b)) = 1 := by decide
  exact counts bad
example : (windowEnvironment (corrupt 0 2) 3).faulty 2 2 1 =
    unwrap ((corrupt 0 2).faultyWire 10 2 1) := rfl
example : (windowEnvironment (corrupt 0 2) 3).faulty 0 2 1 = [] := rfl
example : (windowEnvironment (corrupt 0 2) 3).faulty 1 2 1 ≠
    (windowEnvironment (corrupt 0 2) 3).faulty 1 1 2 := by decide
-- Unknown tags are ignored, the first duplicate wins, and the physical
-- receiver changes the value. Late injections cannot overwrite a finished hop.
example : (physicalState (changing 4) k4 (corrupt 0 2) 1 1).cache 2 1 0 = some 900201 ∧
    (physicalState (changing 4) k4 (corrupt 0 2) 1 0).cache 2 0 0 = some 900200 := by decide
example : preReset (changing 4) k4 (corrupt 0 2) 0 1 2 1 0 = some 900201 := by decide

-- Nonedges are poisoned even on a faulty port. The real masked execution
-- and the compiler's local filter both discard it; physical self is empty.
def poisonedLine : Run 3 (List (MultiplexedTransmission.Packet Nat)) where
  input _ := false
  good p := p != 0
  faultyWire _ _ _ := some [⟨0, 2, 0, 777⟩, ⟨0, 2, 0, 888⟩]

example : physicalPorts line 2 (actualInbox (changing 3) line poisonedLine 0 2) 0 = [] := by decide
example : physicalPorts line 0 (actualInbox (changing 3) line poisonedLine 0 0) 0 = [] := by decide
example : physicalPorts line 1 (actualInbox (changing 3) line poisonedLine 0 1) 0 =
    [⟨0, 2, 0, 777⟩, ⟨0, 2, 0, 888⟩] := by decide
example : physicalPorts k4 2 (fun _ => some (poison 0 2 2)) 2 = [] := by decide

/-- The empty list below is a base VALUE, not an empty physical envelope. -/
def listPayload : Protocol 2 (Fin 2 → Option (List Nat)) (List Nat) where
  init _ _ := fun _ => none
  send s _ _ _ := if s = 0 then some [] else none
  next _ _ _ received := received
  decide _ _ _ := none

def listQuiet : Run 2 (List (MultiplexedTransmission.Packet (List Nat))) where
  input _ := false
  good _ := true
  faultyWire _ _ _ := some []

example : unwrap (M := List Nat) none = [] ∧ unwrap (M := List Nat) (some []) = [] := by decide
example : (compiled listPayload tiny).send 0 1 0
    ((compiled listPayload tiny).init 0 false) = some [⟨0, 1, 0, []⟩] := by decide
example : (compiled listPayload tiny).send 1 0 0
    ((compiled listPayload tiny).init 1 false) = none := by decide
example : (physicalState listPayload tiny listQuiet 1 1).base 0 = some [] ∧
    (physicalState listPayload tiny listQuiet 1 0).base 1 = none ∧
    (physicalState listPayload tiny listQuiet 1 0).base 0 = some [] := by decide

/-- Finite executable comparisons of the actual protocol recursion with the
induced replay. This checks only good observers, as the theorem requires. -/
def boundaryMatches {n f : Nat} (P : Protocol n Nat Nat)
    (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet Nat))) (windows : Nat) : Bool :=
  (List.range (windows + 1)).all fun t => (List.finRange n).all fun q =>
    !r.good q || ((physicalState P c r (t * windowLength n) q).base ==
      state P (inducedRun P c r) t q)

def require (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println (name ++ ": passed") else throw (IO.userError (name ++ ": FAILED"))

#eval require "n=2, three changing windows" (boundaryMatches sensitive tiny quiet 3)
#eval require "n=2, explicit second-window bases"
  ((physicalState sensitive tiny quiet 2 0).base == 19100 &&
   (physicalState sensitive tiny quiet 2 1).base == 21190)
#eval require "line graph, all 8 inputs, three changing windows"
  ((List.range 8).all fun bits => boundaryMatches (changing 3) line (allGood 3 bits) 3)
#eval require "K4/f1, all 16 inputs and each faulty identity, two changing windows"
  ((List.range 16).all fun bits => (List.finRange 4).all fun bad =>
    boundaryMatches (changing 4) k4 (corrupt bits bad) 2)

-- Nonpersistent early and late decisions, with no intervening observations.
#eval require "early/late decisions and silent intermediate boundaries"
  ((List.range 8).all fun rho => (List.finRange 3).all fun q =>
    observe (ByzantineConnectivity.masked line.edge (compiled (changing 3) line))
      (allGood 3) rho q ==
      (if rho % 2 = 0 then observe (changing 3) (inducedRun (changing 3) line (allGood 3))
        (rho / 2) q else none))

-- Explicitly exercise deadlines without assuming decisions persist afterward.
example (R : Nat) (deadline : DecidesBy (changing 3)
    (inducedRun (changing 3) line (allGood 3)) R) :
    DecidesBy (ByzantineConnectivity.masked line.edge (compiled (changing 3) line))
      (allGood 3) (R * 2) :=
  deadline_dilation (changing 3) line (by decide) (by decide) (allGood 3)
    (by decide) (by decide) R deadline

-- The symbolic APIs retain arbitrary types and require no DecidableEq S.
example {n f : Nat} {S : Type u} {M : Type v} [DecidableEq M]
    (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (h : Solves P f) :
    ByzantineConnectivity.SolvesOn c.edge (compiled P c) f :=
  solvesOn P c valid disjoint hn h

example (bits : Nat) (bad q : Fin 4) (t : Nat) (good : (corrupt bits bad).good q = true) :
    (physicalState (changing 4) k4 (corrupt bits bad) (t * 3) q).base =
      state (changing 4) (inducedRun (changing 4) k4 (corrupt bits bad)) t q := by
  apply base_simulation (changing 4) k4 k4_valid k4_disjoint (corrupt bits bad) (by decide)
  · exact Nat.le_of_eq (corrupt_faultCount bits bad)
  · exact good

#print axioms physicalPorts_eq_window
#print axioms window_correspondence
#print axioms preReset_eq_window
#print axioms cache_channel
#print axioms remote_delivery
#print axioms base_simulation
#print axioms observation_correspondence
#print axioms correct_transfer
#print axioms solvesOn
#print axioms deadline_dilation

end NetworkSimulationChecks
