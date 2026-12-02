import DistributedAlgorithms.FloodMin
import Lean

namespace FloodMinChecks

open DistributedAlgorithms.FloodMin
open DistributedAlgorithms.StoppingConsensus (Schedule PartialSends)

-- Two senders crash on different ports. Frozen values remain visible at both boundaries.
private def inputs (p : Fin 5) : Nat := #[0, 1, 4, 5, 6][p.val]!
private def stops : Schedule 5 := fun p => if p.val < 2 then some 0 else none
private def fragments : PartialSends 5 := fun _ p q => (p == 0 && q == 2) || (p == 1 && q == 3)

#guard (run inputs stops fragments (rounds 2 2) 1).toList == [0, 1, 0, 1, 4]
#guard (liveValues inputs stops fragments 2 1).card == 3
#guard (run inputs stops fragments 2 2).toList == [0, 1, 0, 0, 0]
#guard (List.range 3).map (messages inputs stops fragments 2) == [0, 14, 26]
#guard (List.finRange 5).map (decision inputs stops fragments 2 2) ==
  [none, none, some 0, some 0, some 0]

-- No failures, repeated inputs and a signed input domain. Even the minimum
-- holder sends a packet to each peer. For k = 1 everyone decides that input.
private def repeated (p : Fin 3) : Int := #[4, -2, -2][p.val]!
private def never : Schedule 3 := fun _ => none
private def empty : PartialSends 3 := fun _ _ _ => false

#guard rounds 0 1 == 1 && (liveValues repeated never empty 1 0).card == 2
#guard (run repeated never empty 1 1).toList == [-2, -2, -2]
#guard (decisionValues repeated never empty 1 1).card == 1 && messages repeated never empty 1 1 == 6

-- With k > f, one partial send in the only round permits unequal final
-- decisions. At k = 1 the very same schedule gives a second round.
private def three (p : Fin 3) : Nat := #[0, 3, 4][p.val]!
private def firstStops : Schedule 3 := fun p => if p = 0 then some 0 else none
private def toOne : PartialSends 3 := fun _ _ q => q == 1

#guard rounds 1 2 == 1 && rounds 1 1 == 2
#guard (List.finRange 3).map (decision three firstStops toOne 1 1) == [none, some 0, some 3]
#guard (List.finRange 3).map (decision three firstStops toOne 2 2) == [none, some 0, some 0]
#guard messages three firstStops toOne 1 1 == 5 && messages three firstStops toOne 2 2 == 9

-- Process 1 decides at boundary one, then stops during round index one.
-- Its record is still included after the stop. No wire emits after the deadline.
private def earlyAndLate : Schedule 3 := fun p => #[some 0, some 1, none][p.val]!
#guard rounds 2 3 == 1 && decision three earlyAndLate toOne 1 0 1 == none
#guard decision three earlyAndLate toOne 1 1 1 == some 0
#guard !DistributedAlgorithms.StoppingConsensus.live earlyAndLate 2 1
#guard (List.finRange 3).map (decision three earlyAndLate toOne 1 2) == [none, some 0, some 3]
#guard (decisionValues three earlyAndLate toOne 1 2).card == 2
#guard roundPayloads three earlyAndLate toOne 1 1 == [] && messages three earlyAndLate toOne 1 2 == 5

-- No survivor at the deadline, and a singleton network with no self-message.
#guard (decisionValues three (fun _ => some 0) empty (rounds 3 1) 4).card == 0
#guard messages (n := 1) (fun _ => 7) (fun _ => none) (fun _ _ _ => true) 1 1 == 0

private def bounded (p : Fin 3) : Fin 8 := #[0, 3, 4][p.val]!
private def threeBits : Fin 8 ↪ BitVec 3 where
  toFun a := BitVec.ofFin a
  inj' := by
    intro a b h
    exact congrArg BitVec.toFin h
#guard payloadBits bounded firstStops toOne threeBits 1 2 == 15

section Contract
variable {n : Nat} {V : Type*} [LinearOrder V] (x : Fin n → V)
variable (s : Schedule n) (g : PartialSends n) {f k : Nat}
local notation "R" => rounds f k

example (hk : 0 < k) (budget : (DistributedAlgorithms.StoppingConsensus.events s).length ≤ f) :
    (decisionValues x s g R R).card ≤ k := k_agreement x s g hk budget le_rfl

example {v : Fin n} {t : Nat} {a : V} (h : decision x s g R t v = some a) :
    ∃ u, x u = a := validity x s g h

example (t : Nat) (b : Nat) (encode : V ↪ BitVec b) :
    payloadBits x s g encode R t ≤ R * (n * (n-1)) * b := payloadBits_bound x s g encode R t
end Contract

end FloodMinChecks

/- Audit all theorem bodies owned by the module, including private lemmas. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `DistributedAlgorithms.FloodMin do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if count == 0 then throwError "no FloodMin theorems found"
  IO.println s!"Audited {count} FloodMin theorem declarations."

#print axioms DistributedAlgorithms.FloodMin.one_round_bound
#print axioms DistributedAlgorithms.FloodMin.crashes_sum_le
#print axioms DistributedAlgorithms.FloodMin.k_agreement
#print axioms DistributedAlgorithms.FloodMin.validity
#print axioms DistributedAlgorithms.FloodMin.termination
#print axioms DistributedAlgorithms.FloodMin.stopped_no_decision
#print axioms DistributedAlgorithms.FloodMin.messages_bound
#print axioms DistributedAlgorithms.FloodMin.payloadBits_bound
