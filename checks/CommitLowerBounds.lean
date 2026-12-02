import DistributedAlgorithms.CommitLowerBounds
import DistributedAlgorithms.TwoPhaseCommit
import Lean

namespace CommitLowerBoundsChecks

open DistributedAlgorithms CommitTemporal CommitLowerBounds
open StoppingRounds (Program Execution arrival run event)

/-- Participant 0 sends yes to 1 or a veto to 2. If 1 hears silence, it
warns 2 in the following round. Participant 2 decides from these alarms. -/
private def alarm : Program 3 Bool Bool where
  init _ vote := vote
  send t u v ok :=
    if t = 0 && u = 0 && v = 1 && ok then some true
    else if (t = 0 && u = 0 || t = 1 && u = 1) && v = 2 && !ok then some false
    else none
  next t q ok inbox :=
    if t = 0 && q = 1 then (inbox 0).getD false
    else ok && (List.finRange 3).all (fun p => (inbox p).getD true)
  decide t q ok := if t = 2 && q = 2 then some ok else none

private def changed : Execution 3 := .initial fun q => q != 0
private def sourceOnly : Execution 3 := { changed with stop := fun q => if q = 0 then some 0 else none }
private def paired := alternate alarm 0 2

#guard yesPackets alarm 0 == [(0,1)] && yesPackets alarm 1 == []
#guard reaches (yesPackets alarm) 1 0 1 && !reaches (yesPackets alarm) 2 0 2
#guard arrival alarm changed 0 0 2 == some false && event alarm changed 2 2 == some false
#guard arrival alarm sourceOnly 0 0 2 == none && arrival alarm sourceOnly 1 1 2 == some false
#guard event alarm sourceOnly 2 2 == some false
#guard paired.input 0 == false && paired.input 1 && paired.input 2
#guard (List.finRange 3).map paired.stop == [some 0, some 1, none]
#guard !(run alarm paired 1 1).state && (run alarm paired 2 1) == (run alarm paired 1 1)
#guard arrival alarm paired 1 1 2 == none && event alarm paired 2 2 == some true
#guard (List.range 3).all (fun k => run alarm paired k 2 == run alarm (allYes 3) k 2)

/-- Feed the concrete two-phase program into the general all-yes traffic measure. -/
private def gather := yesPackets (TwoPhaseCommit.program (n := 3) 0)
#guard gather 0 == [(1,0),(2,0)] && gather 1 == [(0,1),(0,2)]
#guard packetCount gather 2 == 4 && (List.finRange 3).all (fun s => (List.finRange 3).all (reaches gather 2 s))
#guard event StoppingRounds.oneProcess (allYes 1) 0 0 == some true
#guard reaches (yesPackets StoppingRounds.oneProcess) 0 0 0 && packetCount (yesPackets StoppingRounds.oneProcess) 2 == 0

section Signatures

variable {n : Nat} {S : Type u} {M : Type v} (P : Program n S M)

example (safe : Safety P) (weak : WeakTermination P) (hn : 0 < n) :
    ∃ t, (∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b) ∧
      2*n-2 ≤ packetCount (yesPackets P) t := theorem_7_25 P hn safe weak

example (safe : Safety P) (strong : StrongTermination P) {f : Nat} (hn : f+2 ≤ n) :
    ∃ (e : Execution n) (i : Fin n), (StoppingRounds.stopped e.stop).length ≤ f ∧
      e.stop i = none ∧ (∀ t ≤ f, event P e t i = none) ∧
      ∃ k b, f+1 ≤ k ∧ event P e k i = some b := strong_round_lower_bound P safe strong hn

example (traffic : Traffic n) (t : Nat) (sources : List (Fin n)) (hs : sources.Nodup)
    (src : ∃ s, s ∈ sources) (paths : ∀ s ∈ sources, ∀ q, reaches traffic t s q = true) :
    n + sources.length - 2 ≤ packetCount traffic t := lemma_7_27 traffic t sources hs src paths

end Signatures
end CommitLowerBoundsChecks

/- Audit the transitive axioms of every theorem owned by the two proof modules. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless [`DistributedAlgorithms.CommitTemporal, `DistributedAlgorithms.CommitLowerBounds].contains
      env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"

#print axioms DistributedAlgorithms.CommitTemporal.mem_ports
#print axioms DistributedAlgorithms.CommitTemporal.reaches_succ
#print axioms DistributedAlgorithms.CommitTemporal.reaches_later
#print axioms DistributedAlgorithms.CommitTemporal.serial_wait
#print axioms DistributedAlgorithms.CommitTemporal.serial_send
#print axioms DistributedAlgorithms.CommitTemporal.reaches_serial
#print axioms DistributedAlgorithms.CommitTemporal.serial_senders
#print axioms DistributedAlgorithms.CommitTemporal.serial_count
#print axioms DistributedAlgorithms.CommitTemporal.lemma_7_27
#print axioms DistributedAlgorithms.CommitLowerBounds.strong_solves
#print axioms DistributedAlgorithms.CommitLowerBounds.strong_round_lower_bound
#print axioms DistributedAlgorithms.CommitLowerBounds.strong_population_round_bound
#print axioms DistributedAlgorithms.CommitLowerBounds.mem_yesPackets
#print axioms DistributedAlgorithms.CommitLowerBounds.stopped_by_iff
#print axioms DistributedAlgorithms.CommitLowerBounds.outside_live
#print axioms DistributedAlgorithms.CommitLowerBounds.alternate_emitted
#print axioms DistributedAlgorithms.CommitLowerBounds.outside_inbox
#print axioms DistributedAlgorithms.CommitLowerBounds.outside_state
#print axioms DistributedAlgorithms.CommitLowerBounds.outside_history
#print axioms DistributedAlgorithms.CommitLowerBounds.lemma_7_26
#print axioms DistributedAlgorithms.CommitLowerBounds.common_horizon
#print axioms DistributedAlgorithms.CommitLowerBounds.messages_by_decision
#print axioms DistributedAlgorithms.CommitLowerBounds.theorem_7_25
