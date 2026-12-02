import Lean
import DistributedAlgorithms.WeakPopulation

open DistributedAlgorithms
open ByzantineLower (Protocol Run observe faultCount)
open ByzantinePopulation (Matrix compile liftRun representative)
open WeakByzantine (WeakCorrect WeakSolves twoProtocol two_solves)
open WeakPopulation

section Signatures
variable {n f : Nat} {S : Type u} {M : Type v} (P : Protocol n S M) (hn : 3 ≤ n)

example (r : Run 3 (Matrix n M)) (h : WeakCorrect P (liftRun r)) :
    WeakCorrect (compile P hn) r := compile_weak_correct P hn r h

example (hf : n ≤ 3 * f) (h : WeakSolves P f) : WeakSolves (compile P hn) 1 :=
  compile_weak_solves P hn hf h

example (hf : n ≤ 3 * f) : ¬ WeakSolves P f := no_weak_population_protocol P hn hf
example (h : WeakSolves P f) : 3 * f < n := weak_population_necessity P hn h
example : (∃ (S M : Type) (P : Protocol n S M), WeakSolves P f) ↔ 3 * f < n :=
  weak_population_iff hn

-- Each bad block supplies a specific original that falsifies the all-good premise.
example (r : Run 3 (Matrix n M)) (b : Fin 3) (bad : r.good b = false) :
    ¬ (∀ p, (liftRun r).good p = true) := by
  intro good
  have atRep := good (representative hn b)
  simp [liftRun, bad] at atRep
end Signatures

example {S : Type u} {M : Type v} (P : Protocol 6 S M) : ¬ WeakSolves P 2 :=
  no_weak_population_protocol P (by decide) (by decide)
example : ∃ (S M : Type) (P : Protocol 7 S M), WeakSolves P 2 :=
  (weak_population_iff (by decide)).2 (by decide)

example : WeakSolves twoProtocol 1 ∧ ¬ (3 * 1 < 2) := ⟨two_solves 1, by decide⟩
example (f : Nat) : WeakSolves twoProtocol f ∧ (¬ (3 * f < 2) ↔ 1 ≤ f) :=
  ⟨two_solves f, by omega⟩

-- Each process saves sender 3's round-zero port and emits a single event at its own boundary.
private def readThree : Protocol 5 Bool Bool where
  init _ bit := bit
  send _ _ _ old := some old
  next _ t old received := if t = 0 then (received 3).getD false else old
  decide p t old := if t = p.val + 1 then some old else none

private def compiled := compile readThree (by decide)
private abbrev BlockRun := Run 3 (Matrix 5 Bool)

private def mixed : BlockRun := { WeakThree.uniformRun false with input := fun b => b == 1 }

example : faultCount (liftRun mixed) = 0 ∧ (∀ p, (liftRun mixed).good p = true) ∧
    (List.finRange 5).map (liftRun mixed).input = [false, true, false, false, true] ∧
    ¬ (∃ v, ∀ p, (liftRun mixed).input p = v) := by decide

-- The representatives' events occur at three distinct boundaries, with no common decision time.
example : ∀ b : Fin 3,
    observe compiled mixed b.val b = none ∧
    observe readThree (liftRun mixed) (b.val + 1) (representative (by decide) b) = some false ∧
    observe compiled mixed (b.val + 1) b = some false ∧
    observe compiled mixed (b.val + 2) b = none := by decide

-- Both bits satisfy both weak-validity premises and produce the indicated events.
example : ∀ v : Bool,
    let r : BlockRun := WeakThree.uniformRun v
    (∀ p, (liftRun r).good p = true) ∧ (∀ p, (liftRun r).input p = v) ∧
    (∀ b : Fin 3, observe readThree (liftRun r) (b.val + 1) (representative (by decide) b) = some v ∧
      observe compiled r (b.val + 1) b = some v) := by decide

-- The faulty transcript omits packets addressed to block 0 and carries true to both honest blocks.
private def oneBad : BlockRun := { (WeakThree.uniformRun true : BlockRun) with
  good := fun b => b != 0
  faultyWire := fun _ _ c => if c = 0 then none else some (fun _ _ => some true) }

example : faultCount oneBad = 1 ∧ faultCount (liftRun oneBad) = 2 ∧
    (List.finRange 5).map (liftRun oneBad).good = [false, true, true, false, true] ∧
    (∀ p, (liftRun oneBad).input p = true) ∧ ¬ (∀ p, (liftRun oneBad).good p = true) := by decide

-- Original 0 sees an omitted peer port from 3. Compiled block 0 computes that port locally.
-- Both honest representatives see true even though the failure-free premise fails.
example : observe readThree (liftRun oneBad) 1 0 = some false ∧
    observe compiled oneBad 1 0 = some true ∧
    (∀ b : Fin 3, oneBad.good b = true →
      observe readThree (liftRun oneBad) (b.val + 1) (representative (by decide) b) = some true ∧
      observe compiled oneBad (b.val + 1) b = some true) := by decide

#print axioms compile_weak_correct
#print axioms compile_weak_solves
#print axioms no_weak_population_protocol
#print axioms weak_population_necessity
#print axioms weak_population_iff

-- Trace only the impossibility proof. The positive EIG construction uses strong sufficiency.
open Lean in
run_cmd do
  let env ← getEnv
  let forbidden := [``ByzantineLower.Correct, ``ByzantineLower.Solves,
    ``ByzantineLower.pair_observe, ``ByzantineLower.pair_state, ``ByzantineLower.local_neighbor_simulation,
    ``ByzantineLower.no_three_process_protocol, ``ByzantinePopulation.compile_correct,
    ``ByzantinePopulation.compile_solves, ``ByzantinePopulation.no_population_protocol_of_three_le,
    ``ByzantinePopulation.two_replay_observe, ``ByzantinePopulation.two_forced_decision,
    ``ByzantinePopulation.no_two_process_protocol_one, ``ByzantinePopulation.no_two_process_protocol,
    ``ByzantinePopulation.no_population_protocol, ``ByzantinePopulation.population_necessity]
  let mut pending := [``no_weak_population_protocol]
  let mut visited : NameSet := {}
  while let n :: tail := pending do
    pending := tail
    if visited.contains n then continue
    visited := visited.insert n
    if forbidden.any (·.isPrefixOf n) then throwError "Strong agreement dependency {n}"
    let some idx := env.getModuleIdxFor? n | continue
    unless `DistributedAlgorithms |>.isPrefixOf env.header.moduleNames[idx]! do continue
    let some info := env.checked.get.find? n | throwError "Missing kernel declaration {n}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
  for n in [``compile_weak_correct, ``compile_weak_solves, ``ByzantinePopulation.block_observe,
      ``ByzantinePopulation.lift_faultCount, ``WeakThree.no_three_process_weak_protocol] do
    unless visited.contains n do throwError "Could not trace the proof of {n}"
