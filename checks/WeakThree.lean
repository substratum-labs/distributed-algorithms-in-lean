import Lean
import DistributedAlgorithms.WeakThree

open DistributedAlgorithms
open ByzantineLower (Protocol Run state inbox observe faultCount)
open WeakByzantine (WeakSolves)
open WeakThree

variable {S : Type u} {M : Type v} (P : Protocol 3 S M) (a b : Int → Bool)

example : ¬ WeakSolves P 1 := no_three_process_weak_protocol P

example (x : Int) (t : Nat) (h : ∀ y, x - t ≤ y → y ≤ x + t → a y = b y) :
    cycleState P a t x = cycleState P b t x := state_locality P a b t x h

example (k : Nat) (t : Nat) (x : Int) :
    cycleState P (ringInput k) t (x + 6*k) = cycleState P (ringInput k) t x :=
  ring_state_periodic P k t x

example (t₀ t₁ : Nat) : CenterGeometry t₀ t₁ (t₀+t₁+1) := sized_geometry t₀ t₁

example (x : Int) (t : Nat) (v : Bool) (h : ∀ y, x-t ≤ y → y ≤ x+t → a y = v) :
    cycleState P a t x = state P (uniformRun v) t (role x) :=
  uniform_state_of_ball P a t x v h

example (x : Int) (t : Nat) :
    faultCount (pairRun P a x) = 1 ∧
    state P (pairRun P a x) t (role x) = cycleState P a t x ∧
    state P (pairRun P a x) t (role (x+1)) = cycleState P a t (x+1) :=
  ⟨pair_faultCount P a x, pair_states P a x t⟩

-- Both receivers read the actual port from identity 0. They observe at different boundaries.
private def readZero : Protocol 3 Bool Bool where
  init _ b := b
  send _ _ _ old := some old
  next _ _ old received := (received 0).getD old
  decide p t old := if t = p.val then some old else none

-- Only copy 3's input changes on the six-site ring. Copy 2 first detects it at boundary 1.
private def changed (x : Int) := ringInput 1 x && decide (x % 6 ≠ 3)

example : ringInput 1 2 = changed 2 ∧
    cycleState readZero (ringInput 1) 0 2 = cycleState readZero changed 0 2 ∧
    cycleState readZero (ringInput 1) 1 2 = true ∧ cycleState readZero changed 1 2 = false := by
  decide

private def realPair := pairRun readZero (ringInput 1) 1

-- Replay copy 0 to both recipients, including receiver 2 whose neighbor is really copy 3.
private def wrongPair : Run 3 Bool := { realPair with
  faultyWire := fun t p q => readZero.send p q t (cycleState readZero (ringInput 1) t 0) }

example : realPair.good 0 = false ∧ realPair.good 1 = true ∧ realPair.good 2 = true ∧
    inbox readZero realPair 0 (state readZero realPair 0) 1 0 = some false ∧
    inbox readZero realPair 0 (state readZero realPair 0) 2 0 = some true ∧
    inbox readZero wrongPair 0 (state readZero wrongPair 0) 2 0 = some false ∧
    state readZero realPair 1 2 = true ∧ state readZero wrongPair 1 2 = false := by decide

example : observe readZero realPair 1 1 = some false ∧
    observe readZero realPair 2 2 = some true := by decide

#print axioms sized_geometry
#print axioms uniform_state_of_ball
#print axioms uniform_decision
#print axioms adjacent_agreement
#print axioms propagate_event
#print axioms pair_faultCount
#print axioms state_locality
#print axioms ring_state_periodic
#print axioms pair_states
#print axioms no_three_process_weak_protocol

-- Walk types and proof bodies in the kernel environment. Looking only at file
-- imports would include the strong lower bound even for a proof using just the local model.
open Lean in
run_cmd do
  let env ← getEnv
  let forbidden := [``ByzantineLower.Correct, ``ByzantineLower.Solves,
    ``ByzantineLower.no_three_process_protocol]
  let mut pending := [``no_three_process_weak_protocol]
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
  for n in [``uniform_decision, ``uniform_state_of_ball, ``pair_states, ``propagate_event] do
    unless visited.contains n do throwError "Could not trace the proof of {n}"
