import DistributedAlgorithms.OrderedCrashAttachments
import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.VecNotation

namespace OrderedCrashAttachmentsChecks

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.IteratedCrashOverlap
open DistributedAlgorithms.OrderedCrashAttachments

private def parent : Simplex 3 Nat := fun _ => some 1

local instance : DecidableEq (Nat × Simplex 3 Nat) := inferInstance

private def left : Code 3 := ![some Finset.univ, some Finset.univ, none]
private def right : Code 3 := ![some Finset.univ, none, some Finset.univ]
private def enlarged : Code 3 := fun _ => some Finset.univ

-- Receiver 0 retains its old full inbox. In the next round it hears only
-- itself. From either two-survivor parent this costs one new crash.
private def alone : Finset (Vertex 3 (Nat × Simplex 3 Nat)) :=
  let own := (1, parent)
  {(0, own, ![some own, none, none])}

private def nextFaces (c : Code 3) : Finset (Finset (Vertex 3 (Nat × Simplex 3 Nat))) :=
  observedFaces [1] (interpret parent c)

#guard decide (alone ∈ nextFaces left)
#guard decide (alone ∈ nextFaces right)
#guard decide (alone ∉ nextFaces enlarged)

-- The second legal swap survivor may hear just 0 and 1. Both swaps keep
-- the full row at receiver 0, which the two parents share.
private def onlyPair : Finset (Fin 3) := {0,1}
private def partialAtOne : Code 3 := ![some Finset.univ, some onlyPair, none]
private def partialAtZero : Code 3 := ![some onlyPair, some Finset.univ, none]

#guard earlierNeighbors parent 1 left right == {left, partialAtOne}
#guard earlierNeighbors parent 1 right left == ∅
#guard decide (alone ∈ nextFaces partialAtOne)

private def selfOnly : Code 3 := ![some {0}, none, none]

private theorem supports_alone (c : Code 3) (h : Legal (ids (interpret parent c)) 1 selfOnly)
    (row : interpret (interpret parent c) selfOnly 0 = some ((1,parent), ![some (1,parent),none,none])) :
    PathSupported [1] (interpret parent c) alone :=
  pathSupported_singleton.mpr ⟨_, reachable_interpret h,
    Finset.singleton_subset_iff.mpr (mem_rows.mpr row)⟩

theorem budget_one_transport :
    ∃ c ∈ codes (ids parent) 1, Reachable 1 parent (interpret parent c) ∧
      attachmentKey (ids parent) c < attachmentKey (ids parent) right ∧
      AffordableNeighbor (interpret parent left) (interpret parent right) (interpret parent c) ∧
      PathSupported [1] (interpret parent c) alone := by
  have ha : Legal (ids parent) 1 left := ⟨by decide, by decide, by decide⟩
  have hb : Legal (ids parent) 1 right := ⟨by decide, by decide, by decide⟩
  have ne : left ≠ right := by decide
  have le : attachmentKey (ids parent) left ≤ attachmentKey (ids parent) right := by decide
  obtain ⟨c,hc,run,lt,neighbor,transport⟩ := ordered_transport (S := parent) ha hb ne le
  exact ⟨c, hc, run, lt, neighbor, transport 1 [] alone
    (supports_alone left ⟨by decide, by decide, by decide⟩ (by decide))
    (supports_alone right ⟨by decide, by decide, by decide⟩ (by decide))⟩

-- The mismatching inboxes [7,3,0] and [3,7,0] tie in all coordinates.
-- Each direction strictly repairs to [7,7,0] without changing survivors.
#guard attachmentKey (ids parent) partialAtOne == toLex (1, toLex (1,1))
#guard attachmentKey (ids parent) partialAtZero == attachmentKey (ids parent) partialAtOne
#guard earlierNeighbors parent 1 partialAtOne partialAtZero == {left}
#guard earlierNeighbors parent 1 partialAtZero partialAtOne == {left}

-- Adding a third survivor is affordable when one parent already has three.
#guard earlierNeighbors parent 1 enlarged right == {enlarged}

-- Equal sums also occur on different domains: {0,3} and {1,2}. Each
-- direction admits a strictly smaller exchange into {0,1}.
private def four : Simplex 4 Nat := fun _ => some 9
private def fullOn (F : Finset (Fin 4)) : Code 4 :=
  fun p => if p ∈ F then some Finset.univ else none

#guard
  let a := fullOn {0,3}
  let b := fullOn {1,2}
  let c := fullOn {0,1}
  attachmentKey (ids four) a == attachmentKey (ids four) b &&
    c ∈ earlierNeighbors four 2 a b && c ∈ earlierNeighbors four 2 b a

-- A zero budget permits only the unchanged full domain. With enough
-- budget for an empty output a singleton can attach to it from below.
#guard codes (ids parent) 0 == {enlarged}
#guard earlierNeighbors parent 0 enlarged enlarged == ∅
#guard
  let empty : Code 3 := fun _ => none
  let single : Code 3 := ![some {0}, none, none]
  empty ∈ codes (ids parent) 3 && single ∈ earlierNeighbors parent 3 left empty

end OrderedCrashAttachmentsChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let checkAxioms := fun (name : Name) => do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `DistributedAlgorithms.OrderedCrashAttachments do
      continue
    if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
    if info matches .thmInfo _ then checkAxioms name
  checkAxioms ``OrderedCrashAttachmentsChecks.budget_one_transport

open DistributedAlgorithms.OrderedCrashAttachments in
section
#print axioms mem_earlierNeighbors
#print axioms earlier_neighbor
#print axioms ordered_transport
end

#print axioms OrderedCrashAttachmentsChecks.budget_one_transport
