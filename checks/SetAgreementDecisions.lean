import DistributedAlgorithms.SetAgreementDecisions
import Lean

namespace SetAgreementDecisionsChecks

open DistributedAlgorithms
open SetAgreementDecisions
open SetAgreementRounds (completeNetwork faultFree SetAgreementSafety)
open GraphStopping (Execution Protocol event)

-- An independent protocol observation on the physical stopping engine.
-- At 1 the last send 0→1 contains 4 and the self port contains 6. Process
-- 2 misses 0's send and deliberately sends nothing on its own port.
private def probe : Protocol 3 Nat Nat Nat where
  init _ a := a
  send u q t s := if u = 2 then none else some (s + q.val + t)
  next q _ old inbox := old + (inbox 0).getD 0 + (inbox q).getD 0
  decide _ t s := if t = 1 ∨ t = 3 then some s else none

private def run : Execution 3 Nat where
  input p := 3 + 2 * p.val
  stop p := if p = 0 then some 0 else if p = 1 then some 3 else none
  fragment _ u q := u == 0 && q == 1

private def physical (t : Nat) (p : Fin 3) :=
  (GraphStopping.stoppingState completeNetwork probe run t p,
   event completeNetwork probe run t p, GraphStopping.seen completeNetwork probe run t p)

private def decoded (t : Nat) (p : Fin 3) :=
  (histories run t p).map fun h =>
    (decodeState probe t p h, decodeEvent probe t p h, decodeSeen probe t p h)

example : physical 1 1 = (15, some 15, some 15) ∧ physical 1 2 = (7, some 7, some 7) := by decide
example : decoded 1 1 = some (physical 1 1) ∧ decoded 1 2 = some (physical 1 2) ∧
    decoded 1 0 = none := by decide
example : physical 2 1 = (32, none, some 15) ∧ physical 3 1 = (67, some 67, some 15) := by decide
example : decoded 2 1 = some (physical 2 1) ∧ decoded 3 1 = some (physical 3 1) := by decide

-- At boundary 3 both 1 and 2 are live. The same cutoff rescinds the stop
-- of 1, leaves 2 permanent, and retains the earlier stop of 0.
example : let e := GraphStopping.extend run 3
    e.stop 0 = some 0 ∧ e.stop 1 = none ∧ e.stop 2 = none ∧
      (StoppingRounds.stopped e.stop).length = 1 ∧
      ∀ p, GraphStopping.seen completeNetwork probe e 3 p = GraphStopping.seen completeNetwork probe run 3 p := by
  decide

-- Subdivide edge 01 at vertex 3. Edge 32 is shared by the two top cells.
private def triangle (A : Finset (Fin 3)) : Finset (Finset (Fin 4)) :=
  if A = Finset.univ then {{0, 3, 2}, {3, 1, 2}}
  else if A = {0, 1} then {{0, 3}, {3, 1}}
  else {A.map (Fin.castLEEmb (by decide))}

private def paired (A : Finset (Fin 3)) : Multiset (Finset (Fin 4)) :=
  if A = Finset.univ then {{3, 2}} else if A = {0, 1} then {{3}} else 0

private def subdivision : FaceChains (Fin 3) (Fin 4) where
  cells := triangle
  dimension := by decide
  augmentation := by decide
  incidence A many := by
    refine ⟨0, paired A, ?_⟩
    decide +revert

private def color (v : Fin 4) : Fin 3 := if v = 3 then 1 else ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem carried : ∀ A, A.Nonempty → ∀ C ∈ triangle A, C.image color ⊆ A := by decide

example : ∃ C ∈ triangle Finset.univ, C.image color = Finset.univ :=
  sperner_cell subdivision color carried

example : ((triangle Finset.univ).filter (fun C => C.image color = Finset.univ)) = {{0, 3, 2}} := by
  decide

-- The named vertices 1 and 3 share color 1. Erasing either one selects
-- the same image {1,2}, while their three-vertex cell has only two colors.
example : let C : Finset (Fin 4) := {3, 1, 2}
    C.card = 3 ∧ (C.image color).card = 2 ∧
      (C.filter fun v => (C.erase v).image color = {1, 2}).card = 2 := by decide

-- Remove one triangle while keeping all prescribed sides. Edge 32 now
-- occurs once in the top boundary and zero times in the side chains.
private def broken (A : Finset (Fin 3)) : Finset (Finset (Fin 4)) :=
  if A = Finset.univ then {{0, 3, 2}} else triangle A

example : ¬ ∃ K : FaceChains (Fin 3) (Fin 4), K.cells = broken := by
  rintro ⟨K, eq⟩
  have count := boundary_count K Finset.univ (by decide) (fun D => D = {3, 2})
  rw [eq] at count
  revert count
  decide

-- Realize these same vertices as named degree-zero histories in a single
-- fault-free run per cell. Even the input outside the cell lies on its face.
private def inputCarrier : CarrierChains (Fin 4) 4 0 2 0 Fin.valEmbedding where
  toFaceChains := subdivision
  vertex v := (v, (color v).val)
  distinct _ _ _ _ := fun _ _ _ _ h => h
  realize A hA C hC := by
    obtain ⟨a, ha⟩ := hA
    let x (p : Fin 4) := if p ∈ C then (color p).val else a.val
    refine ⟨faultFree x, by simp [StoppingRounds.stopped, faultFree], ?_, ?_⟩
    · intro q
      by_cases hq : q ∈ C
      · exact ⟨color q, carried A ⟨a, ha⟩ C hC (Finset.mem_image_of_mem color hq), by simp [x, faultFree, hq]⟩
      · exact ⟨a, ha, by simp [x, faultFree, hq]⟩
    · intro v hv
      simp [histories, faultFree, x, hv]

-- Changing an unheard process's input preserves every row at depth one.
-- The off-face assignment still disqualifies its execution as a side carrier.
private def unheard (x : Nat) : Execution 3 Nat where
  input p := if p = 2 then x else p.val
  stop p := if p = 2 then some 0 else none
  fragment _ _ _ := false

private def visible (x : Nat) (p : Fin 3) : Option (Nat × List (Option Nat)) :=
  (histories (unheard x) 1 p).map fun h => (h.1, List.ofFn h.2)

example : ∀ p, visible 0 p = visible 2 p := by decide
example : (∀ q, ∃ i ∈ ({0, 1} : Finset (Fin 3)), (unheard 0).input q = i.val) ∧
    ¬ (∀ q, ∃ i ∈ ({0, 1} : Finset (Fin 3)), (unheard 2).input q = i.val) := by decide

-- Moving the midpoint's input to 2 precludes any execution over side 01.
example : ¬ ∃ e : Execution 4 Nat,
    (∀ q, ∃ i ∈ ({0, 1} : Finset (Fin 3)), e.input q = i.val) ∧
    histories e 0 3 = some (2 : Nat) := by
  rintro ⟨e, inputs, row⟩
  obtain ⟨i, hi, eq⟩ := inputs 3
  have val := eq.symm.trans (Option.some.inj row)
  exact (by decide : ∀ j ∈ ({0, 1} : Finset (Fin 3)), j.val ≠ 2) i hi val

example {X M : Type} (P : Protocol 4 Nat X M) (safe : SetAgreementSafety P 0 2) :
    ∃ e p, (StoppingRounds.stopped e.stop).length ≤ 0 ∧ e.stop p = none ∧
      ∀ t ≤ 0, event completeNetwork P e t p = none :=
  decision_obstruction Fin.valEmbedding inputCarrier P safe

-- Positive deadline and arbitrary protocol state/message types.
example {X M U : Type} [DecidableEq U] (K : CarrierChains U 5 2 2 1 Fin.valEmbedding)
    (P : Protocol 5 Nat X M) (safe : SetAgreementSafety P 2 2) :
    ∃ e p, (StoppingRounds.stopped e.stop).length ≤ 2 ∧ e.stop p = none ∧
      ∀ t ≤ 1, event completeNetwork P e t p = none :=
  decision_obstruction Fin.valEmbedding K P safe

end SetAgreementDecisionsChecks

/- Audit every theorem owned by the module, including private lemmas. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `DistributedAlgorithms.SetAgreementDecisions do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if count == 0 then throwError "no SetAgreementDecisions theorems found"
  IO.println s!"Audited {count} SetAgreementDecisions theorem declarations."

#print axioms DistributedAlgorithms.SetAgreementDecisions.decode_state_eq
#print axioms DistributedAlgorithms.SetAgreementDecisions.decode_event_eq
#print axioms DistributedAlgorithms.SetAgreementDecisions.decode_seen_eq
#print axioms DistributedAlgorithms.SetAgreementDecisions.cutoff_prefix
#print axioms DistributedAlgorithms.SetAgreementDecisions.facet_parity
#print axioms DistributedAlgorithms.SetAgreementDecisions.sperner_parity
#print axioms DistributedAlgorithms.SetAgreementDecisions.sperner_cell
#print axioms DistributedAlgorithms.SetAgreementDecisions.decision_obstruction
