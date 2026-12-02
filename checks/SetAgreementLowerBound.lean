import DistributedAlgorithms.SetAgreementLowerBound
import Lean

namespace SetAgreementLowerBoundChecks

open DistributedAlgorithms
open SetAgreementLowerBound
open SetAgreementRounds (SetAgreementSafety completeNetwork Output faultFree)
open SetAgreementDecisions (histories)
open GraphStopping (Protocol Execution event)
open StoppingRounds (stopped)

#check incidence_of_parity
#check palette_face_chains
#check histories_append_prefix
#check timedHistory
#check realize_path
#check carrier_chains
#check round_lower_bound

-- The theorem quantifies over arbitrary input, local state and message
-- universes. In particular it needs no instance arguments on the value type.
universe u v w
example {n f k : Nat} {V : Type u} {X : Type v} {M : Type w}
    (labels : Fin (k+1) ↪ V) (hk : 0 < k) (room : f+k+1 ≤ n)
    (P : Protocol n V X M) (safe : SetAgreementSafety P f k) :
    ∃ (e : Execution n V) (p : Fin n), (stopped e.stop).length ≤ f ∧ e.stop p = none ∧
      ∀ t ≤ f/k, event completeNetwork P e t p = none :=
  round_lower_bound labels hk room P safe

-- The three labels are 0, 1 and 2 in the infinite input type Nat.
example {X M : Type*} (P : Protocol 5 Nat X M) (safe : SetAgreementSafety P 2 2) :
    ∃ (e : Execution 5 Nat) (p : Fin 5), (stopped e.stop).length ≤ 2 ∧ e.stop p = none ∧
      ∀ t ≤ 1, event completeNetwork P e t p = none :=
  round_lower_bound Fin.valEmbedding (by decide) (by decide) P safe

example {X M : Type*} (P : Protocol 4 Nat X M) (safe : SetAgreementSafety P 1 2) :
    ∃ (e : Execution 4 Nat) (p : Fin 4), (stopped e.stop).length ≤ 1 ∧ e.stop p = none ∧
      ∀ t ≤ 0, event completeNetwork P e t p = none :=
  round_lower_bound Fin.valEmbedding (by decide) (by decide) P safe

-- Subdivide an edge at 2. The two odd endpoint chains share vertices 3 and 4.
-- The midpoint needs a correction on the right and the shared vertices on the left.
private def edgeBoundary : Multiset (Finset (Fin 5)) :=
  SetAgreementDecisions.boundary {{0, 2}, {2, 1}}
private def endpointSum : Multiset (Finset (Fin 5)) :=
  ({{0}, {3}, {4}} : Finset (Finset (Fin 5))).val + ({{1}, {3}, {4}} : Finset (Finset (Fin 5))).val

example : ∃ L R, edgeBoundary + (L + L) = endpointSum + (R + R) :=
  incidence_of_parity _ _ (by decide)

example (L R : Multiset (Finset (Fin 5)))
    (eq : edgeBoundary + (L + L) = endpointSum + (R + R)) : L ≠ 0 ∧ R ≠ 0 := by
  have atThree := congrArg (Multiset.count {3}) eq
  have atTwo := congrArg (Multiset.count {2}) eq
  simp only [Multiset.count_add] at atThree atTwo
  have l₃ : edgeBoundary.count {3} = 0 := by decide
  have r₃ : endpointSum.count {3} = 2 := by decide
  have l₂ : edgeBoundary.count {2} = 2 := by decide
  have r₂ : endpointSum.count {2} = 0 := by decide
  constructor <;> rintro rfl <;> simp_all

-- The first row disappears at round zero. Its last send reaches 1 and misses 2.
private def first : Output 3 Nat := fun p =>
  if p = 0 then none else some (p.val, fun u => if u = 0 ∧ p = 2 then none else some u.val)

private def run := appendOutcome (faultFree (n := 3) Fin.val) 0 first

example : run.stop 0 = some 0 ∧ run.stop 1 = none ∧ run.stop 2 = none ∧
    histories run 1 = first := by
  change _ ∧ _ ∧ _ ∧ SetAgreementRounds.step (fun p => some (run.input p)) run.stop run.fragment 0 = first
  decide

-- Each of these two observations occurs in isolation. A surviving first-round
-- sender cannot simultaneously be absent from a surviving receiver's inbox.
private def fromZero (e : Execution 3 Nat) :=
  (histories e 1 2).bind fun row => row.2 0

example : (histories (faultFree (n := 3) Fin.val) 1 0).isSome ∧
    (histories run 1 2).isSome ∧ fromZero run = none := by decide

example : ¬ ∃ e : Execution 3 Nat, (histories e 1 0).isSome ∧
    (histories e 1 2).isSome ∧ fromZero e = none := by
  rintro ⟨e, zero, two, missing⟩
  have sender := (SetAgreementDecisions.histories_domain e 1 0).symm.trans zero
  have receiver := (SetAgreementDecisions.histories_domain e 1 2).symm.trans two
  have sends := SparseStopping.emitted_of_survives e.stop e.fragment 0 0 2 sender (by decide)
  simp only [fromZero, histories, SetAgreementRounds.step, receiver, ite_true] at missing
  change SetAgreementRounds.received (fun q => some (e.input q)) e.stop e.fragment 0 2 0 = none at missing
  simp [SetAgreementRounds.received, sends] at missing

-- Even with every later fragment bit set the first loss is permanent.
private def laterBits : Execution 3 Nat :=
  { run with fragment := fun t u p => if t = 0 then run.fragment 0 u p else true }

example : (histories laterBits 2 1).bind (fun row => row.2 0) = none ∧
    (histories laterBits 3 2).bind (fun row => row.2 0) = none ∧
    histories laterBits 3 0 = none := by decide

-- The single-round certificate's canonical schedule uses boundary one for this
-- transition. Using it at zero retains process 0 and produces a different row.
private def wrongClock : Execution 3 Nat :=
  { run with stop := SetAgreementRounds.roundSchedule (fun p => some p.val) (fun p => (first p).isSome) }

example : (histories wrongClock 1 0).isSome ∧ histories run 1 0 = none := by decide

end SetAgreementLowerBoundChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in [`DistributedAlgorithms.SetAgreementPaletteChains, `DistributedAlgorithms.SetAgreementPathReplay,
      `DistributedAlgorithms.SetAgreementLowerBound] do
    let mut count := 0
    for (name, info) in env.constants.toList do
      unless info matches .thmInfo _ do continue
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      count := count + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
    if count == 0 then throwError "no theorems found in {mod}"
    IO.println s!"Audited {count} theorem declarations in {mod}."

#print axioms DistributedAlgorithms.SetAgreementLowerBound.incidence_of_parity
#print axioms DistributedAlgorithms.SetAgreementLowerBound.palette_face_chains
#print axioms DistributedAlgorithms.SetAgreementLowerBound.histories_append_prefix
#print axioms DistributedAlgorithms.SetAgreementLowerBound.realize_path
#print axioms DistributedAlgorithms.SetAgreementLowerBound.carrier_chains
#print axioms DistributedAlgorithms.SetAgreementLowerBound.round_lower_bound
