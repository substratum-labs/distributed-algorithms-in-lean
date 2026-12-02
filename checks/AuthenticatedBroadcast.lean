import DistributedAlgorithms.AuthenticatedConsensus

open DistributedAlgorithms.AuthenticatedBroadcast

private def c : Certificate 3 Bool := ⟨0, 0, true, [0, 1]⟩

example : accept 0 0 2 c = true := by decide
example : accept 0 0 3 c = false := by decide
example : accept 1 0 2 c = false := by decide
example : accept 0 1 2 c = false := by decide
example : accept 0 0 2 (⟨0, 0, true, [0, 0]⟩ : Certificate 3 Bool) = false := by decide
example : accept 0 0 2 (⟨0, 0, true, [1, 0]⟩ : Certificate 3 Bool) = false := by decide
example : (relay 2 c).signers = [0, 1, 2] := by decide

example : (phaseOut 0 0 (fun _ : Fin 3 => true) 1 0 []).map Certificate.signers = [[0]] := by decide
example : (phaseOut 0 0 (fun _ : Fin 3 => true) 2 2 [c]).map Certificate.signers = [[0, 1, 2]] := by decide
example : phaseOut 0 0 (fun _ : Fin 3 => true) 2 1 [c] = [] := by decide
example : received (fun _ => true) 0 0 3 [c] = [] := by decide
example : received (fun _ => false) 0 0 2 [c] = [] := by decide

private def adv : Nat → Fin 3 → Fin 3 → List (Certificate 3 Bool) := fun _ _ _ => []
private def cfg : Execution 3 Bool := ⟨0, 0, 1, (fun _ => true), (fun _ => true), (fun _ => true), adv⟩
example : (run cfg 1 2).values = [true] := by decide
example : (run cfg 2 2).accepted.map Certificate.signers = [[0, 1], [0, 2]] := by decide

example : remember [false] [c] = [false, true] := by decide
example : (outbox 2 [c, ⟨0, 0, false, [0, 1]⟩]).map Certificate.value = [true, false] := by decide
example : received (fun _ => true) 0 1 1 [(initial 0 0 true : Certificate 3 Bool)] = [] := by decide
example : received (fun _ => true) 0 0 2 [c, c] = [c, c] := by decide

private def lateChain : Certificate 4 Bool := ⟨0, 0, true, [0, 1]⟩
private def delayed : Execution 4 Bool :=
  ⟨0, 0, 2, (fun _ => false), (fun p => p == 2 || p == 3), (fun _ => true),
    fun k port receiver => if k == 2 && port == 1 && receiver == 2 then [lateChain] else []⟩

example : (run delayed 2 2).values = [true] := by decide
example : (run delayed 2 3).values = [] := by decide
example : (sent delayed 3 2).map Certificate.signers = [[0, 1, 2]] := by decide
example : (run delayed 3 3).values = [true] := by decide

-- All signatures exercised in the selective release before round three are faulty.
private theorem adversarial_mem {n V} (e : Execution n V) {k p q c} (m : c ∈ faultyInbox e k p q) :
    c ∈ e.adversarial k p q := by
  unfold faultyInbox at m
  split at m
  · exact m
  · contradiction

example : Authentic delayed := by
  intro k port r c m _ _ _ _ j signer pos le atIndex honest
  have actual := adversarial_mem delayed m
  simp [delayed] at actual
  obtain ⟨_,rfl⟩ := actual
  change j ≤ 2 at le
  have cases : j=1 ∨ j=2 := by omega
  rcases cases with rfl | rfl <;> simp [lateChain] at atIndex <;> subst signer <;> contradiction
example : HonestOutputsVerify delayed := by intro _ _ _ _; rfl

-- An honest party's genuine signature verifies in another instance. Local instance
-- checking excludes it here, while authenticity still permits receiving those bytes.
private def foreign : Certificate 3 Bool := ⟨9,1,false,[1]⟩
private def replay : Execution 3 Bool :=
  { cfg with
    good := fun p => p != 0
    adversarial := fun _ _ _ => [foreign] }
example : Authentic replay := by
  intro k port r c m _ _ session
  obtain rfl := List.mem_singleton.mp (adversarial_mem replay m)
  contradiction
example : (run replay 1 1).accepted = [] := by decide

-- A forged, in-instance claim that the honest origin signed a different value
-- would satisfy the shape check but contradict exact-prefix authenticity.
private def forged : Certificate 3 Bool := ⟨0,1,false,[1]⟩
private def forgery : Execution 3 Bool :=
  { replay with origin := 1, adversarial := fun _ _ _ => [forged] }
example : ¬ Authentic forgery := by
  intro auth
  obtain ⟨t,ht,issued⟩ := auth 1 0 2 forged (by decide) (by decide) (by decide)
    rfl rfl 1 1 (by decide) (by decide) (by decide) (by decide)
  have cases : t=0 ∨ t=1 := by omega
  rcases cases with rfl | rfl <;> exact absurd issued (by decide)

-- Two good relays remember both values of an equivocating origin.
private def equivocates : Execution 3 Bool :=
  { replay with adversarial := fun k p q =>
      if k=1 ∧ p=0 then [initial 0 0 (q==1)] else [] }
example : (run equivocates 1 1).values = [true] ∧ (run equivocates 1 2).values = [false] := by decide
example : decision equivocates false 1 = false ∧ decision equivocates false 2 = false := by decide

#print axioms catch_up
#print axioms sets_agree
#print axioms honest_origin
#print axioms decision_agrees
#print axioms termination
#print axioms DistributedAlgorithms.AuthenticatedConsensus.observations_agree
#print axioms DistributedAlgorithms.AuthenticatedConsensus.honest_unanimity

private def tie : DistributedAlgorithms.AuthenticatedConsensus.Configuration 2 Bool :=
  ⟨1,1,fun _ => true,fun i => i == 1,fun _ _ => true,
    fun o k _ _ => if o=0 ∧ k=1 then [initial 1 o false] else []⟩

-- Even though the only honest input is true, a two-way split at n=2f chooses fallback.
example : DistributedAlgorithms.AuthenticatedConsensus.observations tie false 1 0 = false ∧
    DistributedAlgorithms.AuthenticatedConsensus.observations tie false 1 1 = true ∧
    DistributedAlgorithms.AuthenticatedConsensus.decision tie false 1 = false := by decide

private def singleton : DistributedAlgorithms.AuthenticatedConsensus.Configuration 1 (Option Nat) :=
  ⟨3,0,fun _ => none,fun _ => true,fun _ _ => true,fun _ _ _ _ => []⟩
example : observe (DistributedAlgorithms.AuthenticatedConsensus.instanceFor singleton 0) (some 8) 0 0 = none ∧
    observe (DistributedAlgorithms.AuthenticatedConsensus.instanceFor singleton 0) (some 8) 1 0 = some none ∧
    DistributedAlgorithms.AuthenticatedConsensus.decision singleton (some 8) 0 = none := by decide

-- Reordering a signed history preserves the value but changes the honest prefix.
private def reordered : Certificate 4 Bool := ⟨0,0,true,[0,2,1]⟩
private def splice : Execution 4 Bool :=
  { delayed with adversarial := fun k p q =>
      if k=3 ∧ p=1 ∧ q=3 then [reordered] else delayed.adversarial k p q }
example : accept 0 0 3 reordered = true := by decide
example : ¬ Authentic splice := by
  intro auth
  obtain ⟨t,ht,issued⟩ := auth 3 1 3 reordered (by decide) (by decide) (by decide)
    rfl rfl 2 2 (by decide) (by decide) (by decide) (by decide)
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact absurd issued (by decide)

#print axioms DistributedAlgorithms.AuthenticatedConsensus.termination
