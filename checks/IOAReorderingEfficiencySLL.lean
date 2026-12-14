import DistributedAlgorithms.IOA.ReorderingEfficiencySLL

open DistributedAlgorithms.IOA
open ReorderingEfficiency
open BoundedHeader (ConcreteProtocol)

#print axioms LabelledRunFrom.isFair_retain
#print axioms EndpointWeakFair.cofinal_of_eventually_enabled
#print axioms SLLFair.forwardSLL
#print axioms SLLFair.backSLL
#print axioms continueAfterLoss
#print axioms sllFairService
#print axioms textbook_no_uniform_recovery_on_sll_runs
#print axioms Path.pasteSLL
#print axioms textbook_no_uniform_recovery_from_initial_on_sll_runs

private def endpoint (active : Bool) : ConcreteProtocol Unit Unit Unit Bool Bool where
  senderStart := ()
  receiverStart := ()
  submit _ _ _ := True
  submitEnabled _ _ := ⟨(), trivial⟩
  emit _ _ _ := False
  sendForward _ _ _ := True
  receiveForward _ _ _ := True
  forwardEnabled _ _ := ⟨(), trivial⟩
  sendBack _ _ _ := False
  receiveBack _ _ _ := True
  backEnabled _ _ := ⟨(), trivial⟩
  senderLocal _ k _ := active = true ∧ k = 37
  receiverLocal _ _ _ := False
  endpointTask
    | .senderLocal k => k
    | _ => 0

private def cut : Config Unit Unit Bool Bool :=
  { initial (endpoint false).toProtocol with forward := fun _ => 1, back := fun _ => 1 }

private def idle (active : Bool) : LabelledRunFrom (endpoint active) cut where
  state _ := cut
  event _ := .idle
  start := rfl
  step _ := .idle cut

-- Finite loss can leave a copy pending forever on either wire.
example : ForwardSLL (endpoint false) (idle false) ∧ BackSLL (endpoint false) (idle false) := by
  constructor <;> intro p sent <;> obtain ⟨t, _, ht⟩ := sent 0 <;> cases ht

-- Application input and idling cannot substitute for a continuously enabled local task.
example : ¬ (idle true).IsFair := by
  intro fair
  obtain ⟨t, _, hdis | hact⟩ := fair.1 37 0
  · exact hdis ⟨.senderLocal 37, cut, rfl, .senderLocal cut 37 () ⟨rfl, rfl⟩⟩
  · cases hact

private def saturated (n : Nat) : Config Unit Unit Bool Bool :=
  { initial (endpoint false).toProtocol with forward := fun p => if p then n else 0 }

private def starved : LabelledRunFrom (endpoint false) (saturated 0) where
  state := saturated
  event _ := .sendForward true
  start := rfl
  step n := by
    have h := LabelledStep.sendForward (P := endpoint false) (saturated n) true () trivial
    have update : Function.update (saturated n).forward true
        ((saturated n).forward true + 1) = (saturated (n + 1)).forward := by
      funext p
      cases p <;> simp [Function.update, saturated]
    have next : { saturated n with
      sender := (), forward := Function.update (saturated n).forward true
        ((saturated n).forward true + 1) } = saturated (n + 1) := by
      rw [update]
      rfl
    exact next ▸ h

-- Repeated sends of one value rule out a suffix with no receptions of that value.
example : ¬ ForwardSLL (endpoint false) starved := by
  intro sll
  obtain ⟨t, _, he⟩ := sll true (fun n => ⟨n, le_rfl, rfl⟩) 0
  cases he

example : ∃ r : RunFrom (endpoint true).toProtocol cut.withoutForward,
    SLLFair (endpoint true) (r.retain (endpoint true).toProtocol cut.forward) ∧
    ∀ t, (r.state t).submitted = cut.submitted :=
  continueAfterLoss (endpoint true) cut

-- The fresh projection cannot use a packet pending on the forward wire at the cut.
example : ¬ ∃ d, LabelledStep (endpoint false) cut.withoutForward (.receiveForward false) d := by
  rintro ⟨d, step⟩
  cases step with
  | receiveForward _ _ positive _ => exact (Nat.lt_irrefl 0) positive

-- The return wire can still consume one of its old packets.
example : ∃ d, LabelledStep (endpoint false) cut.withoutForward (.receiveBack false) d :=
  ⟨_, .receiveBack _ false () (by decide) trivial⟩
