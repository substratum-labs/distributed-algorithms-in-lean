import DistributedAlgorithms.IOA.BoundedHeaderConcrete

open DistributedAlgorithms.IOA.BoundedHeader

#print axioms Step.realize_wires
#print axioms exists_saturated_prefix
#print axioms replay_receiver
#print axioms duplicating_reordering_excess
#print axioms duplicating_reordering_impossible
#print axioms duplicating_reordering_impossible_on_fair_runs

private def onePacket : Protocol Bool Nat Unit Unit Unit where
  senderStart := false
  receiverStart := 0
  submit s _ s' := s = false ∧ s' = true
  emit r _ r' := r = r' + 1
  sendForward s _ s' := s = true ∧ s' = false
  receiveForward r _ r' := r' = r + 1
  sendBack _ _ _ := False
  receiveBack _ _ _ := False
  senderLocal _ _ := False
  receiverLocal _ _ := False

private def afterSubmit : Config Bool Nat Unit Unit :=
  { onePacket.initial with sender := true, submitted := 1 }

private def afterSend : Config Bool Nat Unit Unit :=
  { afterSubmit with sender := false, forward := {()} }

/-- One physical send supports two receiver deliveries. The sender stays
frozen after the send and there is only one user submission. -/
example : Reachable onePacket { afterSend with receiver := 0, delivered := 2 } := by
  have h₁ : Step onePacket onePacket.initial (.submit ()) afterSubmit :=
    .submit _ () true ⟨rfl, rfl⟩
  have h₂ : Step onePacket afterSubmit (.sendForward ()) afterSend :=
    .sendForward _ () false ⟨rfl, rfl⟩
  have h₃ : Step onePacket afterSend (.receiveForward ()) { afterSend with receiver := 1 } :=
    .receiveForward _ () 1 (by simp [afterSend]) rfl
  have h₄ : Step onePacket { afterSend with receiver := 1 } (.emit ())
      { afterSend with delivered := 1 } := .emit _ () 0 rfl
  have h₅ : Step onePacket { afterSend with delivered := 1 } (.receiveForward ())
      { afterSend with delivered := 1, receiver := 1 } :=
    .receiveForward _ () 1 (by simp [afterSend]) rfl
  have h₆ : Step onePacket { afterSend with delivered := 1, receiver := 1 } (.emit ())
      { afterSend with receiver := 0, delivered := 2 } := .emit _ () 0 rfl
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil h₁) h₂) h₃) h₄) h₅) h₆

/-- A consuming delivery of the only packet leaves no source for a replay. -/
example : DistributedAlgorithms.IOA.DataLink.Take () [()] [] := .remove [] []
example (α : Type) (p : α) (remaining : List α) :
    ¬ DistributedAlgorithms.IOA.DataLink.Take p [] remaining :=
  fun h => List.not_mem_nil (h.mem)

/-- Before a real send, even the duplicating wire cannot fabricate a packet. -/
example (c : Config Bool Nat Unit Unit) :
    ¬ Step onePacket onePacket.initial (.receiveForward ()) c := by
  intro h
  cases h; simp [Protocol.initial] at *

private def noSubmit : Protocol Bool Nat Unit Unit Unit :=
  { onePacket with submit := fun _ _ _ => False }

private theorem noSubmit_steps {c d : Config Bool Nat Unit Unit} (h : Steps noSubmit c d) :
    d.submitted = c.submitted := by
  induction h with
  | nil => rfl
  | snoc _ action ih =>
    cases action with
    | submit m s allowed => exact False.elim allowed
    | emit | sendForward | receiveForward | sendBack | receiveBack
    | senderLocal | receiverLocal | idle => exact ih

/-- The finite alphabet alone does not force an excess output: the necessary
progress premise fails if the system accepts no input. -/
example : ¬ SingleSubmissionProgress noSubmit := by
  intro h
  obtain ⟨_, path, submitted, _⟩ := h noSubmit.initial .nil
  rw [noSubmit_steps path] at submitted
  exact Nat.ne_of_lt (Nat.lt_succ_self _) submitted


#print axioms ConcreteRun.forward_causal
#print axioms ConcreteRun.back_causal
#print axioms realize_prefix
#print axioms extendFair_fair
#print axioms lossless_finitely_duplicating_fair_extension
#print axioms lossless_bounded_header_impossible

private def losslessControl : ConcreteProtocol Unit Unit Unit Unit Unit where
  senderStart := ()
  receiverStart := ()
  submit _ _ _ := True
  submitEnabled _ _ := ⟨(), trivial⟩
  emit _ _ _ := False
  sendForward _ _ _ := True
  receiveForward _ _ _ := True
  forwardEnabled _ _ := ⟨(), trivial⟩
  sendBack _ _ _ := True
  receiveBack _ _ _ := True
  backEnabled _ _ := ⟨(), trivial⟩
  senderLocal _ _ _ := False
  receiverLocal _ _ _ := False
  endpointTask
    | .sendForward _ => 0
    | _ => 1

/-- The physical contract and the added-input witness coexist, even though
this endpoint pair never delivers to the application. -/
example : ∃ (e : ConcreteRun losslessControl) (cut n : Nat),
    e.Fair ∧ (e.state (cut + n)).submitted = 1 := by
  obtain ⟨e, cut, fair, _, _, n, submitted⟩ :=
    lossless_finitely_duplicating_fair_extension losslessControl ()
      (c := losslessControl.toProtocol.initial) .nil 1
  exact ⟨e, cut, n, fair, submitted⟩

/-- Receiving at the initial cut would require an earlier send. -/
example (e : ConcreteRun losslessControl) (occ : DistributedAlgorithms.IOA.DataLink.Occurrence Unit) :
    e.action 0 ≠ .receiveForward occ := by
  intro received
  exact (Nat.not_lt_zero _) (e.forward_causal received).1

/-- An occurrence may be copied in the finite prefix, but it cannot support
cofinally many receives in any fair concrete run. -/
example (e : ConcreteRun losslessControl) (fair : e.Fair)
    (occ : DistributedAlgorithms.IOA.DataLink.Occurrence Unit) :
    ¬ DistributedAlgorithms.IOA.DataLink.Cofinal (fun t => e.action t = .receiveForward occ) := by
  intro cofinal
  obtain ⟨bound, bounded⟩ := fair.forwardFinitelyDuplicated occ
  obtain ⟨t, later, received⟩ := cofinal (bound + 1)
  exact Nat.not_succ_le_self bound (later.trans (bounded t received))

/-- Equal packet values at different send indices occupy independent wire positions. -/
example : DistributedAlgorithms.IOA.DataLink.Take
    (⟨1, ()⟩ : DistributedAlgorithms.IOA.DataLink.Occurrence Unit)
    [⟨0, ()⟩, ⟨1, ()⟩] [⟨0, ()⟩] :=
  .remove [DistributedAlgorithms.IOA.DataLink.Occurrence.mk 0 ()] []
