import DistributedAlgorithms.IOA.FivePacketSafety
import DistributedAlgorithms.IOA.FivePacketProgress

open DistributedAlgorithms.IOA.DataLink
open DistributedAlgorithms.IOA.DataLink.FivePacketHandshake

#print axioms Run.five_packet_service
#print axioms Run.deliveryOrigin_of_head
#print axioms Run.deliveryOrigin_ordered
#print axioms Run.post_recovery_submit_delivers
#print axioms Run.need_not_parked
#print axioms Run.data_not_parked
#print axioms Run.dislodge_data
#print axioms Run.cleanup_uid_lt
#print axioms Run.ack_uid_lt
#print axioms Run.ordered_delivery
#print axioms Run.pending_origin
#print axioms Run.receiverRank_mono
#print axioms Run.deliver_ready
#print axioms Run.accept_parked
#print axioms Run.need_parked
#print axioms Run.up_after_last_recovery
#print axioms Run.data_parked
#print axioms Run.foreign_need_drained
#print axioms Run.cleanup_served
#print axioms Run.dislodge_accept
#print axioms Run.no_crashes_after_last_recovery

private def initial : State Nat := State.initial
private def submitted : State Nat := {initial with pending := [⟨0, 7⟩]}
private def requested : State Nat := {submitted with sender := .need 0, senderUID := 1}
private def proposed : State Nat := requested.onForward (.need 0)
private def sending : State Nat := proposed.onBackward (.accept 0 0)
private def ready : State Nat := sending.onForward (.data 0 7)
private def delivered : State Nat := {ready with receiver := .ack 0}
private def acknowledged : State Nat := delivered.onBackward (.ack 0)
private def cleaned : State Nat := acknowledged.onForward (.cleanup 0)

example : Step 0 initial (.submit 7) submitted := Step.submit 7
example : Step 1 submitted .choose requested := Step.choose rfl (by decide)
example : Step 2 requested (.sendForward (.need 0)) requested := Step.sendNeed 0 rfl
example : Step 3 requested (.receiveForward ⟨2, .need 0⟩) proposed := Step.receiveForward _
example : Step 4 proposed (.sendBackward (.accept 0 0)) proposed := Step.sendAccept 0 0 rfl
example : Step 5 proposed (.receiveBackward ⟨4, .accept 0 0⟩) sending := Step.receiveBackward _
example : Step 6 sending (.sendForward (.data 0 7)) sending := Step.sendData 0 ⟨0, 7⟩ rfl rfl
example : Step 7 sending (.receiveForward ⟨6, .data 0 7⟩) ready := Step.receiveForward _
example : Step 8 ready (.deliver 7) delivered := Step.deliver 0 7 rfl
example : Step 9 delivered (.sendBackward (.ack 0)) delivered :=
  Step.sendAck 0 (by decide) (Or.inl rfl)
example : Step 10 delivered (.receiveBackward ⟨9, .ack 0⟩) acknowledged := Step.receiveBackward _
example : Step 11 acknowledged (.sendForward (.cleanup 0)) {acknowledged with cleanups := []} :=
  Step.sendCleanup 0 (by decide) rfl
example : Step 12 {acknowledged with cleanups := []} (.receiveForward ⟨11, .cleanup 0⟩)
    {cleaned with cleanups := []} := Step.receiveForward _

private def receiverDown : State Nat := {ready with receiver := .crashed}
private def receiverRestarted : State Nat := {receiverDown with receiver := .idle, oldAcks := []}

example : Step 8 ready .crashReceiver receiverDown := Step.crashReceiver
example : Step 9 receiverDown .recoverReceiver receiverRestarted := Step.recoverReceiver rfl
example : receiverRestarted.receiverUID = 1 := rfl
example : (receiverRestarted.onNeed 0).receiver = .accept 1 0 := rfl
example : ((receiverRestarted.onNeed 0).onData 0 7).receiver ≠ .ready 0 7 := by decide
example : ((receiverRestarted.onNeed 0).onData 0 7).oldAcks = [0] := rfl

private def senderDown : State Nat := {sending with sender := .crashed}
private def senderRestarted : State Nat :=
  {senderDown with sender := .idle, pending := [], cleanups := []}

example : Step 6 sending .crashSender senderDown := Step.crashSender
example : Step 7 senderDown .recoverSender senderRestarted := Step.recoverSender rfl
example : senderRestarted.senderUID = 1 := rfl
example : ({senderRestarted with sender := .need 1} |>.onAccept 0 0).sender = .need 1 := rfl
example : ({senderRestarted with sender := .need 1} |>.onAccept 0 0).cleanups = [0] := rfl

example (r : Run Nat) (t : Nat) (p : Forward Nat) :
    r.action t ≠ .receiveForward ⟨t, p⟩ := by
  intro action
  exact Nat.lt_irrefl t (r.forwardCause _ _ action).1


-- A duplicate data packet cannot queue an ACK before the pending delivery.
example : ready.onForward (.data 0 7) = ready := rfl

example (next : State Nat) :
    ¬ Step 8 ready (.sendBackward (.ack 0)) next := by
  intro step
  cases step with
  | sendAck _ _ enabled =>
    change (Receiver.ready 0 7 : Receiver Nat) = .ack 0 ∨
      ([] : List Nat).head? = some 0 at enabled
    simp at enabled

-- Cleanup is ignored while application delivery is still pending.
example : ready.onForward (.cleanup 0) = ready := rfl
