import DistributedAlgorithms.IOA.VolatileCrashReplay

open DistributedAlgorithms.IOA.VolatileCrashReplay

private def P : Protocol (fun _ => Unit) Nat Nat where
  awakeStart _ := ()
  step side _ a _ := a.Allowed side
  allowed := id
  submitEnabled _ _ := ⟨(), rfl⟩
  receiveEnabled _ _ _ := ⟨(), trivial⟩
  endpointTask _ _ := 0

private def queued : Config (fun _ => Unit) Nat :=
  ⟨fun _ => (), fun | false => [7, 7, 9] | true => [4, 5]⟩

-- A sender restart erases only its outgoing queue. The receiver's two
-- pending return packets are still available for sender replay.
example : ∃ d, Step P queued (.reset false) d ∧ d.wire false = [] ∧ d.wire true = [4, 5] :=
  ⟨_, Step.reset queued false, by simp [updateWire], by simp [updateWire, queued]⟩

-- A finite FIFO loss can retain the second occurrence and the later packet.
example : ∃ d, Step P queued (.lose false [7, 9]) d ∧
    d.wire false = [7, 9] ∧ d.wire true = [4, 5] :=
  ⟨_, Step.lose queued false [7, 9] (by decide),
    by simp [updateWire], by simp [updateWire, queued]⟩

-- No receive can skip the surviving head or reverse the output order.
example (d : Config (fun _ => Unit) Nat) :
    ¬ Step P queued (.local true (.receive 9)) d := by
  intro step
  cases step
  simp_all [queued]

-- After deleting one of the equal values, the other has its own receive.
example :
    let c : Config (fun _ => Unit) Nat := ⟨fun _ => (), fun | false => [7, 9] | true => [4, 5]⟩
    ∃ d, Step P c (.local true (.receive 7)) d ∧
      d.wire false = [9] ∧ d.wire true = [4, 5] := by
  intro c
  exact ⟨_, Step.receive c true 7 () [9] rfl trivial, by simp [updateWire],
    by simp [updateWire, c]⟩

-- Receiver recovery also cancels a preceding sender submission's
-- progress premise. It has no bearing on the count safety obligation.
example : ¬ ∀ side, (Event.reset side : Event Nat Nat) ∉ [Event.reset true] := by
  intro noReset
  exact noReset true (by simp)

#print axioms Step
#print axioms fair_suffix
#print axioms Run.eventually_receive
#print axioms Run.eventually_receive_queue
#print axioms Run.eventually_receive_send
#print axioms Reference.wire_accounting
#print axioms LocalPath.recover_replay
#print axioms Reference.reachable_tape
#print axioms Reference.replay_sender
#print axioms no_weak_service
