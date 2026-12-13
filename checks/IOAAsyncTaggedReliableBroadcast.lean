import DistributedAlgorithms.IOA.AsyncTaggedReliableBroadcast

open DistributedAlgorithms.IOA.TaggedReliableBroadcast

#print axioms Step.project_port
#print axioms Run.broadcast_unique
#print axioms Run.deliver_provenance
#print axioms Run.deliver_unique
#print axioms Run.eventually_receive
#print axioms Run.deliver_of_correct_origin
#print axioms Run.deliver_of_delivery
#print axioms Run.reliable_broadcast

private abbrev Wire := State 2 Bool
private abbrev Msg := Packet 2 Bool
private def packet : Msg := ((0, 0), true)
private def port : Port 2 := (0, 1)

private def empty : Wire := State.empty

private def issued : Wire :=
  { empty with
    next := Function.update empty.next 0 1
    known := Function.update empty.known 0
      (Function.update (empty.known 0) (0, 0) (some true)) }

private def partialRelay : Wire :=
  { issued with
    forwarded := Function.update issued.forwarded port (insert packet (issued.forwarded port))
    queue := Function.update issued.queue port (issued.queue port ++ [packet]) }

private def stopped : Wire :=
  { partialRelay with crashed := insert 0 partialRelay.crashed }

example : Step empty (.broadcast 0 packet) issued :=
  Step.broadcast 0 true (by simp [empty, State.empty])

example : Step issued (.send port packet) partialRelay :=
  Step.send port packet (by simp [issued, port, empty, State.empty])
    (by simp [issued, packet, empty, State.empty, port])
    (by simp [issued, empty, State.empty])

example : Step partialRelay (.crash 0) stopped :=
  Step.crash 0 (by simp [partialRelay, issued, empty, State.empty])

/-- Sending to one port cannot authorize delivery while another is missing. -/
example (next : Wire) : ¬ Step partialRelay (.deliver 0 packet) next := by
  intro hs
  cases hs with
  | deliver _ _ _ _ _ complete =>
    have self := complete 0
    simp [partialRelay, issued, empty, State.empty, port, Function.update] at self

/-- A crash between separate sends keeps the previously enqueued packet. -/
example : stopped.queue port = [packet] ∧ stopped.queue (0, 0) = [] := by
  simp [stopped, partialRelay, issued, empty, State.empty, port, Function.update]

/-- The sender cannot complete the omitted send after crashing. -/
example (next : Wire) : ¬ Step stopped (.send (0, 0) packet) next := by
  intro hs
  cases hs with
  | send _ _ live _ _ =>
    simp [stopped] at live

/-- The already sent packet still arrives, despite the sender's crash. -/
example : ∃ next, Step stopped (.receive port packet) next :=
  ⟨_, Step.receive port packet [] (by simp [stopped, partialRelay, issued, empty, State.empty, port])
    (by simp [stopped, partialRelay, issued, empty, State.empty])⟩

/-- Two broadcasts of identical payloads by one origin have distinct tags. -/
example : ∃ next, Step issued (.broadcast 0 ((0, 1), true)) next :=
  ⟨_, Step.broadcast 0 true (by simp [issued, empty, State.empty])⟩
