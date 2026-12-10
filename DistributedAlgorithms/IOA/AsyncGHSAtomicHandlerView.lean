import DistributedAlgorithms.IOA.AsyncGHSTrafficView

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- The process keeps its delivered queue. The channel view counts
the part of a handler's output that still waits in the sender's
outbox as already appended, in the same order. -/
def atomicHandlerWire (G : Links Node Port) (s : Config Node Port) (p : Port) : List Packet :=
  wirePackets s p ++ portPayloads p (s (.inl (G.source p))).outbox

omit [DecidableEq Node] [DecidableEq Port] in
def atomicHandlerLocal (s : Config Node Port) (i : Node) : State Port :=
  {s (.inl i) with outbox := []}

/-- A physical send moves a packet across the boundary erased by the
atomic handler view. It leaves the viewed local and wire states equal. -/
theorem physical_send_stutters_in_atomic_handler_view
    {s t : Config Node Port} {e : Port} {packet : Packet}
    (step : (network G).step s (.send e packet) t) :
    (∀ i, atomicHandlerLocal t i = atomicHandlerLocal s i) ∧
      ∀ p, atomicHandlerWire G t p = atomicHandlerWire G s p := by
  have keepsLocal (i : Node) : atomicHandlerLocal t i = atomicHandlerLocal s i := by
    have part : Participates (process G i) (s (.inl i)) (.send e packet) (t (.inl i)) :=
      step.2 (.inl i)
    by_cases here : G.source e = i
    · have send : localStep G i (s (.inl i)) (.send e packet) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here] using part
      obtain ⟨_,_,_,_,post⟩ := send
      simp only [atomicHandlerLocal,post]
    · have same : (t (.inl i) : State Port) = s (.inl i) := by
        simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here] at part
        exact part
      simp only [atomicHandlerLocal,same]
  refine ⟨keepsLocal,fun p => ?_⟩
  have inbox := congrArg State.inbox (keepsLocal (G.target p))
  change (t (.inl (G.target p))).inbox = (s (.inl (G.target p))).inbox at inbox
  have same := send_preserves_pending G step p
  simp only [pendingOn,inbox,List.append_assoc] at same
  exact List.append_cancel_left same

/-- A physical receipt still takes the head of the atomic channel.
Only the destination's delivered inbox changes in the local view. -/
theorem physical_receive_matches_atomic_handler_view
    {s t : Config Node Port} {e : Port} {packet : Packet}
    (step : (network G).step s (.receive e packet) t) :
    (∀ i, atomicHandlerLocal t i = if G.target e = i then
        {atomicHandlerLocal s i with inbox := (atomicHandlerLocal s i).inbox ++ [(G.reverse e,packet)]}
        else atomicHandlerLocal s i) ∧
      ∀ p, atomicHandlerWire G s p =
        if e = p then packet :: atomicHandlerWire G t p else atomicHandlerWire G t p := by
  let dest := G.target e
  have target : (t (.inl dest) : State Port) =
      {s (.inl dest) with inbox := (s (.inl dest)).inbox ++ [(G.reverse e,packet)]} := by
    have part : Participates (process G dest) (s (.inl dest)) (.receive e packet) (t (.inl dest)) :=
      step.2 (.inl dest)
    have receive : localStep G dest (s (.inl dest)) (.receive e packet) (t (.inl dest)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,dest] using part
    exact receive.2
  have other (i : Node) (off : G.target e ≠ i) : (t (.inl i) : State Port) = s (.inl i) := by
    have part : Participates (process G i) (s (.inl i)) (.receive e packet) (t (.inl i)) :=
      step.2 (.inl i)
    simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,off] at part
    exact part
  have outbox (i : Node) : (t (.inl i)).outbox = (s (.inl i)).outbox := by
    by_cases here : G.target e = i
    · subst i
      rw [target]
    · exact congrArg State.outbox (other i here)
  constructor
  · intro i
    by_cases here : G.target e = i
    · subst i
      rw [ite_eq_left rfl,atomicHandlerLocal,target]
      rfl
    · rw [ite_eq_right here,atomicHandlerLocal,other i here]; rfl
  · intro p
    unfold atomicHandlerWire
    rw [outbox,receive_wire G step]
    split <;> rfl

/-- The concrete empty-outbox guard makes a handling step atomic in
this view. All of the handler's outputs are appended at once to their
respective ordered channels. -/
theorem internal_matches_atomic_handler_view
    {s t : Config Node Port} {i : Node}
    (step : (network G).step s (.internal i ()) t) :
    let handled := handle (G.incident i) G.weight (atomicHandlerLocal s i)
    atomicHandlerLocal t i = {handled with outbox := []} ∧
      (∀ j, j ≠ i → atomicHandlerLocal t j = atomicHandlerLocal s j) ∧
      (∀ p, atomicHandlerWire G t p = atomicHandlerWire G s p ++
        if G.source p = i then portPayloads p handled.outbox else []) := by
  have sourcePart : Participates (process G i) (s (.inl i)) (.internal i ()) (t (.inl i)) :=
    step.2 (.inl i)
  have source : localStep G i (s (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using sourcePart
  have empty := source.2.2.2.2.1
  have sameIn : (s (.inl i) : State Port) = atomicHandlerLocal s i := by
    unfold atomicHandlerLocal
    rw [← empty]
    cases (s (.inl i) : State Port)
    rfl
  let handled := handle (G.incident i) G.weight (atomicHandlerLocal s i)
  have result : (t (.inl i) : State Port) = handled := by
    exact source.2.2.2.2.2.trans (congrArg (handle (G.incident i) G.weight) sameIn)
  have other (j : Node) (different : j ≠ i) : (t (.inl j) : State Port) = s (.inl j) := by
    have part : Participates (process G j) (s (.inl j)) (.internal i ()) (t (.inl j)) :=
      step.2 (.inl j)
    simp [Participates,process,PointToPoint.role,PointToPoint.control,
      PointToPoint.listener,Ne.symm different] at part
    exact part
  refine ⟨?_,fun j different => by simp only [atomicHandlerLocal,other j different],?_⟩
  · change atomicHandlerLocal t i = {handled with outbox := []}
    rw [atomicHandlerLocal,result]
  intro p
  have wire : wirePackets t p = wirePackets s p := by
    have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
        (s (.inr p)) (.internal i ()) (t (.inr p)) := step.2 (.inr p)
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
  unfold atomicHandlerWire
  rw [wire]
  split
  · rename_i atSender
    rw [atSender,result,empty]
    simp [portPayloads,handled]
  · rename_i otherSender
    rw [other _ otherSender,List.append_nil]


end DistributedAlgorithms.GHS.Protocol

