import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

omit [DecidableEq Node] in
private theorem initiate_count_zero (msg : Packet) (selects : Packet → Bool)
    (ignored : selects msg = false) (ports : List Port) (q : Port) :
    (portPayloads q (ports.map fun p => (p,msg))).countP selects = 0 := by
  apply List.countP_eq_zero.mpr
  intro a member
  obtain ⟨entry, inList, payload⟩ := List.mem_filterMap.mp member
  obtain ⟨p, _, eq⟩ := List.mem_map.mp inList
  rw [← eq] at payload
  by_cases same : p = q <;> simp [same] at payload
  subst a
  simp [ignored]

/-- Servicing an Initiate in settled mode changes the fragment metadata and
forwards Initiate, without starting a probe or touching a probe message. -/
theorem settled_initiate_preserves_probe_messages
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate level core .settled) :: tail)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  let s := r.stateAt n
  have step := run.2 n _ t event
  let children := (G.incident i).filter fun e => e != p && (s (.inl i)).status e == .branch
  have raw := service_head_effect run.2 event head
  have after : (t (.inl i) : State Port) =
      {s (.inl i) with
        inbox := tail
        level := level
        core := some core
        phase := .settled
        parent := some p
        bestHop := none
        bestWeight := none
        reportsDue := (s (.inl i)).reportsDue + 0
        outbox := (s (.inl i)).outbox ++ children.map (fun e => (e,.initiate level core .settled))} := by
    have settled : Mode.settled ≠ .searching := by decide
    simp only [dispatch, receiveInitiate, ite_eq_right settled] at raw
    exact raw
  have inbox : (t (.inl i)).inbox = tail := congrArg State.inbox after
  have count (q : Port) (selects : Packet → Bool) (ignored : selects (.initiate level core .settled) = false) :
      countOn G t q selects = countOn G s q selects := by
    have outbox : (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (r.stateAt n (.inl (G.source q))).outbox).countP selects + 0 := by
      by_cases here : i = G.source q
      · rw [← here, after]
        change (portPayloads q ((s (.inl i)).outbox ++ children.map (fun e => (e,.initiate level core .settled)))).countP
          selects = _
        simp only [portPayloads, List.filterMap_append, List.countP_append]
        have zero := initiate_count_zero (.initiate level core .settled) selects ignored children q
        change (portPayloads q (s (.inl i)).outbox).countP selects +
          (portPayloads q (children.map (fun e => (e,.initiate level core .settled)))).countP selects = _
        rw [zero]
        rfl
      · rw [internal_other_node G step here, Nat.add_zero]
    simpa [ignored, s] using serviced_head_count G run event head inbox q selects 0 outbox
  have statuses (j : Node) : (t (.inl j)).status = (s (.inl j)).status := by
    by_cases here : i = j
    · subst j
      have projected := congrArg State.status after
      exact projected
    · rw [internal_other_node G step here]
  have slots (j : Node) : (t (.inl j)).testing = (s (.inl j)).testing := by
    by_cases here : i = j
    · subst j
      have projected := congrArg State.testing after
      exact projected
    · rw [internal_other_node G step here]
  intro q
  have outgoing := count q testPacket rfl
  have crossed := count (G.reverse q) testPacket rfl
  have incoming := count (G.reverse q) testReply rfl
  unfold probeMessages
  rw [statuses, statuses, outgoing, crossed, incoming, slots]
  exact before q


end DistributedAlgorithms.GHS.Protocol

