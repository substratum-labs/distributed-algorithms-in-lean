import DistributedAlgorithms.IOA.AsyncGHSProbeFailureBoundary
import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchNeighbors

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A Connect served on a Rejected port would complete there. The preceding
Branch forest and completed-Initiate prefix exclude a first completion on a
Rejected port; an already completed port must be marked Branch. -/
theorem connect_service_port_unrejected
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p l tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .connect l) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    (r.stateAt n (.inl i)).status p ≠ .rejected := by
  classical
  intro rejected
  have mem : (p, Packet.connect l) ∈ (r.stateAt n (.inl i)).inbox :=
    head ▸ List.mem_cons_self ..
  have owner : W.source p = i := (inbox_connect_has_remote_branch run n mem).1
  subst i
  have awake : (r.stateAt n (.inl (W.source p))).phase ≠ .asleep := by
    intro sleeps
    have basic := (sleeping_quiet_at run n (W.source p) sleeps).2.2 p
    simp [basic] at rejected
  have completes : JoinCompletedAt W.toLinks r (W.reverse p) n := by
    have service : ConnectCompletedAt W.toLinks r (W.source p) p l n :=
      ⟨t, tail, event, head, Or.inr (by simp [wake, awake, rejected])⟩
    refine ⟨l, ?_⟩
    simpa only [W.toLinks.target_reverse, W.toLinks.reverse_reverse] using service
  by_cases edge : (CompletedJoinGraph W r n).Adj (W.source p) (W.target p)
  · have branch := (completed_link_marks_both_ends run distinct onePort edge forest linked).1
    change (r.stateAt n (.inl (W.source p))).status p = .branch at branch
    rw [rejected] at branch
    cases branch
  · have fresh : ¬ (CompletedJoinGraph W r n).Adj
        (W.source (W.reverse p)) (W.target (W.reverse p)) := by
      simpa only [W.source_reverse, W.target_reverse, SimpleGraph.adj_comm] using edge
    have safe := (first_completed_edge_cannot_have_prior_rejection W run distinct
      le_rfl completes fresh forest linked).2
    apply safe
    rw [W.target_reverse, W.reverse_reverse]
    exact rejected

/-- A Connect service preserves the old slot and all three message counts.
The only possible port changes are wake's selection from a Basic state
and strict absorption on the unrejected service port. -/
theorem connect_service_preserves_probe_count
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p l tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .connect l) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (before : ProbeMessageInvariant W.toLinks (r.stateAt n)) :
    ProbeMessageInvariant W.toLinks t := by
  let G := W.toLinks
  let s := r.stateAt n
  let popped : State Port := {s (.inl i) with inbox := tail}
  let awake := wake (G.incident i) G.weight popped
  have safe := connect_service_port_unrejected run distinct onePort event head forest linked
  have woken : awake.testing = (s (.inl i)).testing ∧ awake.inbox = tail ∧
      (∀ q, awake.status q = .rejected ↔ (s (.inl i)).status q = .rejected) ∧
      (awake.outbox = (s (.inl i)).outbox ∨ ∃ e, awake.outbox = (s (.inl i)).outbox ++ [(e, .connect 0)]) := by
    by_cases sleeping : (s (.inl i)).phase = .asleep
    · have basic (q : Port) : (s (.inl i)).status q = .basic :=
        (sleeping_quiet_at run n i sleeping).2.2 q
      unfold awake wake
      rw [ite_eq_left sleeping]
      cases chosen : least G.weight (G.incident i) with
      | none => exact ⟨rfl, rfl, fun _ => Iff.rfl, Or.inl rfl⟩
      | some e =>
        refine ⟨rfl, rfl, ?_, Or.inr ⟨e, rfl⟩⟩
        intro q
        by_cases same : q = e <;> simp [emit, select, same, popped, basic]
    · exact (show awake = popped by exact ite_eq_right sleeping).symm ▸
        ⟨rfl, rfl, fun _ => Iff.rfl, Or.inl rfl⟩
  have awakeSafe : awake.status p ≠ .rejected := fun bad => safe ((woken.2.2.1 p).mp bad)
  have effect : (t (.inl i)) = receiveConnect (G.incident i) G.weight popped p l :=
    service_head_effect run.2 event head
  have localView : (t (.inl i)).testing = awake.testing ∧
      ((t (.inl i)).inbox = tail ∨ (t (.inl i)).inbox = tail ++ [(p, .connect l)]) ∧
      (∀ q, (t (.inl i)).status q = .rejected ↔ awake.status q = .rejected) ∧
      ((t (.inl i)).outbox = awake.outbox ∨ ∃ e level core mode,
        (t (.inl i)).outbox = awake.outbox ++ [(e, .initiate level core mode)]) := by
    have selected (q : Port) : (select awake p).status q = .rejected ↔ awake.status q = .rejected := by
      by_cases same : q = p
      · subst q
        simp [select, awakeSafe]
      · simp [select, same]
    rw [effect]
    unfold receiveConnect
    dsimp only
    split
    · split
      · exact ⟨rfl, Or.inl woken.2.1, selected, Or.inl rfl⟩
      · split
        · exact ⟨rfl, Or.inl woken.2.1, selected, Or.inr ⟨_, _, _, _, rfl⟩⟩
        · exact ⟨rfl, Or.inl woken.2.1, selected, Or.inr ⟨_, _, _, _, rfl⟩⟩
    · split
      · exact ⟨rfl, Or.inr (by rw [defer, woken.2.1]), fun _ => Iff.rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl woken.2.1, fun _ => Iff.rfl, Or.inr ⟨_, _, _, _, rfl⟩⟩
  have step := run.2 n _ t event
  have slot (j : Node) : (t (.inl j)).testing = (s (.inl j)).testing := by
    by_cases here : i = j
    · subst j
      exact localView.1.trans woken.1
    · rw [internal_other_node G step here]
  have status (j : Node) (q : Port) :
      (t (.inl j)).status q = .rejected ↔ (s (.inl j)).status q = .rejected := by
    by_cases here : i = j
    · subst j
      exact (localView.2.2.1 q).trans (woken.2.2.1 q)
    · rw [internal_other_node G step here]
  have count (q : Port) (pick : Packet → Bool)
      (skipConnect : ∀ l, pick (.connect l) = false)
      (skipInitiate : ∀ l f m, pick (.initiate l f m) = false) :
      countOn G t q pick = countOn G s q pick := by
    have ignored (port e : Port) (buffer : List (Port × Packet)) (msg : Packet) (skip : pick msg = false) :
        (portPayloads port (buffer ++ [(e, msg)])).countP pick =
          (portPayloads port buffer).countP pick := by
      by_cases here : e = port <;> simp [portPayloads, List.countP_append, here, skip]
    have inbox : (portPayloads (G.reverse q) (t (.inl (G.target q))).inbox).countP pick =
        (portPayloads (G.reverse q) (s (.inl (G.target q))).inbox).countP pick := by
      by_cases here : i = G.target q
      · rw [← here, head]
        have remove : (portPayloads (G.reverse q) ((p, Packet.connect l) :: tail)).countP pick =
            (portPayloads (G.reverse q) tail).countP pick := by
          by_cases same : p = G.reverse q <;> simp [portPayloads, same, skipConnect]
        rw [remove]
        rcases localView.2.1 with h | h
        · rw [h]
        · rw [h, ignored _ _ _ _ (skipConnect l)]
      · rw [internal_other_node G step here]
    have outbox : (portPayloads q (t (.inl (G.source q))).outbox).countP pick =
        (portPayloads q (s (.inl (G.source q))).outbox).countP pick := by
      by_cases here : i = G.source q
      · rw [← here]
        calc
          _ = (portPayloads q awake.outbox).countP pick := by
            rcases localView.2.2.2 with h | ⟨e, level, core, mode, h⟩
            · rw [h]
            · rw [h, ignored _ _ _ _ (skipInitiate level core mode)]
          _ = _ := by
            rcases woken.2.2.2 with h | ⟨e, h⟩
            · rw [h]
            · rw [h, ignored _ _ _ _ (skipConnect 0)]
      · rw [internal_other_node G step here]
    simp only [countOn, pendingOn, List.countP_append, internal_preserves_wire G step, inbox, outbox, s]
  intro q
  change probeMessages G t q = if (t (.inl (G.source q))).testing = some q then 1 else 0
  simpa only [probeMessages, slot, status, count _ testPacket (fun _ => rfl) (fun _ _ _ => rfl),
    count _ testReply (fun _ => rfl) (fun _ _ _ => rfl)] using before q


end DistributedAlgorithms.GHS.Protocol

