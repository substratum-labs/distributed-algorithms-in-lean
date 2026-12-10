import DistributedAlgorithms.IOA.AsyncGHSInboxOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port] {G : Links Node Port}

/-- Lift a classification of newly queued packets through inbox service,
delivery, and popping the head of the outbox. -/
theorem local_outbox_origin {i : Node} {e : Port} {payload : Packet}
    {cause : State Port → Port → Packet → Prop}
    (wakeKeeps : ∀ s : State Port,
      (e, payload) ∈ (wake (G.incident i) G.weight s).outbox → (e, payload) ∈ s.outbox)
    (classified : ∀ s p m,
      (e, payload) ∈ (dispatch (G.incident i) G.weight s p m).outbox →
      (e, payload) ∈ s.outbox ∨ cause s p m)
    {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (mem : (e, payload) ∈ t.outbox) :
    (e, payload) ∈ s.outbox ∨
      ∃ p m rest, a = .internal i () ∧ s.inbox = (p,m) :: rest ∧
        cause {s with inbox := rest} p m := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    unfold wakeInput at mem
    split at mem
    · exact Or.inl mem
    · exact Or.inl (wakeKeeps _ mem)
  | stop | receive =>
    obtain ⟨_, rfl⟩ := step
    exact Or.inl mem
  | send =>
    obtain ⟨_, _, _, front, rfl⟩ := step
    exact Or.inl (front ▸ List.mem_cons_of_mem _ mem)
  | internal j x =>
    cases x
    obtain ⟨rfl, _, _, nonempty, _, rfl⟩ := step
    cases h : s.inbox with
    | nil => exact False.elim (nonempty h)
    | cons entry rest =>
      obtain ⟨p,m⟩ := entry
      have staged : (e, payload) ∈
          (dispatch (G.incident j) G.weight {s with inbox := rest} p m).outbox := by
        simpa only [handle, h] using mem
      rcases classified _ _ _ staged with old | fresh
      · exact Or.inl old
      · exact Or.inr ⟨p, m, rest, rfl, rfl, fresh⟩

variable [DecidableEq Node]

theorem pending_outbox_has_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i e payload}
    {cause : State Port → Port → Packet → Prop}
    (wakeKeeps : ∀ s : State Port,
      (e, payload) ∈ (wake (G.incident i) G.weight s).outbox → (e, payload) ∈ s.outbox)
    (classified : ∀ s p m,
      (e, payload) ∈ (dispatch (G.incident i) G.weight s p m).outbox →
      (e, payload) ∈ s.outbox ∨ cause s p m)
    (mem : (e, payload) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ j < n, ∃ t p m rest, r.events.get? j = some (.internal i (), t) ∧
      (r.stateAt j (.inl i)).inbox = (p,m) :: rest ∧
      cause {r.stateAt j (.inl i) with inbox := rest} p m := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, init, initial] at mem
  | succ n ih =>
    have back (older : (e, payload) ∈ (r.stateAt n (.inl i)).outbox) := ih older
    cases event : r.events.get? n with
    | none =>
      obtain ⟨j, hj, evidence⟩ := back (by simpa only [Path.stateAt, event] using mem)
      exact ⟨j, hj.trans (Nat.lt_succ_self _), evidence⟩
    | some occurrence =>
      obtain ⟨a,t⟩ := occurrence
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 _ _ _ event).2 (.inl i)
      have queued : (e, payload) ∈ (t (.inl i)).outbox := by
        simpa only [Path.stateAt, event] using mem
      unfold Participates at part
      split at part
      · obtain ⟨j, hj, evidence⟩ := back (part ▸ queued)
        exact ⟨j, hj.trans (Nat.lt_succ_self _), evidence⟩
      · rcases local_outbox_origin wakeKeeps classified part queued with
          old | ⟨p, m, rest, rfl, head, origin⟩
        · obtain ⟨j, hj, evidence⟩ := back old
          exact ⟨j, hj.trans (Nat.lt_succ_self _), evidence⟩
        · exact ⟨n, Nat.lt_succ_self _, t, p, m, rest, event, head, origin⟩

theorem sent_packet_in_outbox {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e payload t}
    (event : r.events.get? n = some (.send e payload, t)) :
    (e, payload) ∈ (r.stateAt n (.inl (G.source e))).outbox := by
  let i := G.source e
  have part : Participates (process G i) (r.stateAt n (.inl i))
      (.send e payload) (t (.inl i)) := (run.2 _ _ _ event).2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i))
      (.send e payload) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control, i] using part
  obtain ⟨_, _, _, front, _⟩ := localMove
  exact front ▸ List.mem_cons_self ..


end DistributedAlgorithms.GHS.Protocol

