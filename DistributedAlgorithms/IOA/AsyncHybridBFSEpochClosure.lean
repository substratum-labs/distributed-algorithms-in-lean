import DistributedAlgorithms.IOA.AsyncHybridBFSEpochProjection

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}

private theorem acceptWork_keeps_reported (i : Node) (e : Edge)
    (job : Integrated.Job) (s : Local Edge) :
    (acceptWork G root width i e job s).core.reported = s.core.reported := by
  change (Integrated.receiveWork G root (blockAt width s.epoch)
    (fun _ => s.startDepth) (fun _ => s.startParent) i e job s.core).reported = _
  have activation : (Integrated.activate G (blockAt width s.epoch)
      (fun _ => s.startDepth) i s.core).reported = s.core.reported := by
    unfold Integrated.activate
    split <;> rfl
  have work : (Integrated.perform G (blockAt width s.epoch)
      (fun _ => s.startDepth) (fun _ => s.startParent) i e job s.core).reported = s.core.reported := by
    cases job with
    | search | register => rfl
    | wake tag =>
      change (if tag = (blockAt width s.epoch).base ∧ s.startParent = some e then
        Integrated.activate G (blockAt width s.epoch) (fun _ => s.startDepth) i s.core else s.core).reported = _
      split
      · exact activation
      · rfl
  unfold Integrated.receiveWork
  split
  · rfl
  · unfold Integrated.engageOrAck
    split <;> exact work

private theorem root_receive_keeps_reported (e : Edge) (p : Packet) (s : Local Edge) :
    (receivePacket G root width root e p s).core.reported = s.core.reported := by
  classical
  by_cases disabled : (s.core.stopped || s.finished) = true
  · simp [receivePacket,disabled]
  · obtain ⟨tag,body⟩ := p
    cases body with
    | finish => simp [receivePacket,disabled]
    | ack bit => by_cases same : tag = s.epoch <;> simp [receivePacket,disabled,same]
    | work job =>
      by_cases same : tag = s.epoch <;>
        simp [receivePacket,disabled,same,acceptWork_keeps_reported]

theorem root_close_origin {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root width root s a t) (reported : t.core.reported = true) :
    t.epoch = s.epoch ∧ (s.core.reported = true ∨ a = .internal root .close) := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop => obtain ⟨_,rfl⟩ := move; exact ⟨rfl,Or.inl reported⟩
  | respond => obtain ⟨_,_,_,_,_,rfl⟩ := move; exact ⟨rfl,Or.inl reported⟩
  | receive e p =>
    obtain ⟨_,rfl⟩ := move
    have sameEpoch : (receivePacket G root width root e p s).epoch = s.epoch := by
      classical
      by_cases disabled : (s.core.stopped || s.finished) = true
      · simp [receivePacket,disabled]
      · obtain ⟨tag,body⟩ := p
        cases body with
        | finish => simp [receivePacket,disabled]
        | ack bit => by_cases same : tag = s.epoch <;> simp [receivePacket,disabled,same]
        | work job => by_cases same : tag = s.epoch <;> simp [receivePacket,disabled,same,acceptWork]
    exact ⟨sameEpoch,Or.inl ((root_receive_keeps_reported e p s).symm.trans reported)⟩
  | send e p =>
    obtain ⟨_,_,move⟩ := move
    cases p with
    | mk tag body =>
      cases body with
      | finish =>
        obtain ⟨_,_,_,rfl⟩ := move
        exact ⟨rfl,Or.inl reported⟩
      | ack bit =>
        obtain ⟨_,_,next,innerMove,rfl⟩ := move
        obtain ⟨_,_,_,rfl⟩ := innerMove
        exact ⟨rfl,Or.inl reported⟩
      | work job =>
        obtain ⟨_,next,innerMove,rfl⟩ := move
        cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := innerMove <;> exact ⟨rfl,Or.inl reported⟩
  | internal j cmd =>
    cases cmd with
    | finish =>
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := move
      exact ⟨rfl,Or.inl reported⟩
    | advance =>
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := move
      contradiction
    | close =>
      obtain ⟨rfl,_,_,_,rfl⟩ := move
      exact ⟨rfl,Or.inr rfl⟩
    | block command =>
      obtain ⟨_,_,_,innerMove,rfl⟩ := move
      cases command with
      | begin =>
        obtain ⟨_,_,_,_,rfl⟩ := innerMove
        unfold Integrated.activate at reported
        split at reported <;> exact ⟨rfl,Or.inl reported⟩
      | release =>
        exact (innerMove.2.1 rfl).elim

/-- The root's reported latch in any epoch has an actual close event in
that same epoch. Advancing a phase cannot reuse the previous latch. -/
theorem root_reported_has_close {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) (n : Nat)
    (reported : (node (r.stateAt n) root).core.reported = true) :
    ∃ k < n, ∃ t, r.events.get? k = some (.internal root .close,t) ∧
      (node (r.stateAt k) root).epoch = (node (r.stateAt n) root).epoch := by
  induction n with
  | zero =>
    have first : node (r.stateAt 0) root = initial G root root := run.1 (.inl root)
    simp [first,initial,Integrated.makeInitial] at reported
  | succ n ih =>
    cases hit : r.events.get? n with
    | none =>
      obtain ⟨k,before,t,closed,same⟩ := ih (by simpa [Path.stateAt,hit] using reported)
      exact ⟨k,before.trans (Nat.lt_succ_self n),t,closed,by simpa [Path.stateAt,hit] using same⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit] at reported ⊢
      have move := run.2 _ _ _ hit
      by_cases here : actor G a = root
      · have localMove := actor_step move
        rw [here] at localMove
        obtain ⟨same,previous | closed⟩ := root_close_origin localMove reported
        · obtain ⟨k,before,s,atEvent,prior⟩ := ih previous
          exact ⟨k,before.trans (Nat.lt_succ_self n),s,atEvent,prior.trans same.symm⟩
        · exact ⟨n,Nat.lt_succ_self n,t,by simpa [closed] using hit,same.symm⟩
      · rw [other_endpoint move here] at reported ⊢
        obtain ⟨k,before,s,atEvent,prior⟩ := ih reported
        exact ⟨k,before.trans (Nat.lt_succ_self n),s,atEvent,prior⟩


end DistributedAlgorithms.HybridBFS.Epochs

