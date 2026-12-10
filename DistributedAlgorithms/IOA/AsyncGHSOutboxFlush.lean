import DistributedAlgorithms.IOA.AsyncGHSOutboxFair
import DistributedAlgorithms.IOA.AsyncGHSOwnedQueue

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sends of the initial staged occurrences in order, each followed
by its corresponding FIFO receive. The queue is empty at the final
boundary. Receives on different ports need not be in send order. -/
inductive OutboxFlush (r : Path (Config Node Port) (Action Node Port)) (i : Node) :
    Nat → List (Port × Packet) → Nat → Prop
  | empty {n} (cleared : (r.stateAt n (.inl i)).outbox = []) : OutboxFlush r i n [] n
  | next {first j k finish p m rest t u}
      (after : first ≤ j)
      (send : r.events.get? j = some (.send p m,t))
      (later : j < k) (receive : r.events.get? k = some (.receive p m,u))
      (ordinal : (PointToPoint.linkReceived r p k).length = (PointToPoint.linkSent r p j).length)
      (remaining : OutboxFlush r i (j+1) rest finish) :
      OutboxFlush r i first ((p,m) :: rest) finish

omit [DecidableEq Node] in
theorem OutboxFlush.empty_at_end {i first queue finish} (flush : OutboxFlush r i first queue finish) :
    first ≤ finish ∧ (r.stateAt finish (.inl i)).outbox = [] := by
  induction flush with
  | empty cleared => exact ⟨le_rfl,cleared⟩
  | next after _ _ _ _ _ ih =>
    exact ⟨after.trans ((Nat.le_succ _).trans ih.1),ih.2⟩

section Fair

variable [Countable Node] [Countable Port]

/-- Under weak fairness, the entire staged queue of a process that
remains live is transmitted in order and every packet is received. -/
theorem fair_live_outbox_flush (fair : r.IsFairExecution (tasks G))
    {i : Node} {first : Nat}
    (live : ∀ n, first ≤ n → (r.stateAt n (.inl i)).stopped = false) :
    ∃ finish, OutboxFlush r i first (r.stateAt first (.inl i)).outbox finish := by
  classical
  suffices general : ∀ queue n,
      (r.stateAt n (.inl i)).outbox = queue → first ≤ n → ∃ finish, OutboxFlush r i n queue finish from
    general _ first rfl le_rfl
  intro queue
  induction queue with
  | nil => exact fun n empty _ => ⟨n,.empty empty⟩
  | cons entry tail ih =>
    intro n head start
    obtain ⟨p,m⟩ := entry
    have queued : (p,m) ∈ (r.stateAt n (.inl i)).outbox := head ▸ List.mem_cons_self
    have owner := outbox_packet_at_source fair.1 queued
    have atSource : (r.stateAt n (.inl (G.source p))).outbox = (p,m) :: tail := owner.symm ▸ head
    obtain ⟨j,later,u,event,quiet,k,strict,v,received,ordinal⟩ :=
      fair_outbox_head_sent_and_received fair atSource
        (fun h after _ => owner.symm ▸ live h (start.trans after))
    have retained := exact_outbox_until_send fair.1 later head quiet
    have part : Participates (process G i) (r.stateAt j (.inl i))
        (.send p m) (u (.inl i)) := (fair.1.2 _ _ _ event).2 (.inl i)
    have move : localStep G i (r.stateAt j (.inl i)) (.send p m) (u (.inl i)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,owner] using part
    obtain ⟨_,_,rest,before,effect⟩ := move
    have same := (List.cons.inj (retained.symm.trans before)).2
    have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
    have remaining : (r.stateAt (j+1) (.inl i)).outbox = tail := by rw [post,effect,←same]
    obtain ⟨finish, flushed⟩ := ih (j+1) remaining (start.trans (later.trans (Nat.le_succ _)))
    exact ⟨finish,.next later event strict received ordinal flushed⟩


end Fair

end DistributedAlgorithms.GHS.Protocol

