import DistributedAlgorithms.IOA.AsyncGHSControlDrain

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
variable [Countable Node] [Countable Port]

/-- A send-free suffix for a payload class leaves no matching staged
packet at a process that stays live in a weakly fair execution. -/
theorem fair_no_staged_packet_after_send_cutoff (fair : r.IsFairExecution (tasks G))
    {i : Node} {n : Nat} {p : Port} {m : Packet}
    (live : ∀ j, n ≤ j → (r.stateAt j (.inl i)).stopped = false)
    (noSend : ∀ j, n ≤ j → ∀ t, r.events.get? j ≠ some (.send p m,t)) :
    (p,m) ∉ (r.stateAt n (.inl i)).outbox := by
  intro queued
  obtain ⟨_,flushed⟩ := fair_live_outbox_flush fair live
  obtain ⟨j,later,t,sent,_⟩ := flushed.member_sent_and_received queued
  exact noSend j later t sent

/-- A live, awake and nonhalted process on an installation-free
suffix has no queued Initiate. -/
theorem fair_no_initiate_inbox_on_installation_free_suffix (fair : r.IsFairExecution (tasks G))
    {i n p l f mode}
    (live : ∀ j, n ≤ j → (r.stateAt j (.inl i)).stopped = false)
    (awake : ∀ j, n ≤ j → (r.stateAt j (.inl i)).phase ≠ .asleep)
    (active : ∀ j, n ≤ j → (r.stateAt j (.inl i)).phase ≠ .halted)
    (none : ∀ finish, n ≤ finish → NoInstallation r i n finish) :
    (p,Packet.initiate l f mode) ∉ (r.stateAt n (.inl i)).inbox := by
  intro queued
  obtain ⟨index,position⟩ := List.mem_iff_getElem?.mp queued
  obtain ⟨j,later,t,tail,event,head,_⟩ :=
    fair_buffered_occurrence_eventually_serviced fair position live awake active
  exact none (j+1) (later.trans (Nat.le_succ j)) j later (Nat.lt_succ_self j)
    t p l f mode tail event head

/-- After Initiate sends cease and local levels stabilize, a buffered
Connect at a continuously live, nonhalted receiver can only be in
the deferred case. A nondeferring service would stage and send a reply. -/
theorem fair_waiting_connect_is_deferred_on_stable_suffix (fair : r.IsFairExecution (tasks G))
    {i n p level}
    (queued : (p,Packet.connect level) ∈ (r.stateAt n (.inl i)).inbox)
    (live : ∀ j, n ≤ j → (r.stateAt j (.inl i)).stopped = false)
    (active : ∀ j, n ≤ j → (r.stateAt j (.inl i)).phase ≠ .halted)
    (stable : ∀ j, n ≤ j → (r.stateAt j (.inl i)).level = (r.stateAt n (.inl i)).level)
    (noReplies : ∀ j, n ≤ j → ¬ IsInitiateSend r j) :
    (r.stateAt n (.inl i)).status p = .basic ∧ (r.stateAt n (.inl i)).level ≤ level := by
  classical
  have noCompletion (j : Nat) (after : n ≤ j) (done : ConnectCompletedAt G r i p level j) : False := by
    obtain ⟨t,tail,event,head,completed⟩ := done
    obtain ⟨send,later,l,f,mode,u,actual,_⟩ :=
      fair_completed_connect_delivers_reply fair event head completed
        (fun h hx => live h (after.trans hx.le))
    exact noReplies send (after.trans later.le) ⟨p,l,f,mode,u,actual⟩
  constructor
  · by_contra marked
    obtain ⟨j,after,t,tail,event,head,completed⟩ :=
      fair_buffered_connect_completes_at_nonbasic fair queued marked live active
    exact noCompletion j after ⟨t,tail,event,head,completed⟩
  · by_contra! above
    have higher (j : Nat) (after : n ≤ j) : level < (r.stateAt j (.inl i)).level :=
      (stable j after).symm ▸ above
    obtain ⟨j,after,done⟩ :=
      fair_buffered_connect_completes_below_receiver_level fair queued higher live active
    exact noCompletion j after done



end DistributedAlgorithms.GHS.Protocol

