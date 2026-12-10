import DistributedAlgorithms.IOA.AsyncGHSWakeAnnouncement

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- At every peer service of a Connect from a sleeping announcer, the
peer's port is already Branch. Its earlier reverse Connect triggered the
original wake announcement, while no forward Connect could have been sent
before that wake with the local port still Basic. -/
theorem CoreAnnouncementAt.sleeping_peer_connect_ready
    (run : r.IsExecution (network G)) {a p l j tag tail}
    (announcement : CoreAnnouncementAt G r p a l)
    (asleep : (r.stateAt a (.inl (G.source p))).phase = .asleep)
    (peerHead : (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p,.connect tag) :: tail) :
    CompletedConnect (G.incident (G.target p)) G.weight
      {r.stateAt j (.inl (G.target p)) with inbox := tail} (G.reverse p) tag := by
  obtain ⟨k,rest,t,event,head,_,_,_⟩ := announcement
  obtain ⟨_,b,before,_,_,_,reverseBranch⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  obtain ⟨_,c,forward,_,_,_,forwardBranch⟩ :=
    inbox_connect_has_level_witness run (peerHead ▸ List.mem_cons_self ..)
  rw [G.target_reverse,G.reverse_reverse] at forwardBranch
  have afterWake : a < j := by
    by_contra! early
    have atWake := branch_persists run.2 (forward.le.trans early) forwardBranch
    unfold HasBranch at atWake
    have quiet := sleeping_quiet_at run a (G.source p) asleep
    rw [quiet.2.2 p] at atWake
    cases atWake
  have atPeer := branch_persists run.2 (before.trans afterWake).le reverseBranch
  change (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .branch at atPeer
  have woken := wake_keeps (G.incident (G.target p)) G.weight
      {r.stateAt j (.inl (G.target p)) with inbox := tail} (G.reverse p) atPeer
  exact Or.inr (fun basic => by rw [basic] at woken; cases woken)

/-- The actual earlier peer service for a sleeping successor request
completes. Its only cases are lower-level absorption and a reciprocal
announcement that requires a later different-parent installation. -/
theorem ReportDebitOccurrence.sleeping_successor_completed_peer_connect
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep) :
    ∃ j < epoch.installation, ∃ t level tail,
      r.events.get? j = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt j (.inl (G.target debit.port))).inbox = (G.reverse debit.port,.connect level) :: tail ∧
      let s := {r.stateAt j (.inl (G.target debit.port)) with inbox := tail}
      let woken := wake (G.incident (G.target debit.port)) G.weight s
      level < woken.level ∨
      (CoreAnnouncementAt G r (G.reverse debit.port) j (woken.level+1) ∧
        ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
          r.events.get? k = some (.internal i (),u) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
          (r.stateAt n (.inl i)).parent = some q) := by
  have earlier := debit.sleeping_successor_service_cases epoch run announcement stageBefore asleep
  obtain ⟨j,before,t,level,tail,service,head,branches⟩ := earlier
  exact ⟨j,before,t,level,tail,service,head,
    branches.resolve_left (fun defer => defer (announcement.sleeping_peer_connect_ready run asleep head))⟩


end DistributedAlgorithms.GHS.Protocol

