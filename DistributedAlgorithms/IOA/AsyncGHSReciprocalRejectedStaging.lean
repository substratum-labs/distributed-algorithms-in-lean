import DistributedAlgorithms.IOA.AsyncGHSFirstRejection
import DistributedAlgorithms.IOA.AsyncGHSReciprocalCoreProvenance

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A Connect carrying the successor level after a same-port core
announcement must have been staged on a Rejected port. -/
theorem CoreAnnouncementAt.later_connect_staged_rejected
    (run : r.IsExecution (network G)) {p j l n t}
    (announcement : CoreAnnouncementAt G r p j l) (before : j < n)
    (sent : r.events.get? n = some (.send p (.connect l),t)) :
    ∃ k, j < k ∧ k < n ∧ ∃ a v, r.events.get? k = some (a,v) ∧
      (r.stateAt k (.inl (G.source p))).status p = .rejected ∧
      (p,Packet.connect l) ∉ (r.stateAt k (.inl (G.source p))).outbox ∧
      (p,Packet.connect l) ∈ (v (.inl (G.source p))).outbox := by
  obtain ⟨remote,tail,u,event,head,marked,ready,rank⟩ := announcement
  let rest := {r.stateAt j (.inl (G.source p)) with inbox := tail}
  let woken := wake (G.incident (G.source p)) G.weight rest
  have effect := service_head_effect run.2 event head
  have output : u (.inl (G.source p)) =
      emit woken p (.initiate (woken.level+1) (G.weight p) .searching) := by
    rw [effect]
    change receiveConnect (G.incident (G.source p)) G.weight rest p remote = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
  have raised : (u (.inl (G.source p))).level < l := by
    rw [output,rank]
    exact Nat.lt_succ_self _
  have postMarked : (u (.inl (G.source p))).status p ≠ .basic := by
    rw [output]
    exact marked
  obtain ⟨k,after,prior,a,v,staging,nonbranch,absent,staged⟩ :=
    later_higher_connect_has_later_staging run before event sent raised
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have nonbasic := nonbasic_persists run.2 after (post.symm ▸ postMarked)
  have rejected : (r.stateAt k (.inl (G.source p))).status p = .rejected := by
    cases mark : (r.stateAt k (.inl (G.source p))).status p
    · exact (nonbasic mark).elim
    · exact (nonbranch mark).elim
    · rfl
  exact ⟨k,after,prior,a,v,staging,rejected,absent,staged⟩

/-- Without a port-uniqueness assumption, the same argument exposes
the precise alternative: a parallel oriented port or Rejected staging
of the actual Connect on the reverse port. -/
theorem higher_reciprocal_same_core_has_parallel_or_rejected_staging
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f) :
    (∃ p q, (p = e ∨ p = W.reverse e) ∧ q ≠ p ∧ W.source q = W.source p ∧
      W.target q = W.target p) ∨
    (∃ j k, j < k ∧ k < reply.connectSend ∧ CoreAnnouncementAt W.toLinks r (W.reverse e) j l ∧
      ∃ action t, r.events.get? k = some (action,t) ∧
        (r.stateAt k (.inl (W.target e))).status (W.reverse e) = .rejected ∧
        (W.reverse e,Packet.connect l) ∉ (r.stateAt k (.inl (W.target e))).outbox ∧
        (W.reverse e,Packet.connect l) ∈ (t (.inl (W.target e))).outbox) := by
  subst remote
  have seed := stored_core_has_seed run named
  rw [reply.connectLevel] at seed
  obtain ⟨p,j,early,origin,other,edge⟩ := earlier_matching_core_seed_uses_other_port
    W run distinct reply.connectBeforeStage.le weight announcement seed
  rcases Sym2.eq_iff.mp edge with ⟨src,dst⟩ | ⟨src,dst⟩
  · exact Or.inl ⟨e,p,Or.inl rfl,other,src,dst⟩
  · by_cases reversed : p = W.reverse e
    · rw [reversed] at origin
      obtain ⟨k,after,before,action,t,staged,rejected,absent,queued⟩ :=
        origin.later_connect_staged_rejected run early reply.connectEvent
      rw [W.source_reverse] at rejected absent queued
      exact Or.inr ⟨j,k,after,before,origin,action,t,staged,rejected,absent,queued⟩
    · exact Or.inl ⟨W.reverse e,p,Or.inr rfl,reversed,
        src.trans (W.source_reverse e).symm,dst.trans (W.target_reverse e).symm⟩

/-- An announcement on a port later observed Rejected was already
processing a Rejected port in its prestate. -/
theorem CoreAnnouncementAt.rejected_before_later_rejection
    (run : r.IsExecution (network G)) {p j l n}
    (announcement : CoreAnnouncementAt G r p j l) (before : j < n)
    (rejected : (r.stateAt n (.inl (G.source p))).status p = .rejected) :
    (r.stateAt j (.inl (G.source p))).status p = .rejected := by
  obtain ⟨remote,tail,u,event,head,marked,ready,_⟩ := announcement
  let rest := {r.stateAt j (.inl (G.source p)) with inbox := tail}
  let woken := wake (G.incident (G.source p)) G.weight rest
  have effect := service_head_effect run.2 event head
  have status : (u (.inl (G.source p))).status p = woken.status p := by
    rw [effect]
    change (receiveConnect (G.incident (G.source p)) G.weight rest p remote).status p = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
    rfl
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have nonbranch : woken.status p ≠ .branch := by
    intro branch
    have later := branch_persists run.2 before (post.symm ▸ status.trans branch)
    unfold HasBranch at later
    rw [rejected] at later
    cases later
  have wokeRejected : woken.status p = .rejected := by
    cases mark : woken.status p
    · exact (marked mark).elim
    · exact (nonbranch mark).elim
    · rfl
  exact wake_rejected_was_rejected (G.incident (G.source p)) G.weight rest p wokeRejected

/-- The exact reverse-port alternative traces to a prior Basic-to-Rejected
service before the earlier core announcement. It is caused by an actual
locally serviced Reject or a ready same-core Test on that port. -/
theorem higher_reciprocal_same_core_has_parallel_or_earlier_rejection
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f) :
    (∃ p q, (p = e ∨ p = W.reverse e) ∧ q ≠ p ∧ W.source q = W.source p ∧
      W.target q = W.target p) ∨
    (∃ j k, j < k ∧ k < reply.connectSend ∧ CoreAnnouncementAt W.toLinks r (W.reverse e) j l ∧
      ∃ z < j, ∃ u packet tail,
        r.events.get? z = some (.internal (W.target e) (),u) ∧
        (r.stateAt z (.inl (W.target e))).status (W.reverse e) = .basic ∧
        (r.stateAt z (.inl (W.target e))).inbox = (W.reverse e,packet) :: tail ∧
        RejectionCause (W.incident (W.target e)) W.weight
          {r.stateAt z (.inl (W.target e)) with inbox := tail} packet ∧
        ∃ wire, (wire = W.reverse e ∨ wire = e) ∧
          ∃ s < z, ∃ level core t, r.events.get? s = some (.send wire (.test level core),t)) := by
  rcases higher_reciprocal_same_core_has_parallel_or_rejected_staging
    W run distinct reply announcement weight same named with parallel |
      ⟨j,k,after,before,origin,act,t,staged,rejected,absent,queued⟩
  · exact Or.inl parallel
  · have rejected' : (r.stateAt k (.inl (W.toLinks.source (W.reverse e)))).status
        (W.reverse e) = .rejected := by
      rwa [W.source_reverse]
    have prior := origin.rejected_before_later_rejection run after rejected'
    change (r.stateAt j (.inl (W.source (W.reverse e)))).status (W.reverse e) = .rejected at prior
    rw [W.source_reverse] at prior
    obtain ⟨z,earlier,u,packet,tail,event,basic,head,cause⟩ :=
      rejected_mark_has_basic_origin run prior
    have test := rejection_cause_has_earlier_test run head cause
    rw [W.reverse_reverse] at test
    exact Or.inr ⟨j,k,after,before,origin,z,earlier,u,packet,tail,event,basic,head,cause,test⟩


end DistributedAlgorithms.GHS.Protocol

