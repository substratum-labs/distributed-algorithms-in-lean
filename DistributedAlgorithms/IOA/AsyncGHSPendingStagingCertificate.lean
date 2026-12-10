import DistributedAlgorithms.IOA.AsyncGHSPendingCompletedExit
import DistributedAlgorithms.IOA.AsyncGHSWinningStagingCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Recover the actual event that staged a pending Connect. This
works for a queued request before its first physical send. -/
theorem PendingJoin.has_earlier_staging
    (run : r.IsExecution (network W.toLinks)) {e n}
    (pending : PendingJoin W.toLinks (r.stateAt n) e) :
    ∃ a < n, ∃ tag action state,
      r.events.get? a = some (action,state) ∧
      (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox ∧
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox := by
  obtain ⟨tag,queued | wire | inbox⟩ := pending
  · obtain ⟨a,an,action,state,event,absent,window⟩ := staged_packet_has_stable_window run n queued
    have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
    exact ⟨a,an,tag,action,state,event,absent,next ▸ (window (a+1) (Nat.lt_succ_self a) an).1⟩
  · obtain ⟨b,bn,t,sent⟩ := wire_packet_has_prior_send run wire
    obtain ⟨a,ab,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
    have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
    exact ⟨a,ab.trans bn,tag,action,state,event,absent,next ▸ (window (a+1) (Nat.lt_succ_self a) ab).1⟩
  · obtain ⟨_,b,bn,t,sent,_,_⟩ := inbox_connect_has_level_witness run inbox
    rw [W.reverse_reverse] at sent
    obtain ⟨a,ab,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
    have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
    exact ⟨a,ab.trans bn,tag,action,state,event,absent,next ▸ (window (a+1) (Nat.lt_succ_self a) ab).1⟩

/-- If earlier staging events have certificates, every pending
Connect across the completed cut is a certified minimum at
observation, including requests still in an outbox. -/
theorem PendingJoin.certified_from_earlier_staging
    (run : r.IsExecution (network W.toLinks)) {e n}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (pending : PendingJoin W.toLinks (r.stateAt n) e)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (supported : ∀ a < n, ∀ tag action state, r.events.get? a = some (action,state) →
      (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox →
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        tag = completedLevels W r a (W.source e))
    (previous : ∀ a < n, ∀ p, JoinCompletedAt W.toLinks r p a →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r a p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source e) (W.target e) ∧
      ∃ a < n, ∃ tag action state, r.events.get? a = some (action,state) ∧
        (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox ∧
        (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox ∧
        tag = completedLevels W r n (W.source e) := by
  obtain ⟨a,an,tag,action,state,event,absent,queued⟩ := pending.has_earlier_staging run
  have missing : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) :=
    fun edge => fresh (completed_join_graph_mono W an.le edge)
  obtain ⟨minimum,rank⟩ := supported a an tag action state event absent queued missing
  obtain ⟨retained,same⟩ := pending_minimum_and_level_survive_certified_interval W distinct an.le
    minimum fresh (fun k _ kn => previous k kn)
  exact ⟨retained,a,an,tag,action,state,event,absent,queued,rank.trans same.symm⟩

/-- The exact earlier staging certifies the original tag and the
minimum exit of a physical send on a still-uncompleted link. -/
theorem physical_connect_certified_from_earlier_staging
    (run : r.IsExecution (network W.toLinks)) {e n tag t}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (sent : r.events.get? n = some (.send e (.connect tag),t))
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (supported : ∀ a < n, ∀ label action state, r.events.get? a = some (action,state) →
      (e,Packet.connect label) ∉ (r.stateAt a (.inl (W.source e))).outbox →
      (e,Packet.connect label) ∈ (state (.inl (W.source e))).outbox →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        label = completedLevels W r a (W.source e))
    (previous : ∀ a < n, ∀ p, JoinCompletedAt W.toLinks r p a →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r a p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source e) (W.target e) ∧
      tag = completedLevels W r n (W.source e) := by
  obtain ⟨a,an,action,state,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (a+1) (Nat.lt_succ_self _) an).1
  have missing : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) :=
    fun edge => fresh (completed_join_graph_mono W an.le edge)
  obtain ⟨minimum,rank⟩ := supported a an tag action state event absent queued missing
  obtain ⟨retained,same⟩ := pending_minimum_and_level_survive_certified_interval W distinct an.le
    minimum fresh (fun k _ kn => previous k kn)
  exact ⟨retained,rank.trans same.symm⟩


end DistributedAlgorithms.GHS.Protocol

