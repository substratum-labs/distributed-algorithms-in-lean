import DistributedAlgorithms.IOA.AsyncGHSCompletedCutReportCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- In a certified prefix, a pending request across the completed cut
is still in the local outbox, or its previous physical send already
certifies the port as the fragment's minimum exit and fixes its tag. -/
theorem pending_completed_exit_is_queued_or_certified
    (run : r.IsExecution (network W.toLinks)) {j q}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (pending : PendingJoin W.toLinks (r.stateAt j) q)
    (crossing : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q))
    (supported : ∀ a < j, ∀ p tag t, r.events.get? a = some (.send p (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
        tag = completedLevels W r a (W.source p))
    (previous : ∀ a < j, ∀ p, JoinCompletedAt W.toLinks r p a →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r a p) :
    (∃ tag, (q,Packet.connect tag) ∈ (r.stateAt j (.inl (W.source q))).outbox) ∨
    ∃ a < j, ∃ tag t, r.events.get? a = some (.send q (.connect tag),t) ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.source q) (W.target q) ∧
        tag = completedLevels W r j (W.source q) := by
  have fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source q) (W.target q) :=
    fun edge => crossing edge.reachable
  have wasSent {a tag t} (aj : a < j)
      (sent : r.events.get? a = some (.send q (.connect tag),t)) :
      ∃ a < j, ∃ tag t, r.events.get? a = some (.send q (.connect tag),t) ∧
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.source q) (W.target q) ∧
          tag = completedLevels W r j (W.source q) := by
    have priorFresh : ¬ (CompletedJoinGraph W r a).Adj (W.source q) (W.target q) :=
      fun present => fresh (completed_join_graph_mono W aj.le present)
    obtain ⟨minimum,rank⟩ := supported a aj q tag t sent priorFresh
    have correspondence := (sent_connect_advertises_level run sent).symm.trans rank
    obtain ⟨retained,level⟩ := pending_connect_retains_certified_exit_and_tag run sent aj.le
      distinct minimum correspondence fresh (fun k _ kj => previous k kj)
    exact ⟨a,aj,tag,t,sent,retained,level.symm⟩
  obtain ⟨tag,queued | wire | buffered⟩ := pending
  · exact Or.inl ⟨tag,queued⟩
  · obtain ⟨a,aj,t,sent⟩ := wire_packet_has_prior_send run wire
    exact Or.inr (wasSent aj sent)
  · obtain ⟨_,a,aj,t,sent,_,_⟩ := inbox_connect_has_level_witness run buffered
    rw [W.reverse_reverse] at sent
    exact Or.inr (wasSent aj sent)


end DistributedAlgorithms.GHS.Protocol

