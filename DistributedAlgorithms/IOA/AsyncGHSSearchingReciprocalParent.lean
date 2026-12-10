import DistributedAlgorithms.IOA.AsyncGHSSearchingWaveOrientation
import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankRiseEvent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A previously completed off-core searching root consumes a strict
absorption Connect. Its own arrival is matched exactly, and the
earlier first completion was the reciprocal Connect service. -/
theorem SearchingWaveRoot.old_off_core_has_reciprocal_first_completion
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {root stage l f last} (origin : SearchingWaveRoot W r root stage l f last)
    (different : W.weight root ≠ f)
    (old : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root)) :
    ∃ first < stage, JoinCompletedAt W.toLinks r root first ∧
      ¬ (CompletedJoinGraph W r first).Adj (W.source root) (W.target root) ∧
      ∃ tag k d u v t labels tail, k < d ∧ d < stage ∧
        r.events.get? stage = some (.internal (W.source root) (),t) ∧
        (r.stateAt stage (.inl (W.source root))).inbox = (root,.connect tag) :: tail ∧
        r.events.get? k = some (.send (W.reverse root) (.connect tag),u) ∧
        r.events.get? d = some (.receive (W.reverse root) (.connect tag),v) ∧
        inboxOccurrences W.toLinks r (W.source root) stage = (d,root,.connect tag) :: labels ∧
        WireOccurrenceMatch r (W.reverse root) k d ∧
        tag < (r.stateAt stage (.inl (W.source root))).level := by
  obtain ⟨tag,j,t,tail,_,_,event,head,lower,_⟩ := origin.off_core_is_absorption different
  have done : CompletedConnect (W.incident (W.source root)) W.weight
      {r.stateAt stage (.inl (W.source root)) with inbox := tail} root tag := Or.inl lower
  obtain ⟨first,prior,fresh,opposite | same⟩ := completed_edge_has_first_service onePort old
  · obtain ⟨d,ds,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨k,kd,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (ports := W.incident (W.source root)) (w := W.weight)
      (s := {r.stateAt stage (.inl (W.source root)) with inbox := tail})
      (fun asleep => coreless_level_invariant.stateAt run stage _
        (sleeping_core_invariant.stateAt run stage _ asleep))
    exact ⟨first,prior,opposite,fresh,tag,k,d,u,v,t,labels,tail,kd,ds,event,head,sent,received,labeled,
      ordinal,by rwa [wakeLevel] at lower⟩
  · change ∃ oldTag, ConnectCompletedAt W.toLinks r (W.target (W.reverse root))
      (W.reverse (W.reverse root)) oldTag first at same
    rw [W.target_reverse,W.toLinks.reverse_reverse] at same
    obtain ⟨oldTag,s,rest,before,beforeHead,beforeDone⟩ := same
    exact (prior.ne (completed_connect_index_unique run before beforeHead beforeDone event head done)).elim


end DistributedAlgorithms.GHS.Protocol

