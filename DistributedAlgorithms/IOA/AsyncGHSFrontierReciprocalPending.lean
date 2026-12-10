import DistributedAlgorithms.IOA.AsyncGHSFrontierCompletionCases
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSSuccessorJoinCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A successor on the previously uncompleted return direction has
an earlier pending Connect on that direction, or wakes its receiver
on that very link. -/
theorem CoreAnnouncementAt.fresh_has_pending_connect_or_wakes
    (run : r.IsExecution (network W.toLinks)) {p h level}
    (announcement : CoreAnnouncementAt W.toLinks r p h level)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h) :
    (PendingJoin W.toLinks (r.stateAt h) p ∧
      ∃ a < h, ∃ tag t, r.events.get? a = some (.send p (.connect tag),t)) ∨
      ((r.stateAt h (.inl (W.source p))).phase = .asleep ∧
        least W.weight (W.incident (W.source p)) = some p ∧ level = 1) := by
  rcases announcement.prestate_cases run with branch | ⟨rejected,_⟩ | ⟨_,asleep,chosen,rank⟩
  · obtain ⟨a,ah,tag,t,sent⟩ := announcement.branch_prestate_has_earlier_connect run branch
    rcases physical_connect_pending_or_completed run sent ah with pending | completed
    · exact Or.inl ⟨pending,a,ah,tag,t,sent⟩
    · exact (fresh (Or.inl ⟨p,rfl,rfl,completed⟩)).elim
  · exact (announcement.not_rejected_of_completed_initiates W run distinct onePort forest linked rejected).elim
  · exact Or.inr ⟨asleep,chosen,rank⟩

/-- In the conditional retained-rank remote case, the edge is
actually minimum from both pre-completion components. -/
theorem CoreAnnouncementAt.minimum_on_lower_side_of_supported_join
    (run : r.IsExecution (network W.toLinks)) {e h level}
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse e) h level)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (lower : completedLevels W r h (W.target e) ≤ completedLevels W r h (W.source e))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r h)
    (supported : ∀ a < h, ∀ p tag t, r.events.get? a = some (.send p (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p))
    (previous : ∀ k < h, ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h) (W.target e) (W.source e) := by
  have reversedFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have joins := certify_successor_of_supported_connects run announcement reversedFresh distinct
    onePort forest linked supported previous
  rw [W.reverse_reverse] at joins
  exact joins.2 lower

/-- The zero-tag Connect emitted by a wake is queued before the
successor announcement staged by that same first completion. -/
private theorem CoreAnnouncementAt.wake_connect_queued
    (run : r.IsExecution (network W.toLinks)) {p h level}
    (announcement : CoreAnnouncementAt W.toLinks r p h level)
    (asleep : (r.stateAt h (.inl (W.source p))).phase = .asleep)
    (choice : least W.weight (W.incident (W.source p)) = some p) :
    (p,Packet.connect 0) ∈ (r.stateAt (h+1) (.inl (W.source p))).outbox := by
  obtain ⟨tag,tail,t,event,head,marked,ready,_⟩ := announcement
  let s : State Port := {r.stateAt h (.inl (W.source p)) with inbox := tail}
  let woken := wake (W.incident (W.source p)) W.weight s
  change woken.status p ≠ .basic at marked
  change woken.level ≤ tag at ready
  have next : r.stateAt (h+1) = t := by simp only [Path.stateAt,event]
  rw [next,service_head_effect run.2 event head]
  change (p,Packet.connect 0) ∈ (receiveConnect (W.incident (W.source p)) W.weight s p tag).outbox
  unfold receiveConnect
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
  apply List.mem_append_left
  change (p,Packet.connect 0) ∈ woken.outbox
  have sleep : s.phase = .asleep := asleep
  simp [woken,wake,sleep,choice,emit,select]

/-- A pending Connect whose physical tag is bounded by an older
logical rank, even if the completed graph later raises that rank. -/
def PendingConnectWithBound (W : WeightedLinks Node Port) (s : Config Node Port)
    (p : Port) (bound : Nat) : Prop :=
  ∃ tag ≤ bound, (p,Packet.connect tag) ∈ (s (.inl (W.source p))).outbox ∨
    Packet.connect tag ∈ wirePackets s p ∨
    (W.reverse p,Packet.connect tag) ∈ (s (.inl (W.target p))).inbox

/-- Until the opposite service, the reciprocal Connect remains
queued, in flight, or buffered. If it has completed, retain the exact
incoming tag and the strictly later local service. -/
theorem CoreAnnouncementAt.reciprocal_connect_pending_or_completes
    (run : r.IsExecution (network W.toLinks)) {p h level n}
    (announcement : CoreAnnouncementAt W.toLinks r p h level)
    (first : JoinCompletedAt W.toLinks r (W.reverse p) h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p))
    (before : h < n)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (supported : ∀ a < h, ∀ tag t, r.events.get? a = some (.send p (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
        tag = completedLevels W r a (W.source p))
    (previous : ∀ k < h, ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e) :
    PendingConnectWithBound W (r.stateAt n) p (completedLevels W r h (W.source p)) ∨
      ∃ k, h < k ∧ k < n ∧ ∃ tag ≤ completedLevels W r h (W.source p),
        ConnectCompletedAt W.toLinks r (W.target p) (W.reverse p) tag k := by
  have fromSend {a tag t} (an : a < n) (sent : r.events.get? a = some (.send p (.connect tag),t))
      (bounded : tag ≤ completedLevels W r h (W.source p)) :
      PendingConnectWithBound W (r.stateAt n) p (completedLevels W r h (W.source p)) ∨
        ∃ k, h < k ∧ k < n ∧ ∃ level ≤ completedLevels W r h (W.source p),
          ConnectCompletedAt W.toLinks r (W.target p) (W.reverse p) level k := by
    rcases sent_wire_ordinal_pending_or_delivered run sent an with
      wire | ⟨d,_,dn,_,received,_⟩
    · exact Or.inl ⟨tag,bounded,Or.inr (Or.inl wire)⟩
    rcases received_connect_pending_or_completed run received dn with
      buffered | ⟨k,_,kn,state,tail,event,head,completed⟩
    · exact Or.inl ⟨tag,bounded,Or.inr (Or.inr buffered)⟩
    have done : JoinCompletedAt W.toLinks r p k :=
      ⟨tag,state,tail,event,head,completed⟩
    have later : h < k := by
      rcases lt_trichotomy k h with earlier | equal | later
      · exact (fresh (Or.inl ⟨p,rfl,rfl,k,earlier,done⟩)).elim
      · have same := completed_join_event_unique (equal ▸ done) first
        have impossible : W.source p = W.target p := by
          calc
            W.source p = W.source (W.reverse p) := congrArg W.source same
            _ = W.target p := W.source_reverse _
        exact (((W.adjacent_iff ..).2 ⟨p,rfl,rfl⟩).ne impossible).elim
      · exact later
    exact Or.inr ⟨k,later,kn,tag,bounded,state,tail,event,head,completed⟩
  rcases announcement.fresh_has_pending_connect_or_wakes run fresh distinct onePort forest linked with
    ⟨_,a,ah,tag,t,sent⟩ | ⟨asleep,choice,_⟩
  · obtain ⟨minimum,rank⟩ := supported a ah tag t sent
    have tagAgrees := (sent_connect_advertises_level run sent).symm.trans rank
    have retained := pending_connect_retains_certified_exit_and_tag run sent ah.le distinct
      minimum tagAgrees fresh (fun k _ kh => previous k kh)
    exact fromSend (ah.trans before) sent retained.2.ge
  · have queued := announcement.wake_connect_queued run asleep choice
    by_cases pending : (p,Packet.connect 0) ∈ (r.stateAt n (.inl (W.source p))).outbox
    · exact Or.inl ⟨0,Nat.zero_le _,Or.inl pending⟩
    · obtain ⟨a,_,an,t,sent⟩ := outgoing_disappearance_has_send run before queued pending
      exact fromSend an sent (Nat.zero_le _)


end DistributedAlgorithms.GHS.Protocol

