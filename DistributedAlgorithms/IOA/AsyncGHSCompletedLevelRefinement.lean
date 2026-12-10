import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept
import DistributedAlgorithms.IOA.AsyncGHSSuccessorParentChronology

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

theorem CoreAnnouncementAt.level_le_at_fresh_completion
    (run : r.IsExecution (network W.toLinks)) {j e l}
    (announcement : CoreAnnouncementAt W.toLinks r e j l)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (bounded : ∀ h ≤ j, ∀ i, (r.stateAt h (.inl i)).level ≤ completedLevels W r h i) :
    l ≤ completedLevels W r (j+1) (W.source e) := by
  obtain ⟨tag,tail,t,event,head,marked,ready,level⟩ := announcement
  obtain ⟨_,a,aj,_,_,senderLevel,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source e)) (w := W.weight)
    (s := {r.stateAt j (.inl (W.source e)) with inbox := tail})
    (fun asleep => coreless_level_invariant.stateAt run j _
      (sleeping_core_invariant.stateAt run j _ asleep))
  rw [wakeLevel] at level ready
  have completed : JoinCompletedAt W.toLinks r (W.reverse e) j :=
    ⟨tag, by simpa only [W.target_reverse,W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source e) e tag j from
        ⟨t,tail,event,head,Or.inr marked⟩)⟩
  have missing : ¬ (CompletedJoinGraph W r j).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) :=
    fun adj => fresh ((by simpa only [W.source_reverse,W.target_reverse] using adj :
      (CompletedJoinGraph W r j).Adj (W.target e) (W.source e)).symm)
  have remote := (ready.trans (senderLevel ▸ bounded a aj.le (W.target e))).trans
    (completedLevels_mono W aj.le (W.target e))
  have localBound := bounded j le_rfl (W.source e)
  rw [level]
  have rank := successor_le_completedLevel_at_fresh_join W completed missing
    (by simpa only [W.source_reverse] using remote)
    (by simpa only [W.target_reverse] using localBound)
  simpa only [W.target_reverse] using rank

/-- A first install exceeding the completed-fragment level must carry a
successor announcement from a Connect on an already completed link. -/
theorem first_completed_level_excess_requires_repeated_announcement
    (run : r.IsExecution (network W.toLinks)) {n i}
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (bounded : ∀ h ≤ n, ∀ v, (r.stateAt h (.inl v)).level ≤ completedLevels W r h v)
    (linked : InitiatesUseCompletedLinks W r (n+1))
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    ∃ e j a d l f mode u t,
      j < a ∧ a < d ∧ d < n ∧ W.target e = i ∧
      completedLevels W r (n+1) i < l ∧
      r.events.get? a = some (.send e (.initiate l f mode),u) ∧
      r.events.get? d = some (.receive e (.initiate l f mode),t) ∧
      WireOccurrenceMatch r e a d ∧ CoreAnnouncementAt W.toLinks r e j l ∧
      JoinCompletedBefore W.toLinks r e j := by
  have before := (bounded n le_rfl i).trans (completedLevels_mono W (Nat.le_succ n) i)
  obtain ⟨k,nk,kn,_,_,p,l,f,mode,tail,_,head,_,above⟩ :=
    level_threshold_crossing_has_initiate run (Nat.le_succ n) (Nat.lt_succ_of_le before) excess
  have equal : k = n := by omega
  subst k
  obtain ⟨owner,_,_,_,_⟩ := inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)
  obtain ⟨d,dn,_,t,_,recv⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,u,sent,wire⟩ := receive_has_wire_occurrence run recv
  let e := W.reverse p
  have dst : W.target e = i := (W.target_reverse p).trans owner
  have an : a < n := ad.trans dn
  have edge := linked a (an.trans (Nat.lt_succ_self n)) e l f mode u sent
  have senderBound : (r.stateAt a (.inl (W.source e))).level ≤ completedLevels W r (n+1) i := by
    calc
      _ ≤ completedLevels W r a (W.source e) := bounded a an.le _
      _ = completedLevels W r a i := by
        rw [← dst]
        exact completedLevels_eq_of_reachable W edge.reachable
      _ ≤ _ := completedLevels_mono W (an.le.trans (Nat.le_succ n)) i
  have successor : l = (r.stateAt a (.inl (W.source e))).level + 1 := by
    rcases sent_initiate_advertises_current_tag_or_successor run sent with ordinary | newer
    · have same : (r.stateAt a (.inl (W.source e))).level = l := ordinary.2
      have strictlyAbove : completedLevels W r (n+1) i < l := above
      exact (Nat.not_lt_of_ge (same ▸ senderBound) strictlyAbove).elim
    · exact newer.1
  obtain ⟨j,ja,announcement,_⟩ := successor_initiate_send_has_announcement_window run sent successor
  refine ⟨e,j,a,d,l,f,mode,u,t,ja,ad,dn,dst,above,sent,recv,wire,announcement,?_⟩
  have oldEdge : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) := by
    by_contra fresh
    have rank := announcement.level_le_at_fresh_completion run fresh
      (fun h hj => bounded h (hj.trans (ja.trans an).le))
    have atSend := rank.trans (completedLevels_mono W ja (W.source e))
    have eqRank := completedLevels_eq_of_reachable W edge.reachable
    rw [eqRank,dst] at atSend
    exact (Nat.not_lt_of_ge (atSend.trans
      (completedLevels_mono W (an.le.trans (Nat.le_succ n)) i))) above
  rcases oldEdge with ⟨q,src,dst,prior⟩ | ⟨q,src,dst,h,hj,tag,finished⟩
  · exact onePort src dst ▸ prior
  · have samePort : q = W.reverse e :=
      onePort (src.trans (W.source_reverse e).symm) (dst.trans (W.target_reverse e).symm)
    subst q
    have earlier : ConnectCompletedAt W.toLinks r (W.source e) e tag h := by
      simpa only [W.target_reverse,W.reverse_reverse] using finished
    obtain ⟨_,_,service,queued,complete⟩ := earlier
    obtain ⟨_,_,_,event,head,marked,_,_⟩ := announcement
    exact (Nat.ne_of_lt hj
      (completed_connect_index_unique run service queued complete event head (Or.inr marked))).elim

/-- After the first Connect completion, the reverse completion can
supply an excessive successor level only if the first service was a
strict absorption, or some vertex has already decreased its level. -/
theorem first_completed_level_excess_requires_absorption_or_drop
    (run : r.IsExecution (network W.toLinks)) {n i}
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (bounded : ∀ h ≤ n, ∀ v, (r.stateAt h (.inl v)).level ≤ completedLevels W r h v)
    (linked : InitiatesUseCompletedLinks W r (n+1))
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    (∃ h < n, ∃ v, (r.stateAt (h+1) (.inl v)).level < (r.stateAt h (.inl v)).level) ∨
    ∃ e k j l tag tail t, k < j ∧ j < n ∧ W.target e = i ∧
      CoreAnnouncementAt W.toLinks r e j l ∧
      completedLevels W r (n+1) i < l ∧
      r.events.get? k = some (.internal (W.target e) (),t) ∧
      (r.stateAt k (.inl (W.target e))).inbox = (W.reverse e,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.target e)) W.weight
        {r.stateAt k (.inl (W.target e)) with inbox := tail}).level := by
  obtain ⟨e,j,a,d,l,_,_,_,_,ja,ad,dn,dst,above,_,_,_,late,k,kj,early⟩ :=
    first_completed_level_excess_requires_repeated_announcement run onePort bounded linked excess
  have jn := ja.trans (ad.trans dn)
  have kn := kj.trans jn
  obtain ⟨tag,t,tail,service,head,complete⟩ := early
  by_cases lower : tag < (wake (W.incident (W.target e)) W.weight
        {r.stateAt k (.inl (W.target e)) with inbox := tail}).level
  · exact Or.inr ⟨e,k,j,l,tag,tail,t,kj,jn,dst,late,above,service,head,lower⟩
  let oldLevel := (wake (W.incident (W.target e)) W.weight
        {r.stateAt k (.inl (W.target e)) with inbox := tail}).level + 1
  have earlierReverse : CoreAnnouncementAt W.toLinks r (W.reverse e) k oldLevel := by
    unfold CoreAnnouncementAt
    rw [W.source_reverse e]
    exact ⟨tag,tail,t,service,head,complete.resolve_left lower,Nat.le_of_not_gt lower,rfl⟩
  have fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    rintro (⟨p,src,tgt,h,hk,otherTag,finished⟩ | ⟨p,src,tgt,h,hk,otherTag,finished⟩)
    · have same : p = W.reverse e :=
        onePort (src.trans (W.source_reverse e).symm) (tgt.trans (W.target_reverse e).symm)
      subst p
      have atSender : ConnectCompletedAt W.toLinks r (W.source e) e otherTag h := by
        simpa only [W.target_reverse,W.reverse_reverse] using finished
      obtain ⟨_,_,oldEvent,oldHead,oldDone⟩ := atSender
      obtain ⟨_,_,_,laterEvent,laterHead,marked,_,_⟩ := late
      exact (Nat.ne_of_lt (hk.trans kj))
        (completed_connect_index_unique run oldEvent oldHead oldDone laterEvent laterHead (Or.inr marked))
    · have same : p = e := onePort src tgt
      subst p
      obtain ⟨_,_,oldEvent,oldHead,oldDone⟩ := finished
      exact (Nat.ne_of_lt hk)
        (completed_connect_index_unique run oldEvent oldHead oldDone service head complete)
  have rank := earlierReverse.level_le_at_fresh_completion run fresh
    (fun h hk => bounded h (hk.trans kn.le))
  rw [W.source_reverse,dst] at rank
  have oldBound := rank.trans (completedLevels_mono W (show k+1 ≤ n+1 by omega) i)
  have different : l ≠ oldLevel := fun eq => (Nat.not_lt_of_ge (eq ▸ oldBound)) above
  exact Or.inl (unequal_reciprocal_announcements_require_level_drop W run distinct onePort
    late earlierReverse jn kn different forest (fun h hn => linked h (hn.trans (Nat.lt_succ_self n))))


end DistributedAlgorithms.GHS.Protocol

