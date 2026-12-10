import DistributedAlgorithms.IOA.AsyncGHSInitiateRankTimeline
import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Over a previously certified prefix, an Initiate above the completed
rank must be the sender's own core announcement. The receiver's rank
has not changed since that exact send. -/
theorem high_initiate_head_is_successor_on_unchanged_rank
    (run : r.IsExecution (network W.toLinks))
    {n i p l f m tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (high : completedLevels W r n i < l) :
    f = W.weight (W.reverse p) ∧ m = .searching ∧
      ∃ k d, k < d ∧ d < n ∧
        ∃ u v labels, inboxOccurrences W.toLinks r i n = (d,p,.initiate l f m) :: labels ∧
          r.events.get? k = some (.send (W.reverse p) (.initiate l f m),u) ∧
          r.events.get? d = some (.receive (W.reverse p) (.initiate l f m),v) ∧
          WireOccurrenceMatch r (W.reverse p) k d ∧
          l = (r.stateAt k (.inl (W.target p))).level + 1 ∧
          (∀ j, k ≤ j → j ≤ n →
            completedLevels W r j i = (r.stateAt k (.inl (W.target p))).level) := by
  obtain ⟨d,dn,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨k,kd,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  have kn := kd.trans dn
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have link := (earlier k kn).completedInitiate (W.reverse p) l f m u sent
  rw [W.source_reverse,W.target_reverse,owner] at link
  have rankEqual := completedLevels_eq_of_reachable W link.reachable
  have upper := (earlier k kn).upper (W.target p)
  rw [rankEqual] at upper
  have senderBelow := (upper.trans (completedLevels_mono W kn.le i)).trans_lt high
  obtain ⟨_,_,_,_,_,relayed | ⟨_,_,_,_,kind⟩⟩ := sent_initiate_handler_cases run sent
  · have exactLevel := relayed.1
    rw [W.source_reverse] at exactLevel
    exact (senderBelow.ne exactLevel.symm).elim
  · rcases kind with ⟨_,absorbed⟩ | ⟨_,successor,coreName,searching⟩
    · rw [W.source_reverse] at absorbed
      exact (senderBelow.ne absorbed.symm).elim
    · rw [W.source_reverse] at successor
      refine ⟨coreName,searching,k,d,kd,dn,u,v,labels,labeled,sent,received,ordinal,successor,?_⟩
      intro j kj jn
      have lower := upper.trans (completedLevels_mono W kj i)
      have upper := (completedLevels_mono W jn i).trans_lt high
      omega

/-- The late announcement consumes the reciprocal Connect of an earlier
fresh completion. Its advertised level is one above the retained rank
of the earlier receiving component, which remains fixed through service. -/
theorem high_initiate_has_reciprocal_retained_rank
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f m tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (high : completedLevels W r n i < l) :
    let e := W.reverse p
    f = W.weight e ∧ m = .searching ∧
      ∃ h j k d, h < j ∧ j < k ∧ k < d ∧ d < n ∧
        JoinCompletedAt W.toLinks r e h ∧
        ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) ∧
        CoreAnnouncementAt W.toLinks r e j l ∧
        NoInstallation r (W.source e) j k ∧
        (∃ u v labels, inboxOccurrences W.toLinks r i n = (d,p,.initiate l f m) :: labels ∧
          r.events.get? k = some (.send e (.initiate l f m),u) ∧
          r.events.get? d = some (.receive e (.initiate l f m),v) ∧
          WireOccurrenceMatch r e k d) ∧
        ∃ tag a b state rx tx inboxLabels rest, a < b ∧ b < j ∧
          r.events.get? j = some (.internal (W.source e) (),state) ∧
          (r.stateAt j (.inl (W.source e))).inbox = (e,.connect tag) :: rest ∧
          inboxOccurrences W.toLinks r (W.source e) j = (b,e,.connect tag) :: inboxLabels ∧
          r.events.get? a = some (.send (W.reverse e) (.connect tag),tx) ∧
          r.events.get? b = some (.receive (W.reverse e) (.connect tag),rx) ∧
          WireOccurrenceMatch r (W.reverse e) a b ∧
          completedLevels W r h (W.source e) < tag ∧
          l = tag + 1 ∧
          ∀ z, h ≤ z → z ≤ n → completedLevels W r z i = tag := by
  dsimp only
  let e := W.reverse p
  obtain ⟨name,mode,k,d,kd,dn,u,v,labels,labeled,sent,received,ordinal,successor,plateau⟩ :=
    high_initiate_head_is_successor_on_unchanged_rank run head earlier high
  have kn := kd.trans dn
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have dst : W.target e = i := (W.target_reverse p).trans owner
  have src : W.source e = W.target p := W.source_reverse p
  have sendLevel : l = (r.stateAt k (.inl (W.source e))).level + 1 := by
    rw [src]
    exact successor
  obtain ⟨j,jk,announcement,noInstall⟩ := successor_initiate_send_has_announcement_window run sent sendLevel
  have jn := jk.trans kn
  have link := (earlier k kn).completedInitiate e l f m u sent
  have old : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) := by
    by_contra fresh
    have enough := announcement.level_le_at_fresh_completion run fresh
      (fun z zj => (earlier z (zj.trans_lt jn)).upper)
    have atSend := enough.trans (completedLevels_mono W jk (W.source e))
    rw [completedLevels_eq_of_reachable W link.reachable,dst] at atSend
    exact (not_lt_of_ge (atSend.trans (completedLevels_mono W kn.le i))) high
  obtain ⟨h,hj,fresh,first | opposite⟩ := completed_edge_has_first_service onePort old
  · have evidence := announcement
    obtain ⟨tag,rest,state,event,serviceHead,_,ready,_⟩ := evidence
    obtain ⟨b,bj,inboxLabels,rx,front,payload⟩ := inbox_head_occurrence_has_delivery W.toLinks run serviceHead
    obtain ⟨a,ab,tx,connect,connectOrdinal⟩ := receive_has_wire_occurrence run payload
    have atJ := forest.anti (branch_graph_mono W run.2 jn.le)
    obtain ⟨_,_,_,retained⟩ := reciprocal_send_tag_at_first_completion run distinct onePort
      connect (ab.trans bj) first hj fresh atJ (fun z zj => earlier z (zj.trans jn))
    have oldLevel := (metadata_preserved_without_installation run jk.le noInstall).2.1
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (s := {r.stateAt j (.inl (W.source e)) with inbox := rest})
      (ports := W.incident (W.source e)) (w := W.weight)
      (fun asleep => coreless_level_invariant.stateAt run j _
        (sleeping_core_invariant.stateAt run j _ asleep))
    have senderLeTag : (r.stateAt k (.inl (W.source e))).level ≤ tag := by
      exact (oldLevel.trans wakeLevel.symm).le.trans ready
    have retainedReceiver : completedLevels W r h i = tag := by rwa [dst] at retained
    have senderEqRank : completedLevels W r n i = (r.stateAt k (.inl (W.source e))).level := by
      rw [src]
      exact plateau n kn.le le_rfl
    have current : completedLevels W r n i = tag := le_antisymm
      (senderEqRank.trans_le senderLeTag)
      (retainedReceiver ▸ completedLevels_mono W (hj.trans jn).le i)
    have retainedThrough (z) (hz : h ≤ z) (zn : z ≤ n) : completedLevels W r z i = tag :=
      le_antisymm ((completedLevels_mono W zn i).trans_eq current)
        (retainedReceiver ▸ completedLevels_mono W hz i)
    have senderLt : completedLevels W r h (W.source e) < tag := by
      have hSuc := retainedThrough (h+1) (Nat.le_succ h) (Nat.succ_le_of_lt (hj.trans jn))
      rw [← dst,completedLevels_at_fresh_join W first fresh] at hSuc
      unfold joinedLevels joinedLevel at hSuc
      rw [ite_eq_left (Or.inr (SimpleGraph.Reachable.refl _)),retained] at hSuc
      by_contra! larger
      by_cases equal : completedLevels W r h (W.source e) = tag
      · simp [equal] at hSuc
      · simp [equal,max_eq_left larger] at hSuc
    have advertised : l = tag+1 := sendLevel.trans (congrArg (· + 1) (senderEqRank.symm.trans current))
    exact ⟨name,mode,h,j,k,d,hj,jk,kd,dn,first,fresh,announcement,noInstall,
      ⟨u,v,labels,labeled,sent,received,ordinal⟩,tag,a,b,state,rx,tx,inboxLabels,rest,
      ab,bj,event,serviceHead,front,connect,payload,connectOrdinal,senderLt,advertised,retainedThrough⟩
  · obtain ⟨oldTag,oldState,oldTail,service,oldHead,oldDone⟩ := opposite
    have sameTime : h = j := by
      obtain ⟨_,_,_,event,front,marked,_,_⟩ := announcement
      rw [W.target_reverse] at service oldHead oldDone
      rw [W.toLinks.reverse_reverse] at oldHead oldDone
      exact completed_connect_index_unique run service oldHead oldDone event front (Or.inr marked)
    exact (hj.ne sameTime).elim


end DistributedAlgorithms.GHS.Protocol

