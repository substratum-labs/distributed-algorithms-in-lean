import DistributedAlgorithms.IOA.AsyncGHSHighInitiateAnnouncement
import DistributedAlgorithms.IOA.AsyncGHSAbsorptionLevelExcursion

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If the first completion absorbed a lower installed level, the
later announcer reached the retained rank on a different port before
it served the reciprocal Connect. This uses the certified upper bound
on that interval, without a monotonicity assumption on installed levels. -/
theorem high_initiate_strict_first_service_requires_off_link_installation
    (run : r.IsExecution (network W.toLinks))
    {n i p e l f m tail h j tag}
    (highHead : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (port : e = W.reverse p)
    (old : h < j) (jn : j < n)
    (first : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (announcement : CoreAnnouncementAt W.toLinks r e j l)
    (successor : l = tag+1)
    (lowerRank : completedLevels W r h (W.source e) < tag)
    (retained : ∀ z, h ≤ z → z ≤ n → completedLevels W r z i = tag)
    (earlier : ∀ z < n, BoundaryCertificate W r z)
    (absorbed : ∃ oldTag u rest,
      r.events.get? h = some (.internal (W.target e) (),u) ∧
      (r.stateAt h (.inl (W.target e))).inbox = (W.reverse e,.connect oldTag) :: rest ∧
      oldTag < (r.stateAt h (.inl (W.target e))).level) :
    ∃ b q core mode u rest, h ≤ b ∧ b < j ∧ q ≠ e ∧
      r.events.get? b = some (.internal (W.source e) (),u) ∧
      (r.stateAt b (.inl (W.source e))).inbox = (q,.initiate tag core mode) :: rest ∧
      (r.stateAt b (.inl (W.source e))).level < tag ∧
      (u (.inl (W.source e))).level = tag := by
  have owner := (inbox_packet_has_receive run n (highHead ▸ List.mem_cons_self ..)).1
  have dst : W.target e = i := by rw [port,W.target_reverse,owner]
  have hn := old.trans jn
  have beforeLevel := (earlier h hn).upper (W.source e)
  have atJ : (r.stateAt j (.inl (W.source e))).level = tag := by
    obtain ⟨_,rest,_,_,_,_,_,announced⟩ := announcement
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (s := {r.stateAt j (.inl (W.source e)) with inbox := rest})
      (ports := W.incident (W.source e)) (w := W.weight)
      (fun asleep => coreless_level_invariant.stateAt run j _
        (sleeping_core_invariant.stateAt run j _ asleep))
    rw [wakeLevel] at announced
    change l = (r.stateAt j (.inl (W.source e))).level + 1 at announced
    omega
  obtain ⟨b,hb,bj,below,u,q,newTag,core,mode,rest,event,head,installed,atLeast⟩ :=
    level_threshold_crossing_has_initiate run old.le (beforeLevel.trans_lt lowerRank) atJ.ge
  have post := show r.stateAt (b+1) = u by simp only [Path.stateAt,event]
  have connected : (CompletedJoinGraph W r (b+1)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,h,Nat.lt_succ_of_le hb,first⟩
  have bound := (earlier (b+1) ((Nat.succ_le_of_lt bj).trans_lt jn)).upper (W.source e)
  rw [post,installed,completedLevels_eq_of_reachable W connected.reachable,dst,
    retained (b+1) (hb.trans (Nat.le_succ b)) (by omega)] at bound
  have actual : newTag = tag := le_antisymm bound atLeast
  rw [actual] at head installed
  have different : q ≠ e := by
    intro equal
    subst q
    obtain ⟨oldTag,oldState,oldTail,oldEvent,oldHead,strict⟩ := absorbed
    obtain ⟨d,db,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨a,ad,t,sent,ordinal⟩ := receive_has_wire_occurrence run received
    have an := ad.trans (db.trans (bj.trans jn))
    have edge := (earlier a an).completedInitiate (W.reverse e) tag core mode t sent
    have ha : h < a := by
      by_contra! ah
      have earlierEdge := completed_join_graph_mono W ah edge
      rw [W.source_reverse,W.target_reverse] at earlierEdge
      exact fresh earlierEdge.symm
    have headLabel : inboxDeliveryLabels W.toLinks r (W.target (W.reverse e)) b =
        d :: labels.map Prod.fst := by
      rw [W.target_reverse]
      simp [inboxDeliveryLabels,labeled]
    have before := reciprocal_announcement_precedes_post_absorption_delivery_head run
      (p := W.reverse e)
      (by rw [W.source_reverse]; exact oldEvent)
      (by rw [W.source_reverse]; exact oldHead)
      (by rw [W.source_reverse]; exact strict)
      (by rw [W.reverse_reverse]; exact announcement)
      ha ad db received ordinal headLabel
    exact (not_lt_of_ge bj.le) before
  exact ⟨b,q,core,mode,u,rest,hb,bj,different,event,head,below,installed⟩

/-- A high Initiate requires either a lagging receiver at the first
completion and an earlier drop, or an intervening threshold
installation on another port. In the latter case the first service is
strict absorption, and its reciprocal Connect had already been sent. -/
theorem high_initiate_requires_lag_and_drop_or_off_link_installation
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f m tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (high : completedLevels W r n i < l) :
    let e := W.reverse p
    ∃ h j tag, h < j ∧ j < n ∧
      l = tag + 1 ∧ (∀ z, h ≤ z → z ≤ n → completedLevels W r z i = tag) ∧
      completedLevels W r h (W.source e) < tag ∧
      CoreAnnouncementAt W.toLinks r e j l ∧
      ∃ cert : CertifiedOverlapConnect W r e h, cert.tag < tag ∧
        (((r.stateAt h (.inl i)).level < tag ∧
          ∃ z < n, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
          ∃ a tx b q core mode u rest, cert.tag < (r.stateAt h (.inl i)).level ∧
            a < h ∧ h ≤ b ∧ b < j ∧ q ≠ e ∧
            r.events.get? a = some (.send (W.reverse e) (.connect tag),tx) ∧
            r.events.get? b = some (.internal (W.source e) (),u) ∧
            (r.stateAt b (.inl (W.source e))).inbox = (q,.initiate tag core mode) :: rest ∧
            (r.stateAt b (.inl (W.source e))).level < tag ∧
            (u (.inl (W.source e))).level = tag) := by
  dsimp only
  let e := W.reverse p
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have dst : W.target e = i := (W.target_reverse p).trans owner
  obtain ⟨_,_,h,j,k,d,hj,jk,kd,dn,first,fresh,announcement,_,_,tag,a,_,_,_,tx,_,_,
    _,_,_,_,_,sent,_,_,lowerRank,successor,retained⟩ :=
    high_initiate_has_reciprocal_retained_rank run distinct onePort head forest earlier high
  have jn := jk.trans (kd.trans dn)
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort (hj.trans jn)
    first fresh forest earlier
  refine ⟨h,j,tag,hj,jn,successor,retained,lowerRank,announcement,cert,
    cert.serviceRank.trans_lt lowerRank,?_⟩
  by_cases strict : cert.tag < (r.stateAt h (.inl (W.target e))).level
  · have before : a < h := connect_send_precedes_strict_absorption_on_port run sent
      (by rw [W.source_reverse]; exact cert.service)
      (by rw [W.source_reverse]; exact cert.head)
      (by rw [W.source_reverse]; exact strict)
    obtain ⟨b,q,core,mode,u,rest,hb,bj,other,event,front,below,installed⟩ :=
      high_initiate_strict_first_service_requires_off_link_installation run head rfl hj jn
        first fresh announcement successor lowerRank retained earlier
        ⟨cert.tag,cert.serviceState,cert.tail,cert.service,cert.head,strict⟩
    exact Or.inr ⟨a,tx,b,q,core,mode,u,rest,by rwa [← dst],before,hb,bj,other,
      sent,event,front,below,installed⟩
  · have levelLe := Nat.le_of_not_gt strict
    have lag := levelLe.trans_lt (cert.serviceRank.trans_lt lowerRank)
    have lagAtReceiver : (r.stateAt h (.inl i)).level < tag := by rwa [← dst]
    refine Or.inl ⟨lagAtReceiver,?_⟩
    obtain ⟨request,oldState,oldTail,oldEvent,oldHead,done⟩ := first
    have sameTag : request = cert.tag :=
      (Prod.mk.inj (List.cons.inj (oldHead.symm.trans cert.head)).1).2 |> Packet.connect.inj
    subst request
    let before := (r.stateAt h (.inl (W.target e))).level
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (s := {r.stateAt h (.inl (W.target e)) with inbox := oldTail})
      (ports := W.incident (W.target e)) (w := W.weight)
      (fun asleep => coreless_level_invariant.stateAt run h _
        (sleeping_core_invariant.stateAt run h _ asleep))
    have wokenLe : (wake (W.incident (W.target e)) W.weight
        {r.stateAt h (.inl (W.target e)) with inbox := oldTail}).level ≤ cert.tag :=
      wakeLevel.trans_le levelLe
    have early : CoreAnnouncementAt W.toLinks r (W.reverse e) h (before+1) := by
      unfold CoreAnnouncementAt
      rw [W.source_reverse]
      exact ⟨cert.tag,oldTail,oldState,oldEvent,oldHead,
        done.resolve_left (not_lt_of_ge wokenLe),wokenLe,congrArg (· + 1) wakeLevel.symm⟩
    have unequal : l ≠ before+1 := by
      rw [successor]
      change (r.stateAt h (.inl (W.target e))).level < tag at lag
      dsimp [before]
      omega
    exact unequal_reciprocal_announcements_require_level_drop W run distinct onePort
      announcement early jn (hj.trans jn) unequal forest
      (fun z zn => (earlier z zn).completedInitiate)


end DistributedAlgorithms.GHS.Protocol

