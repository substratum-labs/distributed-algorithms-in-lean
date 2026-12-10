import DistributedAlgorithms.IOA.AsyncGHSCompletedLevelRefinement
import DistributedAlgorithms.IOA.AsyncGHSAbsorbingConnectOrder
import DistributedAlgorithms.IOA.AsyncGHSLevelSeedAncestry
import DistributedAlgorithms.IOA.AsyncGHSCompletedLevelLineage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem completion_index_unique (run : r.IsExecution (network W.toLinks))
    {e a b} (first : JoinCompletedAt W.toLinks r e a) (second : JoinCompletedAt W.toLinks r e b) :
    a = b := by
  obtain ⟨_,_,_,event,head,done⟩ := first
  obtain ⟨_,_,_,event',head',done'⟩ := second
  exact completed_connect_index_unique run event head done event' head' done'

private theorem first_opposite_completion_fresh (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e k j} (earlier : k < j) (first : JoinCompletedAt W.toLinks r e k)
    (second : JoinCompletedAt W.toLinks r (W.reverse e) j) :
    ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) := by
  rintro (⟨p,src,dst,h,hk,old⟩ | ⟨p,src,dst,h,hk,old⟩)
  · have same : p = e := onePort src dst
    subst p
    exact (Nat.ne_of_lt hk) (completion_index_unique run old first)
  · have same : p = W.reverse e :=
      onePort (src.trans (W.source_reverse e).symm) (dst.trans (W.target_reverse e).symm)
    subst p
    exact (Nat.ne_of_lt (hk.trans earlier)) (completion_index_unique run old second)

private theorem live_wake_retains_level (run : r.IsExecution (network W.toLinks))
    {i : Node} {k : Nat} (tail : List (Port × Packet)) :
    (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level =
      (r.stateAt k (.inl i)).level :=
  wake_keeps_level_of_sleep_zero fun asleep =>
    coreless_level_invariant.stateAt run k i (sleeping_core_invariant.stateAt run k i asleep)

omit [DecidableEq Node] [DecidableEq Port] in
private theorem levels_ordered_in_prefix {a b n : Nat} {i : Node}
    (ab : a ≤ b) (bn : b ≤ n)
    (noDrop : ∀ h < n, ∀ v, (r.stateAt h (.inl v)).level ≤ (r.stateAt (h+1) (.inl v)).level) :
    (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
  induction ab with
  | refl => exact le_rfl
  | @step h ah ih =>
    exact (ih ((Nat.le_succ h).trans bn)).trans
      (noDrop h (Nat.lt_of_lt_of_le (Nat.lt_succ_self h) bn) i)

private theorem seed_ancestry_stays_on_source_side
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {e j b x threshold}
    (path : LevelSeedAncestry W.toLinks r threshold b x)
    (included : b ≤ j)
    (linked : InitiatesUseCompletedLinks W r j)
    (separate : ¬ ((CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}).Reachable
      (W.source e) (W.target e))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (noBack : ∀ {a d h l f mode u v labels}, h < j → a < d → d < h →
      r.events.get? a = some (.send (W.reverse e) (.initiate l f mode),u) →
      r.events.get? d = some (.receive (W.reverse e) (.initiate l f mode),v) →
      WireOccurrenceMatch r (W.reverse e) a d →
      inboxDeliveryLabels W.toLinks r (W.target (W.reverse e)) h = d :: labels → False)
    (side : ((CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}).Reachable
      x (W.source e)) :
    ∃ p s, s < b ∧ CoreAnnouncementAt W.toLinks r p s threshold ∧
      ((CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}).Reachable
        (W.source p) (W.source e) ∧
      ((CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}).Reachable
        (W.target p) (W.source e) := by
  let cut := (CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}
  have step {p a d h l f mode u v labels} (hj : h+1 ≤ j) (ad : a < d) (dh : d < h)
      (sent : r.events.get? a = some (.send p (.initiate l f mode),u))
      (received : r.events.get? d = some (.receive p (.initiate l f mode),v))
      (wire : WireOccurrenceMatch r p a d)
      (head : inboxDeliveryLabels W.toLinks r (W.target p) h = d :: labels)
      (toSource : cut.Reachable (W.target p) (W.source e)) :
      cut.Reachable (W.source p) (W.source e) := by
    have before := ad.trans (dh.trans (show h < j from hj))
    have edge := completed_join_graph_mono W before.le (linked a before p l f mode u sent)
    have retained : cut.Adj (W.source p) (W.target p) := by
      apply deleteEdges_adj.mpr ⟨edge,?_⟩
      intro removed
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨src,dst⟩ | ⟨src,dst⟩
      · have same : p = e := onePort src dst
        subst p
        exact separate toSource.symm
      · have same : p = W.reverse e :=
          onePort (src.trans (W.source_reverse e).symm) (dst.trans (W.target_reverse e).symm)
        subst p
        exact noBack hj ad dh sent received wire head
    exact retained.reachable.trans toSource
  induction path with
  | @seed p s a d h _ _ _ _ _ _ _ sa ad dh announcement sent received wire _ _ labels =>
    exact ⟨p,s,sa.trans (ad.trans (dh.trans (Nat.lt_succ_self h))),announcement,
      step included ad dh sent received wire labels side,side⟩
  | @forward p prior a d h _ _ _ _ _ _ _ _ _ ready ad dh _ sent received wire _ _ labels ih =>
    have reaches := step included ad dh sent received wire labels side
    have bounds := ready.trans (ad.le.trans (dh.le.trans (Nat.le_succ h)))
    obtain ⟨q,s,earlier,announcement,fromSeed,toSeed⟩ := ih (bounds.trans included) reaches
    exact ⟨q,s,earlier.trans_le bounds,announcement,fromSeed,toSeed⟩

/-- Without an earlier level drop, a first excessive installation has an
independent threshold crossing at its announcing process. This process's
old completed fragment was below the threshold at the earlier absorption;
the crossing occurs after the absorption and arrives on a different port.
The originating successor lies on the announcing side of the deleted link. -/
theorem first_completed_level_excess_has_off_link_threshold_crossing
    (run : r.IsExecution (network W.toLinks)) {n i}
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (bounded : ∀ h ≤ n, ∀ v, (r.stateAt h (.inl v)).level ≤ completedLevels W r h v)
    (linked : InitiatesUseCompletedLinks W r (n+1))
    (noDrop : ∀ h < n, ∀ v, (r.stateAt h (.inl v)).level ≤ (r.stateAt (h+1) (.inl v)).level)
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    let threshold := completedLevels W r (n+1) i
    ∃ e k j m p f mode t tail, k ≤ m ∧ m < j ∧ j < n ∧ W.target e = i ∧
      CoreAnnouncementAt W.toLinks r e j (threshold+1) ∧
      (r.stateAt k (.inl i)).level = threshold ∧
      completedLevels W r k (W.source e) < threshold ∧ p ≠ e ∧
      r.events.get? m = some (.internal (W.source e) (),t) ∧
      (r.stateAt m (.inl (W.source e))).inbox = (p,.initiate threshold f mode) :: tail ∧
      (r.stateAt m (.inl (W.source e))).level < threshold ∧
      (t (.inl (W.source e))).level = threshold ∧
      let cut := (CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}
      ∃ q s, s < j ∧ CoreAnnouncementAt W.toLinks r q s threshold ∧
        cut.Reachable (W.source q) (W.source e) ∧ cut.Reachable (W.target q) (W.source e) ∧
        (k ≤ s ∨ (CompletedJoinGraph W r s).Adj (W.source q) (W.target q)) := by
  let level := completedLevels W r (n+1) i
  rcases first_completed_level_excess_requires_absorption_or_drop run onePort distinct forest
      bounded linked excess with ⟨h,hn,v,drop⟩ |
    ⟨e,k,j,l,oldTag,oldTail,t,kj,jn,dst,announcement,above,oldEvent,oldHead,oldLower⟩
  · exact ((Nat.not_lt_of_ge (noDrop h hn v)) drop).elim
  have kn := kj.trans jn
  rw [live_wake_retains_level run] at oldLower
  have complete : JoinCompletedAt W.toLinks r e k :=
    ⟨oldTag,t,oldTail,oldEvent,oldHead,Or.inl (by rwa [live_wake_retains_level run])⟩
  have ann := announcement
  obtain ⟨tag,annTail,u,event,head,marked,ready,successor⟩ := ann
  have reverseComplete : JoinCompletedAt W.toLinks r (W.reverse e) j := by
    refine ⟨tag,?_⟩
    simpa only [W.target_reverse,W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source e) e tag j from
        ⟨u,annTail,event,head,Or.inr marked⟩)
  have missing := first_opposite_completion_fresh run onePort kj complete reverseComplete
  rw [live_wake_retains_level run] at ready successor
  obtain ⟨_,a,_,v,remote,tagAtSend,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  have reverseBefore : a < k :=
    connect_send_precedes_strict_absorption_on_port run remote
      (by rw [W.source_reverse]; exact oldEvent)
      (by rw [W.source_reverse]; exact oldHead)
      (by rw [W.source_reverse]; exact oldLower)
  have tagBound := levels_ordered_in_prefix (i := W.target e) reverseBefore.le kn.le noDrop
  rw [tagAtSend] at tagBound
  have receiverBound : (r.stateAt k (.inl (W.target e))).level ≤ level := by
    calc
      _ ≤ completedLevels W r k (W.target e) := bounded k kn.le _
      _ ≤ completedLevels W r (n+1) (W.target e) :=
        completedLevels_mono W (kn.le.trans (Nat.le_succ n)) _
      _ = level := congrArg (completedLevels W r (n+1)) dst
  have announcingLevel : (r.stateAt j (.inl (W.source e))).level = level := by
    have upper := ready.trans (tagBound.trans receiverBound)
    have lower : level < l := above
    omega
  have receiverLevel : (r.stateAt k (.inl (W.target e))).level = level :=
    le_antisymm receiverBound (announcingLevel.symm.le.trans (ready.trans tagBound))
  have atReceiver : level ≤ completedLevels W r k (W.target e) :=
    receiverLevel ▸ bounded k kn.le (W.target e)
  have atSource : completedLevels W r k (W.source e) < level := by
    by_contra! atLeast
    have grown := successor_le_completedLevel_at_fresh_join W complete missing atLeast atReceiver
    have final := grown.trans (completedLevels_mono W (Nat.succ_le_succ kn.le) (W.target e))
    rw [dst] at final
    exact (Nat.not_succ_le_self level) final
  have below := (bounded k kn.le (W.source e)).trans_lt atSource
  obtain ⟨m,km,mj,belowM,s,p,l',f,mode,tail,eventM,headM,post,atLeast⟩ :=
    level_threshold_crossing_has_initiate run kj.le below announcingLevel.ge
  have afterState : r.stateAt (m+1) = s := by simp only [Path.stateAt,eventM]
  have upperAtM := levels_ordered_in_prefix (i := W.source e)
    (show m+1 ≤ j from mj) jn.le noDrop
  rw [afterState,post,announcingLevel] at upperAtM
  have exactLevel := le_antisymm upperAtM atLeast
  rw [exactLevel] at headM post
  have linkedEarlier : InitiatesUseCompletedLinks W r j :=
    fun a before => linked a (before.trans (jn.trans (Nat.lt_succ_self n)))
  have noBack {b d h l' f' mode' u v labels} (hj : h < j) (bd : b < d) (dh : d < h)
      (sent : r.events.get? b = some (.send (W.reverse e) (.initiate l' f' mode'),u))
      (recv : r.events.get? d = some (.receive (W.reverse e) (.initiate l' f' mode'),v))
      (wire : WireOccurrenceMatch r (W.reverse e) b d)
      (label : inboxDeliveryLabels W.toLinks r (W.target (W.reverse e)) h = d :: labels) : False := by
    have good := linkedEarlier b (bd.trans (dh.trans hj)) (W.reverse e) l' f' mode' u sent
    have bk : k < b := by
      by_contra! le
      have old := completed_join_graph_mono W le good
      have reverseEdge : (CompletedJoinGraph W r k).Adj (W.target e) (W.source e) := by
        simpa only [W.source_reverse,W.target_reverse] using old
      exact missing reverseEdge.symm
    have noCross := reciprocal_announcement_precedes_post_absorption_delivery_head run
      (p := W.reverse e)
      (by rw [W.source_reverse]; exact oldEvent)
      (by rw [W.source_reverse]; exact oldHead)
      (by rw [W.source_reverse]; exact oldLower)
      (by rw [W.reverse_reverse]; exact announcement)
      bk bd dh recv wire label
    exact (Nat.not_lt_of_ge hj.le) noCross
  have different : p ≠ e := by
    intro same
    subst p
    obtain ⟨d,dm,labels,v,front,recv⟩ := inbox_head_occurrence_has_delivery W.toLinks run headM
    obtain ⟨b,bd,u,sent,wire⟩ := receive_has_wire_occurrence run recv
    have label : inboxDeliveryLabels W.toLinks r (W.target (W.reverse e)) m =
        d :: labels.map Prod.fst := by
      rw [W.target_reverse]
      simp [inboxDeliveryLabels,front]
    exact noBack mj bd dm sent recv wire label
  have cutEdge : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,k,kj,complete⟩
  have prefixForest := forest.anti (branch_graph_mono W run.2 jn.le)
  have acyclic := prefixForest.anti (completed_join_graph_le_branch W run j)
  have separate := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acyclic) cutEdge)
  obtain ⟨b,bj,ancestry⟩ := level_at_least_has_seed_ancestry run (Nat.zero_lt_of_lt atSource)
    j (W.source e) announcingLevel.ge
  obtain ⟨q,seedTime,sb,seed,fromSeed,toSeed⟩ := seed_ancestry_stays_on_source_side W ancestry bj
    linkedEarlier separate onePort (@noBack) (Reachable.refl _)
  have noGrowth : completedLevels W r j (W.target e) ≤ level :=
    (completedLevels_mono W (jn.le.trans (Nat.le_succ n)) (W.target e)).trans
      (congrArg (completedLevels W r (n+1)) dst).le
  have timing : k ≤ seedTime ∨
      (CompletedJoinGraph W r seedTime).Adj (W.source q) (W.target q) := by
    classical
    by_cases seedFresh : (CompletedJoinGraph W r seedTime).Adj (W.source q) (W.target q)
    · exact Or.inr seedFresh
    · exact Or.inl (fresh_threshold_announcement_on_sending_side_is_later W run kj complete missing
        prefixForest atReceiver noGrowth seed seedFresh fromSeed (fun h hk => bounded h (hk.trans kn.le)))
  refine ⟨e,k,j,m,p,f,mode,s,tail,km,mj,jn,dst,?_,?_,atSource,different,eventM,headM,belowM,post,
    q,seedTime,sb.trans_le bj,seed,fromSeed,toSeed,timing⟩
  · have announced : l = level+1 := successor.trans (congrArg (·+1) announcingLevel)
    rwa [announced] at announcement
  · rwa [dst] at receiverLevel


end DistributedAlgorithms.GHS.Protocol

