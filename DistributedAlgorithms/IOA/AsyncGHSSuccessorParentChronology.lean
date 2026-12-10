import DistributedAlgorithms.IOA.AsyncGHSFirstUncountedDebit
import DistributedAlgorithms.IOA.AsyncGHSRetriedConnectReply
import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A successor request on a nonrejected direction has an actual reverse
Initiate from its peer, physically sent before the peer installs this
request. The earlier Connect completion can be a merge or absorption. -/
theorem ReportDebitOccurrence.successor_has_peer_exchange_before_installation
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1) :
    ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
      NoInstallation r (W.source debit.port) a epoch.requestSend ∧
      ∃ b < epoch.installation, ∃ l f mode v,
        r.events.get? b = some (.send (W.reverse debit.port) (.initiate l f mode),v) ∧
        ∃ c < b, ∃ tag t, r.events.get? c = some (.send debit.port (.connect tag),t) := by
  obtain ⟨a,earlier,announcement,stable⟩ :=
    successor_initiate_send_has_announcement_window run epoch.sendEvent successor
  have an := earlier.trans (epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
    (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService))))
  have beforeForest := forest.anti (branch_graph_mono W run.2 an.le)
  have beforeGood : InitiatesUseCompletedLinks W r a := fun k past => good k (past.trans an)
  refine ⟨a,earlier,announcement,stable,?_⟩
  rcases announcement.prestate_cases run with branch | ⟨rejected,_⟩ | ⟨_,asleep,_,_⟩
  · obtain ⟨c,prior,tag,t,forward⟩ := announcement.branch_prestate_has_earlier_connect run branch
    obtain ⟨k,tail,u,event,head,_,_,_⟩ := announcement
    obtain ⟨_,b,reverseBefore,v,reverse,_,_⟩ :=
      inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
    obtain ⟨j,installed,l,rest,w,handler,front,complete⟩ :=
      debit.earlier_connect_completed_service_with_reverse_mark epoch run forward
        (prior.trans earlier) reverse (reverseBefore.trans (earlier.trans epoch.beforeDelivery))
    obtain ⟨b,early,l',f,mode,v,sent,c,cb,w,connected⟩ :=
      debit.completed_peer_connect_exchange_before_installation epoch run installed handler front complete
    exact ⟨b,early,l',f,mode,v,sent,c,cb,l,w,connected⟩
  · exact (announcement.not_rejected_of_completed_initiates W run distinct onePort
      beforeForest beforeGood rejected).elim
  · obtain ⟨j,installed,t,tag,tail,service,head,_⟩ :=
      debit.sleeping_successor_service_cases epoch run announcement earlier asleep
    obtain ⟨b,early,l,f,mode,v,sent,c,cb,w,connected⟩ :=
      debit.completed_peer_connect_exchange_before_installation epoch run installed service head
        (announcement.sleeping_peer_connect_ready run asleep head)
    exact ⟨b,early,l,f,mode,v,sent,c,cb,tag,w,connected⟩

/-- A successor request on a nonrejected direction has an actual reverse
Initiate from its peer, physically sent before the peer installs this
request. The earlier Connect completion can be a merge or absorption. -/
theorem ReportDebitOccurrence.successor_has_peer_reply_before_installation
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1) :
    ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
      NoInstallation r (W.source debit.port) a epoch.requestSend ∧
      ∃ b < epoch.installation, ∃ l f mode v,
        r.events.get? b = some (.send (W.reverse debit.port) (.initiate l f mode),v) := by
  obtain ⟨a,earlier,announcement,stable,b,installed,l,f,mode,v,sent,_⟩ :=
    debit.successor_has_peer_exchange_before_installation W run distinct onePort epoch forest good successor
  exact ⟨a,earlier,announcement,stable,b,installed,l,f,mode,v,sent⟩

/-- A reverse Initiate preceding the reported search installs the old
parent on the debit port. The current parent has a later exact physical
installation on another port. If that replacement predates the outgoing
successor send, it even predates the announcement that staged it, and
the debiter remains below the advertised level at
the debit boundary. -/
theorem ReportDebitOccurrence.peer_reply_forces_exact_parent_chronology
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G))
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (G.source debit.port))).level + 1)
    {a : Nat} (noInstall : NoInstallation r (G.source debit.port) a epoch.requestSend)
    {b l f mode v} (sent : r.events.get? b = some (.send (G.reverse debit.port) (.initiate l f mode),v))
    (beforeInstallation : b < epoch.installation) :
    ∃ d j t tail,
      b < d ∧ d < debit.deliveredAt ∧ d < j ∧
      r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail ∧
      ∃ q, G.source q = i ∧ q ≠ debit.port ∧
        ∃ replacement : ParentInstallation G r n q,
          j < replacement.installation ∧
          ((replacement.installation < a ∧
            (r.stateAt n (.inl i)).level + 1 = epoch.level) ∨
           epoch.requestSend < replacement.installation) := by
  obtain ⟨d,j,k,q,t,u,tail,rest,l',f',m',bd,dd,dj,jk,kn,different,oldService,oldHead,
    latestService,latestHead,parent⟩ :=
    debit.earlier_peer_initiate_requires_later_parent run sent (beforeInstallation.trans epoch.beforeReport)
  have owner := (inbox_packet_has_receive run k (latestHead ▸ List.mem_cons_self ..)).1
  have parentAtPort : (r.stateAt n (.inl (G.source q))).parent = some q := by rwa [owner]
  obtain ⟨replacement⟩ := latest_parent_has_precise_initiate run parentAtPort
  have replacementAtLeast : k ≤ replacement.installation := by
    by_contra! earlier
    have event := latestService
    have head := latestHead
    rw [← owner] at event head
    exact replacement.epoch k earlier kn u q l' f' m' rest event head
  have later := jk.trans_le replacementAtLeast
  refine ⟨d,j,t,tail,bd,dd,dj,oldService,oldHead,q,owner,different,replacement,later,?_⟩
  have entry : (debit.deliveredAt,debit.port,.report debit.value) ∈ inboxOccurrences G r i n :=
    debit.head ▸ List.mem_cons_self ..
  obtain ⟨_,_,_,receivedBy⟩ := inbox_occurrence_label_is_delivery G entry
  have source : G.source debit.port = i := (G.target_reverse _).symm.trans receivedBy
  rcases lt_trichotomy replacement.installation epoch.requestSend with early | same | late
  · have dn := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
      (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
    have steady := (metadata_preserved_without_installation run (i := G.source q) dn.le
      (fun h lower upper => replacement.epoch h (early.trans_le lower) upper)).2.1
    rw [owner] at steady
    rw [source] at successor
    have beforeStage : replacement.installation < a := by
      by_contra! later
      obtain ⟨u,level,core,mode,rest,service,head⟩ := replacement.actual
      rw [owner,← source] at service head
      exact noInstall replacement.installation later early u q level core mode rest service head
    exact Or.inl ⟨beforeStage,(congrArg (· + 1) steady).trans successor.symm⟩
  · obtain ⟨u,l,f,m,rest,service,head⟩ := replacement.actual
    have conflict := congrArg Prod.fst (Option.some.inj ((same ▸ service).symm.trans epoch.sendEvent))
    cases conflict
  · exact Or.inr late

/-- A successor Report debit has a reverse reply followed by a physically
installed replacement parent. Removing the old completed link separates
the old parent's neighbor from the replacement parent's neighbor. -/
theorem ReportDebitOccurrence.successor_debit_has_parent_cut_and_chronology
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1) :
    let H := CompletedJoinGraph W r n
    let cut := H.deleteEdges {s(W.source debit.port,W.target debit.port)}
    ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
      ∃ b < epoch.installation, ∃ l f mode v,
        r.events.get? b = some (.send (W.reverse debit.port) (.initiate l f mode),v) ∧
        ∃ d j t tail, b < d ∧ d < debit.deliveredAt ∧ d < j ∧
          r.events.get? j = some (.internal i (),t) ∧
          (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail ∧
          ∃ q, W.source q = i ∧ q ≠ debit.port ∧
            ∃ replacement : ParentInstallation W.toLinks r n q,
              j < replacement.installation ∧
              ((replacement.installation < a ∧ (r.stateAt n (.inl i)).level + 1 = epoch.level) ∨
                epoch.requestSend < replacement.installation) ∧
              cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) := by
  obtain ⟨a,earlier,announcement,steady,b,installed,l,f,mode,v,sent⟩ :=
    debit.successor_has_peer_reply_before_installation W run distinct onePort epoch forest good successor
  obtain ⟨d,j,t,tail,bd,dd,dj,oldService,oldHead,q,owner,different,replacement,ordered,timing⟩ :=
    debit.peer_reply_forces_exact_parent_chronology epoch run successor steady sent installed
  let H := CompletedJoinGraph W r n
  let cut := H.deleteEdges {s(W.source debit.port,W.target debit.port)}
  have requestBefore := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
    (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
  have oldEdge : H.Adj (W.source debit.port) (W.target debit.port) :=
    completed_join_graph_mono W requestBefore.le
      (good _ requestBefore _ _ _ _ _ epoch.sendEvent)
  have parentBefore := replacement.sendBeforeInstallation.trans replacement.installedBeforeObservation
  have opposite := completed_join_graph_mono W parentBefore.le
    (good _ parentBefore _ _ _ _ _ replacement.sent)
  have newEdge : H.Adj (W.source q) (W.target q) := by
    rw [W.source_reverse,W.target_reverse] at opposite
    exact opposite.symm
  have oldSource := (inbox_packet_has_receive run j (oldHead ▸ List.mem_cons_self ..)).1
  have newUnremoved : cut.Adj i (W.target q) := by
    rw [← owner]
    apply deleteEdges_adj.mpr ⟨newEdge,?_⟩
    intro same
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp same) with ⟨_,target⟩ | ⟨source,_⟩
    · exact different (onePort (owner.trans oldSource.symm) target)
    · exact oldEdge.ne (oldSource.trans (owner.symm.trans source))
  have separate : ¬ cut.Reachable (W.source debit.port) (W.target debit.port) :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp
      (forest.anti (completed_join_graph_le_branch W run n))) oldEdge)
  have separated : ¬ cut.Reachable (W.target debit.port) (W.target q) := by
    intro path
    apply separate
    rw [oldSource]
    exact newUnremoved.reachable.trans path.symm
  exact ⟨a,earlier,announcement,b,installed,l,f,mode,v,sent,d,j,t,tail,bd,dd,dj,
    oldService,oldHead,q,owner,different,replacement,ordered,timing,newUnremoved,separated⟩

/-- If an earlier replacement parent kept the successor link's core
name at a lower level, the lower-level seed must be a distinct physical
announcement in the reverse direction. It predates the successor
announcement if the replacement does. -/
theorem earlier_replacement_same_core_requires_lower_reverse_announcement
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a n q p level} (announcement : CoreAnnouncementAt W.toLinks r p a level)
    (replacement : ParentInstallation W.toLinks r n q)
    (earlier : replacement.installation < a) (before : a ≤ n)
    (named : replacement.core = W.weight p)
    (below : (r.stateAt n (.inl (W.source q))).level < level) :
    ∃ j < a, CoreAnnouncementAt W.toLinks r (W.reverse p) j
      (r.stateAt n (.inl (W.source q))).level := by
  have stable := metadata_preserved_without_installation run (i := W.source q) before
    (fun k lower upper => replacement.epoch k (earlier.trans_le lower) upper)
  have current : (r.stateAt a (.inl (W.source q))).core = some (W.weight p) :=
    stable.1.symm.trans (replacement.coreAtObservation.trans (congrArg some named))
  obtain ⟨e,j,prior,weight,seed⟩ := (stored_core_has_seed run current).has_announcement
  have edge (port : Port) : s(W.source port,W.target port) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨port,rfl,rfl⟩
  have same : s(W.source e,W.target e) = s(W.source p,W.target p) := by
    apply distinct (edge e) (edge p)
    rw [← W.correct_weight,← W.correct_weight,weight]
  rw [← stable.2.1] at seed
  rcases Sym2.eq_iff.mp same with ⟨source,target⟩ | ⟨source,target⟩
  · have port := onePort source target
    subst e
    exact (below.ne (seed.unique run announcement).2).elim
  · have port : e = W.reverse p :=
      onePort (source.trans (W.source_reverse p).symm) (target.trans (W.target_reverse p).symm)
    subst e
    exact ⟨j,prior,seed⟩

/-- On a prefix with completed-link Initiates and an acyclic Branch
graph, unequal reciprocal announcements force a real local level drop.
A rejected announcement is already excluded by the graph premises. -/
theorem unequal_reciprocal_announcements_require_level_drop
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p j k low high} (first : CoreAnnouncementAt W.toLinks r p j low)
    (second : CoreAnnouncementAt W.toLinks r (W.reverse p) k high)
    (jBefore : j < n) (kBefore : k < n) (different : low ≠ high)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (good : InitiatesUseCompletedLinks W r n) :
    ∃ h < n, ∃ i, (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level := by
  by_contra! noDrop
  have impossible {p j k low high}
      (lower : CoreAnnouncementAt W.toLinks r p j low)
      (higher : CoreAnnouncementAt W.toLinks r (W.reverse p) k high)
      (earlier : j < n) (less : low < high) : False := by
    obtain ⟨_,_,_,u,_,_,event,_,rejected,_,_,_,_⟩ :=
      unequal_reciprocal_announcements_require_late_rejected_connect run lower higher earlier noDrop less
    have beforeForest := forest.anti (branch_graph_mono W run.2 earlier.le)
    have beforeGood : InitiatesUseCompletedLinks W r j := fun h past => good h (past.trans earlier)
    have nonrejected := lower.not_rejected_of_completed_initiates W run distinct onePort beforeForest beforeGood
    obtain ⟨tag,tail,t,service,head,marked,ready,_⟩ := lower
    have equal : t = u := congrArg Prod.snd (Option.some.inj (service.symm.trans event))
    subst u
    have effect := service_head_effect run.2 service head
    simp only [dispatch,receiveConnect,ite_eq_right (Nat.not_lt_of_ge ready),
      ite_eq_right marked] at effect
    rw [effect] at rejected
    exact nonrejected (wake_rejected_was_rejected (W.incident (W.source p)) W.weight
      {r.stateAt j (.inl (W.source p)) with inbox := tail} p rejected)
  rcases lt_or_gt_of_ne different with less | greater
  · exact impossible first second jBefore less
  · have reversed : CoreAnnouncementAt W.toLinks r (W.reverse (W.reverse p)) j low := by
      rw [W.reverse_reverse]
      exact first
    exact impossible second reversed kBefore greater

/-- Every physical successor announcement preserves every process's
level across its service event. -/
theorem CoreAnnouncementAt.level_at_next
    {a p l} (announcement : CoreAnnouncementAt G r p a l) (run : r.IsExecution (network G))
    (i : Node) : (r.stateAt (a+1) (.inl i)).level = (r.stateAt a (.inl i)).level := by
  obtain ⟨tag,tail,t,service,head,_,_,_⟩ := announcement
  have stable : NoInstallation r i a (a+1) := by
    intro h lower upper u e level f mode rest event front
    have same : h = a := Nat.le_antisymm (Nat.le_of_lt_succ upper) lower
    subst h
    have action := congrArg Prod.fst (Option.some.inj (event.symm.trans service))
    obtain ⟨actor,_⟩ := PointToPoint.Action.internal.inj action
    rw [actor] at front
    exact Packet.noConfusion (congrArg Prod.snd (List.cons.inj (front.symm.trans head)).1)
  exact (metadata_preserved_without_installation run (Nat.le_succ a) stable).2.1

/-- The early replacement for a successor Report cannot still name
that successor's core at a lower level without an actual earlier
level drop in the completed-link Branch-forest prefix. -/
theorem earlier_replacement_shares_lower_core_only_after_level_drop
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a n q p level} (announcement : CoreAnnouncementAt W.toLinks r p a level)
    (replacement : ParentInstallation W.toLinks r n q)
    (earlier : replacement.installation < a) (before : a < n)
    (named : replacement.core = W.weight p)
    (below : (r.stateAt n (.inl (W.source q))).level < level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (good : InitiatesUseCompletedLinks W r n) :
    ∃ h < a, ∃ i, (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level := by
  obtain ⟨j,prior,reverse⟩ := earlier_replacement_same_core_requires_lower_reverse_announcement
    W run distinct onePort announcement replacement earlier before.le named below
  have aNext : a+1 ≤ n := before
  have beforeForest := forest.anti (branch_graph_mono W run.2 aNext)
  have beforeGood : InitiatesUseCompletedLinks W r (a+1) := fun k past => good k (past.trans_le aNext)
  obtain ⟨drop,early,actor,decreases⟩ :=
    unequal_reciprocal_announcements_require_level_drop W run distinct onePort announcement reverse
      (Nat.lt_succ_self a) (prior.trans (Nat.lt_succ_self a)) below.ne.symm beforeForest beforeGood
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ early) with earlierDrop | atAnnouncement
  · exact ⟨drop,earlierDrop,actor,decreases⟩
  · subst drop
    exact ((Nat.ne_of_lt decreases) (announcement.level_at_next run actor)).elim



end DistributedAlgorithms.GHS.Protocol

