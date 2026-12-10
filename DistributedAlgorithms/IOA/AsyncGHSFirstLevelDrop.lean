import DistributedAlgorithms.IOA.AsyncGHSOrdinaryPeerReplyDeferral
import DistributedAlgorithms.IOA.AsyncGHSInitiateChronology
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Two Initiates installed at one process have their delivery order
preserved, even when they arrived on different physical wires.
An Initiate consumes its inbox occurrence without deferral. -/
theorem ordered_installations_have_ordered_deliveries
    (run : r.IsExecution (network G))
    {i a b p q d e l f mode l' f' mode' t v labels rest}
    (ordered : a < b)
    (oldService : r.events.get? a = some (.internal i (),t))
    (oldHead : inboxOccurrences G r i a = (d,p,.initiate l f mode) :: labels)
    (newHead : inboxOccurrences G r i b = (e,q,.initiate l' f' mode') :: rest)
    (oldReceipt : r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v))
    (oldHere : G.target (G.reverse p) = i) : d < e := by
  rcases lt_trichotomy d e with before | same | after
  · exact before
  · have gone := installed_initiate_label_cannot_recur run oldService oldHead ordered
    exact (gone (by simp [inboxDeliveryLabels,newHead,← same])).elim
  · have dBefore : d < a := (inbox_occurrence_label_is_delivery G (oldHead ▸ List.mem_cons_self ..)).1
    have pending := later_delivery_pending_after_initiate_head G run after newHead oldReceipt oldHere
    rw [max_eq_right (Nat.succ_le_succ (dBefore.trans ordered).le)] at pending
    exact (installed_initiate_label_cannot_recur run oldService oldHead
      (ordered.trans (Nat.lt_succ_self b)) pending).elim

/-- The last high-level and first lower-level installations at a
decreasing receiver, together with their exact physical origins. -/
structure LevelDropInstallations (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) where
  oldPort : Port
  newPort : Port
  oldOwner : G.source oldPort = i
  newOwner : G.source newPort = i
  old : ParentInstallation G r n oldPort
  incoming : ParentInstallation G r (n+1) newPort
  installedNow : incoming.installation = n
  deliveredInOrder : old.delivery < incoming.delivery
  strictlyLower : (r.stateAt (n+1) (.inl i)).level < (r.stateAt n (.inl i)).level
  physicalLowerSender : (r.stateAt incoming.sentAt (.inl (G.target newPort))).level ≤
    (r.stateAt (n+1) (.inl i)).level

private theorem ports_owned_by_install {i n p t level core mode tail}
    (run : r.IsExecution (network G))
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate level core mode) :: tail) :
    (r.stateAt (n+1) (.inl (G.source p))).parent = some p := by
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have parent : (r.stateAt (n+1) (.inl i)).parent = some p :=
    InstallsOn.parent_at_next run ⟨t,level,core,mode,tail,event,head⟩
  rwa [owner]

/-- Every actual level drop replaces an exact earlier higher installation.
The earlier higher delivery precedes the incoming lower delivery, even
across different ports. Both witnesses retain the physical FIFO ordinals. -/
theorem level_drop_has_ordered_installations
    (run : r.IsExecution (network G)) {n i}
    (drop : (r.stateAt (n+1) (.inl i)).level < (r.stateAt n (.inl i)).level) :
    Nonempty (LevelDropInstallations G r i n) := by
  cases event : r.events.get? n with
  | none =>
    have same : r.stateAt (n+1) = r.stateAt n := by simp only [Path.stateAt,event]
    exact ((congrArg (fun s : Config Node Port => (s (.inl i)).level) same).not_lt drop).elim
  | some hit =>
    obtain ⟨act,t⟩ := hit
    have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
    obtain ⟨q,f,mode,tail,rfl,head,_,_,_,_,_⟩ :=
      level_decrease_has_lower_sender run event (post ▸ drop)
    have qOwner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
    obtain ⟨incoming⟩ := latest_parent_has_precise_initiate run (ports_owned_by_install run event head)
    have installedNow : incoming.installation = n := by
      have atMost := Nat.le_of_lt_succ incoming.installedBeforeObservation
      rcases lt_or_eq_of_le atMost with earlier | same
      · have event' := Eq.mpr (congrArg (fun v => r.events.get? n = some (.internal v (),t)) qOwner) event
        have head' := Eq.mpr (congrArg (fun v =>
          (r.stateAt n (.inl v)).inbox = (q,.initiate (t (.inl i)).level f mode) :: tail) qOwner) head
        exact (incoming.epoch n earlier (Nat.lt_succ_self n) t q _ f mode tail event' head').elim
      · exact same
    have hasCore : (r.stateAt n (.inl i)).core ≠ none := by
      intro noCore
      have zero := coreless_level_invariant.stateAt run n i noCore
      exact (Nat.not_lt_zero _ (zero ▸ drop))
    obtain ⟨name,named⟩ := Option.ne_none_iff_exists.mp hasCore
    obtain ⟨_,_,u,p,oldMode,oldTail,oldService,oldHead,parent,_⟩ :=
      last_initiate_installs_current_report_tag run named.symm
    have pOwner := (inbox_packet_has_receive run _ (oldHead ▸ List.mem_cons_self ..)).1
    have oldAtPort : (r.stateAt n (.inl (G.source p))).parent = some p := by rwa [pOwner]
    obtain ⟨old⟩ := latest_parent_has_precise_initiate run oldAtPort
    have oldService := old.actual
    obtain ⟨state,pl,pf,pm,pt,oldEvent,_⟩ := oldService
    have oldRaw := old.installedHead
    rw [pOwner] at oldRaw oldEvent
    have newRaw := incoming.installedHead
    rw [qOwner,installedNow] at newRaw
    obtain ⟨_,olderState,olderReceipt,olderOwner⟩ :=
      inbox_occurrence_label_is_delivery G (oldRaw ▸ List.mem_cons_self ..)
    have ordered := ordered_installations_have_ordered_deliveries run old.installedBeforeObservation
      oldEvent oldRaw newRaw olderReceipt olderOwner
    have lower := sent_initiate_has_sender_level_or_successor run incoming.sent
    dsimp only at lower
    rw [G.source_reverse,qOwner] at lower
    exact ⟨⟨p,q,pOwner,qOwner,old,incoming,installedNow,ordered,drop,by omega⟩⟩

/-- The lower Initiate was either sent toward a receiver already above
the advertised level, or the receiver physically crossed that threshold
between the send and the drop. -/
theorem LevelDropInstallations.receiver_already_high_or_crosses_threshold
    {i n} (drop : LevelDropInstallations G r i n) (run : r.IsExecution (network G)) :
    let low := (r.stateAt (n+1) (.inl i)).level
    low < (r.stateAt drop.incoming.sentAt (.inl i)).level ∨
      ∃ j, drop.incoming.sentAt < j ∧ j < n ∧
        (r.stateAt j (.inl i)).level ≤ low ∧ low < (r.stateAt (j+1) (.inl i)).level ∧
        ∃ p, InstallsOn r i j p := by
  let low := (r.stateAt (n+1) (.inl i)).level
  have before : drop.incoming.sentAt < n := by
    have finish := drop.incoming.sendBeforeInstallation
    rwa [drop.installedNow] at finish
  by_cases already : low < (r.stateAt drop.incoming.sentAt (.inl i)).level
  · exact Or.inl already
  · obtain ⟨j,fromSend,prior,pre,t,p,l,f,mode,tail,event,head,installed,above⟩ :=
      level_threshold_crossing_has_initiate run before.le
        (show (r.stateAt drop.incoming.sentAt (.inl i)).level < low+1 from
          Nat.lt_succ_of_le (Nat.le_of_not_gt already)) (show low+1 ≤ (r.stateAt n (.inl i)).level from
          drop.strictlyLower)
    have earlier : drop.incoming.sentAt < j := by
      rcases fromSend.eq_or_lt with same | less
      · have conflict := congrArg Prod.fst (Option.some.inj (drop.incoming.sent.symm.trans (same ▸ event)))
        cases conflict
      · exact less
    have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    exact Or.inr ⟨j,earlier,prior,Nat.le_of_lt_succ pre,
      by rw [next,installed]; exact above,p,t,l,f,mode,tail,event,head⟩

/-- On the same wire, the exact decreasing Initiate pair before the
first level drop has fixed sender level. The first packet is a
successor announcement and the second comes from a new relay on a
different input port between the exact physical sends. -/
theorem LevelDropInstallations.same_wire_first_drop_has_announcement_then_relay
    {i n} (drop : LevelDropInstallations G r i n) (run : r.IsExecution (network G))
    (same : drop.oldPort = drop.newPort)
    (noPriorDrop : ∀ h < n, ∀ x, (r.stateAt h (.inl x)).level ≤ (r.stateAt (h+1) (.inl x)).level) :
    let low := (r.stateAt (n+1) (.inl i)).level
    let high := (r.stateAt n (.inl i)).level
    drop.old.sentAt < drop.incoming.sentAt ∧
      high = low+1 ∧
      (r.stateAt drop.old.sentAt (.inl (G.target drop.oldPort))).level = low ∧
      (r.stateAt drop.incoming.sentAt (.inl (G.target drop.newPort))).level = low ∧
      (∃ a < drop.old.sentAt, CoreAnnouncementAt G r (G.reverse drop.oldPort) a high) ∧
      ∃ j, drop.old.sentAt < j ∧ j < drop.incoming.sentAt ∧
        ∃ q, q ≠ G.reverse drop.newPort ∧
          ∃ t tail, r.events.get? j = some (.internal (G.target drop.newPort) (),t) ∧
            (r.stateAt j (.inl (G.target drop.newPort))).inbox =
              (q,.initiate low drop.incoming.core drop.incoming.mode) :: tail := by
  let low := (r.stateAt (n+1) (.inl i)).level
  let high := (r.stateAt n (.inl i)).level
  have oldSent := drop.old.sent
  have newSent := drop.incoming.sent
  rw [drop.oldOwner] at oldSent
  rw [drop.newOwner] at newSent
  have newOnOld := Eq.mpr (congrArg (fun port => r.events.get? drop.incoming.sentAt =
    some (.send (G.reverse port) (.initiate low drop.incoming.core drop.incoming.mode),
      drop.incoming.sentState)) same) newSent
  have rank := Eq.mpr (congrArg (fun port =>
    WireOccurrenceMatch r (G.reverse port) drop.incoming.sentAt drop.incoming.delivery) same)
      drop.incoming.ordinal
  have oldHead := drop.old.installedHead
  obtain ⟨_,_,oldReceived,_⟩ :=
    inbox_occurrence_label_is_delivery G (oldHead ▸ List.mem_cons_self ..)
  have sendOrder := wire_occurrence_send_lt_of_receive_lt drop.deliveredInOrder
    oldReceived drop.old.ordinal rank
  have newBefore : drop.incoming.sentAt < n := by
    have finish := drop.incoming.sendBeforeInstallation
    rwa [drop.installedNow] at finish
  have orderedLevel {a b : Nat} (ordered : a ≤ b) (bound : b ≤ n) :
      (r.stateAt a (.inl (G.source (G.reverse drop.oldPort)))).level ≤
      (r.stateAt b (.inl (G.source (G.reverse drop.oldPort)))).level := by
    induction ordered with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (ih ((Nat.le_succ k).trans bound)).trans
        (noPriorDrop k (Nat.lt_of_succ_le bound) _)
  have levelOrder := orderedLevel sendOrder.le newBefore.le
  obtain ⟨senderSame,_,j,between,later,t,q,tail,event,different,head,_⟩ :=
    decreasing_wire_initiate_comes_from_announcement_then_relay run oldSent newOnOld sendOrder
      levelOrder drop.strictlyLower
  have oldForm := sent_initiate_has_sender_level_or_successor run oldSent
  have newForm := sent_initiate_has_sender_level_or_successor run newOnOld
  dsimp only at oldForm newForm
  have hGreater := drop.strictlyLower
  have newLevel : (r.stateAt drop.incoming.sentAt (.inl (G.source (G.reverse drop.oldPort)))).level = low := by
    change low = _ ∨ low = _ at newForm
    change low < high at hGreater
    change high = _ ∨ high = _ at oldForm
    omega
  have oldLevel := senderSame.trans newLevel
  have successor : high = (r.stateAt drop.old.sentAt (.inl (G.source (G.reverse drop.oldPort)))).level+1 := by
    change high = _ ∨ high = _ at oldForm
    omega
  have origin := successor_initiate_send_has_actual_announcement run oldSent successor
  have adjacentLevels : high = low+1 := successor.trans (congrArg (·+1) oldLevel)
  rw [G.source_reverse, same] at event head
  rw [G.source_reverse] at oldLevel
  rw [G.source_reverse,same] at newLevel
  rw [same] at different
  exact ⟨sendOrder,adjacentLevels,oldLevel,newLevel,origin,
    j,between,later,q,different,t,tail,event,head⟩

/-- Before any level decrease, each core name has a unique
announced level in a Branch forest with completed-link Initiates. -/
theorem CoreSeedBefore.level_unique_before_first_drop
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n f high low} (first : CoreSeedBefore W.toLinks r n high f)
    (second : CoreSeedBefore W.toLinks r n low f)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (noPriorDrop : ∀ h < n, ∀ i, (r.stateAt h (.inl i)).level ≤ (r.stateAt (h+1) (.inl i)).level) :
    high = low := by
  obtain ⟨p,j,jn,firstWeight,first⟩ := first.has_announcement
  obtain ⟨q,k,kn,secondWeight,second⟩ := second.has_announcement
  have edge (e : Port) : s(W.source e,W.target e) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨e,rfl,rfl⟩
  have same : s(W.source q,W.target q) = s(W.source p,W.target p) := by
    apply distinct (edge q) (edge p)
    rw [← W.correct_weight,← W.correct_weight,← secondWeight,← firstWeight]
  rcases Sym2.eq_iff.mp same with ⟨source,target⟩ | ⟨source,target⟩
  · have identified := onePort source target
    subst q
    exact (first.unique run second).2
  · have identified : q = W.reverse p :=
      onePort (source.trans (W.source_reverse p).symm) (target.trans (W.target_reverse p).symm)
    subst q
    by_contra different
    obtain ⟨h,past,i,decreases⟩ :=
      unequal_reciprocal_announcements_require_level_drop W run distinct onePort
        first second jn kn different forest good
    exact (Nat.not_lt_of_ge (noPriorDrop h past i)) decreases

/-- In the completed-link Branch forest, the first dropped level
requires changing core names. The incoming tag existed before
installation and cannot name the same core with a different level. -/
theorem LevelDropInstallations.first_drop_changes_core_name
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (drop : LevelDropInstallations W.toLinks r i n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (noPriorDrop : ∀ h < n, ∀ i, (r.stateAt h (.inl i)).level ≤ (r.stateAt (h+1) (.inl i)).level) :
    drop.old.core ≠ drop.incoming.core := by
  intro same
  have oldCore := drop.old.coreAtObservation
  rw [drop.oldOwner] at oldCore
  have earlier := stored_core_has_seed run oldCore
  have newSend := drop.incoming.sent
  rw [drop.newOwner] at newSend
  have before := drop.incoming.sendBeforeInstallation
  rw [drop.installedNow] at before
  obtain ⟨j,past,witness⟩ := sent_initiate_has_seed run newSend
  have lower : CoreSeedBefore W.toLinks r n (r.stateAt (n+1) (.inl i)).level drop.incoming.core :=
    ⟨j,past.trans before,witness⟩
  rw [same] at earlier
  have equal := earlier.level_unique_before_first_drop W run distinct onePort lower forest good noPriorDrop
  exact (Nat.ne_of_lt drop.strictlyLower) equal.symm

/-- Once a physical Initiate uses an already-completed link, its
named core edge is already attached to the recipient's completed
component at that send. -/
theorem sent_initiate_core_attached_to_receiver
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {a n e l f mode t}
    (good : InitiatesUseCompletedLinks W r n) (before : a < n)
    (sent : r.events.get? a = some (.send e (.initiate l f mode),t)) :
    ∃ p, W.weight p = f ∧
      (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) ∧
      (CompletedJoinGraph W r a).Reachable (W.target e) (W.source p) := by
  have earlier : InitiatesUseCompletedLinks W r a := fun h past => good h (past.trans before)
  have link := good a before e l f mode t sent
  rcases sent_initiate_advertises_current_tag_or_successor run sent with ordinary | successor
  · obtain ⟨p,weight,edge,attached,_⟩ := stored_core_in_completed_component W run earlier ordinary.1
    exact ⟨p,weight,edge,link.symm.reachable.trans attached⟩
  · exact ⟨e,successor.2.1.symm,link,link.symm.reachable⟩

/-- Before the first drop is serviced, the pending lower tag and the
receiver's higher tag already name different core edges in the same
completed component. The observation is the lower send boundary or
the poststate of a later upward threshold installation. -/
theorem LevelDropInstallations.first_drop_has_prior_core_overlap
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (drop : LevelDropInstallations W.toLinks r i n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (noPriorDrop : ∀ k < n, ∀ i, (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    ∃ h, drop.incoming.sentAt ≤ h ∧ h ≤ n ∧
      (h = drop.incoming.sentAt ∨
        ∃ j p, h = j+1 ∧ drop.incoming.sentAt < j ∧ InstallsOn r i j p) ∧
      (r.stateAt (n+1) (.inl i)).level < (r.stateAt h (.inl i)).level ∧
      ∃ name, (r.stateAt h (.inl i)).core = some name ∧ name ≠ drop.incoming.core ∧
        ∃ p q, W.weight p = name ∧ W.weight q = drop.incoming.core ∧
          (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
          (CompletedJoinGraph W r h).Adj (W.source q) (W.target q) ∧
          (CompletedJoinGraph W r h).Reachable i (W.source p) ∧
          (CompletedJoinGraph W r h).Reachable i (W.source q) := by
  have before := drop.incoming.sendBeforeInstallation
  rw [drop.installedNow] at before
  have sent := drop.incoming.sent
  rw [drop.newOwner] at sent
  obtain ⟨h,fromSend,atMost,phase,above⟩ :
      ∃ h, drop.incoming.sentAt ≤ h ∧ h ≤ n ∧
        (h = drop.incoming.sentAt ∨
          ∃ j p, h = j+1 ∧ drop.incoming.sentAt < j ∧ InstallsOn r i j p) ∧
        (r.stateAt (n+1) (.inl i)).level < (r.stateAt h (.inl i)).level := by
    rcases drop.receiver_already_high_or_crosses_threshold run with high | ⟨j,after,prior,_,high,p,service⟩
    · exact ⟨_,le_rfl,before.le,Or.inl rfl,high⟩
    · exact ⟨j+1,after.le.trans (Nat.le_succ j),prior,Or.inr ⟨j,p,rfl,after,service⟩,high⟩
  have named : (r.stateAt h (.inl i)).core ≠ none := by
    intro empty
    exact (Nat.not_lt_zero _ ((coreless_level_invariant.stateAt run h i empty) ▸ above))
  obtain ⟨name,named⟩ := Option.ne_none_iff_exists.mp named
  have goodH : InitiatesUseCompletedLinks W r h := fun k earlier => good k (earlier.trans_le atMost)
  have forestH := forest.anti (branch_graph_mono W run.2 atMost)
  have apart : name ≠ drop.incoming.core := by
    intro same
    have origin := stored_core_has_seed run named.symm
    rw [same] at origin
    obtain ⟨j,earlier,witness⟩ := sent_initiate_has_seed run sent
    have lower : CoreSeedBefore W.toLinks r h (r.stateAt (n+1) (.inl i)).level drop.incoming.core :=
      ⟨j,earlier.trans_le fromSend,witness⟩
    have equal := origin.level_unique_before_first_drop W run distinct onePort lower forestH goodH
      (fun k earlier => noPriorDrop k (earlier.trans_le atMost))
    exact above.ne equal.symm
  obtain ⟨p,w,edge,attached,_⟩ := stored_core_in_completed_component W run goodH named.symm
  obtain ⟨q,w',priorEdge,priorAttached⟩ := sent_initiate_core_attached_to_receiver W run good before sent
  have same := W.target_reverse drop.newPort
  rw [same,drop.newOwner] at priorAttached
  have monotone := completed_join_graph_mono W (r := r) fromSend
  exact ⟨h,fromSend,atMost,phase,above,name,named.symm,apart,p,q,w,w',edge,monotone priorEdge,
    attached,priorAttached.mono monotone⟩


end DistributedAlgorithms.GHS.Protocol

