import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem internal_has_empty_outbox (run : r.IsExecution (network G))
    {j i t} (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 j _ t event).2 (.inl i)
  have actual : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact actual.2.2.2.2.1

/-- If a node installs an ordinary Initiate across an edge and only
later sends a successor announcement back across it, the Connect
prompting that announcement was already serviced and deferred
before the node's installation. -/
theorem late_successor_requires_earlier_deferred_connect
    (run : r.IsExecution (network G)) {p a d j s l f mode higher core mode' t u v labels}
    (send : r.events.get? a = some (.send p (.initiate l f mode),t))
    (ordinary : l = (r.stateAt a (.inl (G.source p))).level)
    (matched : WireOccurrenceMatch r p a d)
    (install : r.events.get? j = some (.internal (G.target p) (),u))
    (installedHead : inboxOccurrences G r (G.target p) j = (d,G.reverse p,.initiate l f mode) :: labels)
    (after : j < s)
    (response : r.events.get? s = some (.send (G.reverse p) (.initiate higher core mode'),v))
    (successor : higher = (r.stateAt s (.inl (G.target p))).level + 1) :
    ∃ c < a, ∃ h < j, ∃ k > j, k < s ∧ ∃ level z x y tail rest,
      r.events.get? c = some (.send p (.connect level),z) ∧
      r.events.get? h = some (.internal (G.target p) (),x) ∧
      (r.stateAt h (.inl (G.target p))).inbox = (G.reverse p,.connect level) :: tail ∧
      ¬ CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt h (.inl (G.target p)) with inbox := tail} (G.reverse p) level ∧
      r.events.get? k = some (.internal (G.target p) (),y) ∧
      (r.stateAt k (.inl (G.target p))).inbox = (G.reverse p,.connect level) :: rest ∧
      CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt k (.inl (G.target p)) with inbox := rest} (G.reverse p) level ∧
      (wake (G.incident (G.target p)) G.weight
        {r.stateAt k (.inl (G.target p)) with inbox := rest}).level ≤ level := by
  obtain ⟨k,prior,w,handler,window,cause⟩ := sent_initiate_handler_cases run response
  rw [G.source_reverse p] at handler window cause
  have selected :
      ∃ level tail,
        (r.stateAt k (.inl (G.target p))).inbox = (G.reverse p,.connect level) :: tail ∧
        CompletedConnect (G.incident (G.target p)) G.weight
          {r.stateAt k (.inl (G.target p)) with inbox := tail} (G.reverse p) level ∧
        (wake (G.incident (G.target p)) G.weight
          {r.stateAt k (.inl (G.target p)) with inbox := tail}).level ≤ level := by
    rcases cause with ⟨same,_⟩ | ⟨level,tail,head,done,kind⟩
    · exact (Nat.succ_ne_self _ (successor.symm.trans same)).elim
    · rcases kind with ⟨lower,same⟩ | ⟨ready,level',_,_⟩
      · exact (Nat.succ_ne_self _ (successor.symm.trans same)).elim
      · exact ⟨level,tail,head,done,ready⟩
  obtain ⟨level,tail,atHandler,done,ready⟩ := selected
  have projected := inbox_occurrences_erase G run (G.target p) j
  rw [installedHead,List.map_cons] at projected
  have handlerAfter : j < k := by
    rcases lt_trichotomy k j with earlier | equal | later
    · exact (List.not_mem_nil (internal_has_empty_outbox run install ▸ window j earlier after.le)).elim
    · subst k
      have clash := (Prod.mk.inj (List.cons.inj (projected.trans atHandler)).1).2
      cases clash
    · exact later
  obtain ⟨oldDelivery,oldState,delivered,_⟩ :=
    inbox_occurrence_label_is_delivery G (installedHead ▸ List.mem_cons_self ..)
  rw [G.reverse_reverse p] at delivered
  obtain ⟨c,before,ids,cState,front,connectDelivery⟩ := inbox_head_occurrence_has_delivery G run atHandler
  rw [G.reverse_reverse p] at connectDelivery
  obtain ⟨q,prior',z,connectSend,ordinal⟩ := receive_has_wire_occurrence run connectDelivery
  have sendOrder := ordinary_initiate_requires_earlier_connect run send ordinary connectSend
  have receiveOrder := wire_occurrence_receive_lt_of_send_lt sendOrder connectSend ordinal matched
  have labelsAtInstall : inboxDeliveryLabels G r (G.target p) j = d :: labels.map Prod.fst := by
    simp [inboxDeliveryLabels,installedHead]
  obtain ⟨h,_,early,x,rest,earlierService,earlierLabel⟩ :=
    earlier_delivery_serviced_before_later_head G connectDelivery delivered rfl rfl
      receiveOrder oldDelivery labelsAtInstall
  obtain ⟨input,earlierHead⟩ := label_head_is_delivered_pair run connectDelivery earlierLabel
  have deferred : ¬ CompletedConnect (G.incident (G.target p)) G.weight
      {r.stateAt h (.inl (G.target p)) with inbox := input} (G.reverse p) level := by
    intro completed
    have same := completed_connect_index_unique run earlierService earlierHead completed handler atHandler done
    exact ((early.trans handlerAfter).ne same)
  exact ⟨q,sendOrder,h,early,k,handlerAfter,prior,level,z,x,w,input,tail,connectSend,
    earlierService,earlierHead,deferred,handler,atHandler,done,ready⟩

/-- The incoming Connect whose deferred service produced the late
successor of the reciprocal parent pair. -/
structure DeferredConnectWitness (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (p : Port) where
  child : ParentInstallation G r n p
  parent : ParentInstallation G r n (G.reverse p)
  connectSend : Nat
  initialService : Nat
  completion : Nat
  level : Nat
  sentState : Config Node Port
  initialState : Config Node Port
  completedState : Config Node Port
  initialTail : List (Port × Packet)
  completedTail : List (Port × Packet)
  sendBeforeParentInitiate : connectSend < parent.sentAt
  deferredBeforeInstallation : initialService < parent.installation
  installedBeforeCompletion : parent.installation < completion
  completeBeforeReply : completion < child.sentAt
  sent : r.events.get? connectSend = some (.send p (.connect level),sentState)
  initiallyServiced : r.events.get? initialService = some (.internal (G.target p) (),initialState)
  initialHead : (r.stateAt initialService (.inl (G.target p))).inbox =
    (G.reverse p,.connect level) :: initialTail
  deferred : ¬ CompletedConnect (G.incident (G.target p)) G.weight
    {r.stateAt initialService (.inl (G.target p)) with inbox := initialTail} (G.reverse p) level
  completed : r.events.get? completion = some (.internal (G.target p) (),completedState)
  completedHead : (r.stateAt completion (.inl (G.target p))).inbox =
    (G.reverse p,.connect level) :: completedTail
  done : CompletedConnect (G.incident (G.target p)) G.weight
    {r.stateAt completion (.inl (G.target p)) with inbox := completedTail} (G.reverse p) level
  ready : (wake (G.incident (G.target p)) G.weight
    {r.stateAt completion (.inl (G.target p)) with inbox := completedTail}).level ≤ level
  levelOrDrop : (r.stateAt n (.inl (G.target p))).level = level ∨
    ∃ step, connectSend ≤ step ∧ step < parent.sentAt ∧
      (r.stateAt (step+1) (.inl (G.source p))).level < (r.stateAt step (.inl (G.source p))).level

/-- The successor class of a distinct-core reciprocal pair needs a
physical Connect before the lower-level endpoint's installing copy,
deferred before its last installation and completed afterward. -/
theorem ParentInstallation.late_successor_has_deferred_connect
    (run : r.IsExecution (network G)) {n p}
    (child : ParentInstallation G r n p) (parent : ParentInstallation G r n (G.reverse p))
    (later : parent.installation ≤ child.sentAt)
    (different : (r.stateAt n (.inl (G.source p))).core ≠ (r.stateAt n (.inl (G.target p))).core) :
    ∃ c < parent.sentAt, ∃ h < parent.installation, ∃ k > parent.installation, k < child.sentAt ∧
      ∃ level z x y tail rest, r.events.get? c = some (.send p (.connect level),z) ∧
      r.events.get? h = some (.internal (G.target p) (),x) ∧
      (r.stateAt h (.inl (G.target p))).inbox = (G.reverse p,.connect level) :: tail ∧
      ¬ CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt h (.inl (G.target p)) with inbox := tail} (G.reverse p) level ∧
      r.events.get? k = some (.internal (G.target p) (),y) ∧
      (r.stateAt k (.inl (G.target p))).inbox = (G.reverse p,.connect level) :: rest ∧
      CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt k (.inl (G.target p)) with inbox := rest} (G.reverse p) level ∧
      (wake (G.incident (G.target p)) G.weight
        {r.stateAt k (.inl (G.target p)) with inbox := rest}).level ≤ level ∧
      ((r.stateAt n (.inl (G.target p))).level = level ∨
        ∃ step, c ≤ step ∧ step < parent.sentAt ∧
          (r.stateAt (step+1) (.inl (G.source p))).level <
            (r.stateAt step (.inl (G.source p))).level) := by
  obtain ⟨successor,weight,searching⟩ :=
    child.observe_sender_after_its_final_installation run parent later different
  have precise := parent.sent
  rw [G.reverse_reverse p,G.source_reverse p] at precise
  have form := sent_initiate_advertises_current_tag_or_successor run precise
  dsimp only at form
  have ordinary : (r.stateAt n (.inl (G.target p))).level =
      (r.stateAt parent.sentAt (.inl (G.source p))).level := by
    rcases form with same | ⟨up,core,mode⟩
    · exact same.2.symm
    · have peerCore := parent.coreAtObservation
      rw [G.source_reverse p] at peerCore
      exact (different (child.coreAtObservation.trans
        ((congrArg some (weight.trans core.symm)).trans peerCore.symm))).elim
  have event : HandlerAt r (G.target p) parent.installation := by
    obtain ⟨t,l,f,mode,tail,event,head⟩ := parent.actual
    rw [G.source_reverse p] at event
    exact ⟨t,event⟩
  obtain ⟨u,service⟩ := event
  have strict : parent.installation < child.sentAt := by
    refine lt_of_le_of_ne later ?_
    intro same
    have conflict := congrArg Prod.fst (Option.some.inj (child.sent.symm.trans (same ▸ service)))
    cases conflict
  have stable := (metadata_preserved_without_installation run
    (child.sendBeforeInstallation.trans child.installedBeforeObservation).le
    (i := G.source (G.reverse p)) (fun k lower upper => parent.epoch k (strict.trans_le lower) upper)).2.1
  rw [G.source_reverse p] at stable
  have actualSuccessor := successor.trans (congrArg (· + 1) stable)
  have ordinal := parent.ordinal
  rw [G.reverse_reverse p] at ordinal
  have projected := parent.installedHead
  rw [G.source_reverse p] at projected
  obtain ⟨c,early,h,earlier,k,later,finish,level,z,x,y,tail,rest,connect,first,firstHead,
    deferred,last,lastHead,done,ready⟩ :=
    late_successor_requires_earlier_deferred_connect run precise ordinary ordinal service projected
      strict child.sent actualSuccessor
  have untilObservation := finish.trans (child.sendBeforeInstallation.trans child.installedBeforeObservation)
  have parentAtComplete := (metadata_preserved_without_installation run untilObservation.le
    (i := G.source (G.reverse p)) (fun h lower upper => parent.epoch h (later.trans_le lower) upper)).2.1
  rw [G.source_reverse p] at parentAtComplete
  have actualLevel := wake_keeps_level_of_sleep_zero (ports := G.incident (G.target p)) (w := G.weight)
    (s := {r.stateAt k (.inl (G.target p)) with inbox := rest}) (fun asleep =>
      coreless_level_invariant.stateAt run k (G.target p)
        (sleeping_core_invariant.stateAt run k (G.target p) asleep))
  have advertised := (sent_connect_advertises_level run connect).symm
  have lower : (r.stateAt n (.inl (G.target p))).level ≤ level :=
    parentAtComplete.trans_le (actualLevel.symm.trans_le ready)
  refine ⟨c,early,h,earlier,k,later,finish,level,z,x,y,tail,rest,connect,first,firstHead,
    deferred,last,lastHead,done,ready,?_⟩
  rcases lt_or_eq_of_le lower with strict | equal
  · right
    by_contra! nondecreasing
    have monotone {m : Nat} (after : c ≤ m) (bound : m ≤ parent.sentAt) :
        (r.stateAt c (.inl (G.source p))).level ≤ (r.stateAt m (.inl (G.source p))).level := by
      induction after with
      | refl => exact le_rfl
      | @step current prior ih =>
        exact (ih (Nat.le_of_succ_le bound)).trans
          (nondecreasing current prior (Nat.lt_of_succ_le bound))
    have contrary := monotone early.le le_rfl
    rw [advertised,← ordinary] at contrary
    exact (Nat.not_le_of_lt strict contrary)
  · exact Or.inl equal

/-- If reciprocal parents have different cores, their final
messages crossed or a late successor reply completes a previously
deferred actual Connect from one orientation of the shared edge. -/
theorem distinct_reciprocal_parent_cores_require_crossing_or_deferred_connect
    (run : r.IsExecution (network G)) {n p}
    (left : (r.stateAt n (.inl (G.source p))).parent = some p)
    (right : (r.stateAt n (.inl (G.target p))).parent = some (G.reverse p))
    (different : (r.stateAt n (.inl (G.source p))).core ≠ (r.stateAt n (.inl (G.target p))).core) :
    (∃ first : ParentInstallation G r n p, ∃ second : ParentInstallation G r n (G.reverse p),
      first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
      (∃ q, (q = p ∨ q = G.reverse p) ∧ Nonempty (DeferredConnectWitness G r n q)) := by
  obtain ⟨first,second,crossing | leftLate | rightLate⟩ :=
    distinct_reciprocal_parent_cores_require_crossing_or_timed_successor run left right different
  · exact Or.inl ⟨first,second,crossing⟩
  · obtain ⟨c,early,h,earlier,k,later,finish,l,z,x,y,tail,rest,sent,firstService,firstHead,
      deferred,lastService,lastHead,done,ready,levelOrDrop⟩ :=
      first.late_successor_has_deferred_connect run second leftLate.1 different
    exact Or.inr ⟨p,Or.inl rfl,⟨⟨first,second,c,h,k,l,z,x,y,tail,rest,
      early,earlier,later,finish,sent,firstService,firstHead,deferred,lastService,lastHead,done,ready,levelOrDrop⟩⟩⟩
  · let swapped : ParentInstallation G r n (G.reverse (G.reverse p)) :=
      (G.reverse_reverse p).symm ▸ first
    have late : swapped.installation ≤ second.sentAt := by
      rw [show swapped.installation = first.installation from first.cast_installation (G.reverse_reverse p).symm]
      exact rightLate.1
    have differ : (r.stateAt n (.inl (G.source (G.reverse p)))).core ≠
        (r.stateAt n (.inl (G.target (G.reverse p)))).core := by
      rw [G.source_reverse p,G.target_reverse p]
      exact Ne.symm different
    obtain ⟨c,early,h,earlier,k,later,finish,l,z,x,y,tail,rest,sent,firstService,firstHead,
      deferred,lastService,lastHead,done,ready,levelOrDrop⟩ :=
      second.late_successor_has_deferred_connect run swapped late differ
    exact Or.inr ⟨G.reverse p,Or.inr rfl,⟨⟨second,swapped,c,h,k,l,z,x,y,tail,rest,
      early,earlier,later,finish,sent,firstService,firstHead,deferred,lastService,lastHead,done,ready,levelOrDrop⟩⟩⟩

/-- In a live fair Branch forest, reciprocal unbounded ChangeRoot
requires an older Test, crossed final Initiates, or a deferred
Connect whose exact service spans the other endpoint's installation. -/
theorem reciprocal_changeRoot_requires_old_test_crossing_or_deferred_connect
    [Countable Node] [Countable Port] [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p) (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p) ∧
          (r.stateAt b (.inl (W.source p))).core ≠ (r.stateAt b (.inl (W.target p))).core ∧
          ((∃ first : ParentInstallation W.toLinks r b p,
            ∃ second : ParentInstallation W.toLinks r b (W.reverse p),
              first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
            (∃ q, (q = p ∨ q = W.reverse p) ∧ Nonempty (DeferredConnectWitness W.toLinks r b q))))) := by
  obtain ⟨b,selected,old | ⟨left,right,different⟩⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores W fair live onePort forest forward backward
  · exact ⟨b,selected,Or.inl old⟩
  · exact ⟨b,selected,Or.inr ⟨left,right,different,
      distinct_reciprocal_parent_cores_require_crossing_or_deferred_connect fair.1 left right different⟩⟩


end DistributedAlgorithms.GHS.Protocol

