import DistributedAlgorithms.IOA.AsyncGHSReciprocalReportOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An announcement on a port already marked Branch requires an
earlier physical Connect on that port. An apparent earlier Initiate
cannot have come from a second completed Connect on the same input. -/
theorem CoreAnnouncementAt.branch_prestate_has_earlier_connect
    (run : r.IsExecution (network G)) {j p l}
    (announcement : CoreAnnouncementAt G r p j l)
    (branch : (r.stateAt j (.inl (G.source p))).status p = .branch) :
    ∃ a < j, ∃ level t, r.events.get? a = some (.send p (.connect level),t) := by
  classical
  obtain ⟨k,tail,t,event,head,nonbasic,ready,rank⟩ := announcement
  obtain ⟨a,prior,msg,u,control,sent⟩ := forward_initiate_has_earlier_control run event branch
  cases msg with
  | connect level => exact ⟨a,prior,level,u,sent⟩
  | initiate level f mode =>
    let isInit (n : Nat) := ∃ l f mode t, r.events.get? n = some (.send p (.initiate l f mode),t)
    have existsSend : ∃ n, isInit n := ⟨a,level,f,mode,u,sent⟩
    obtain ⟨firstLevel,firstCore,firstMode,z,firstSent⟩ := Nat.find_spec existsSend
    have firstBefore : Nat.find existsSend < j :=
      (Nat.find_min' existsSend ⟨level,f,mode,u,sent⟩).trans_lt prior
    obtain ⟨b,stageBefore,v,q,input,rest,generated,front,cause,relay⟩ :=
      first_initiate_relay_has_connect run firstSent
        (fun h earlier l f mode t hit => (Nat.find_min' existsSend ⟨l,f,mode,t,hit⟩).not_gt earlier)
    have rejectEarlierCompletion
        (connect : ∃ k, (r.stateAt b (.inl (G.source p))).inbox = (p,.connect k) :: rest ∧
          CompletedConnect (G.incident (G.source p)) G.weight
            {r.stateAt b (.inl (G.source p)) with inbox := rest} p k) : False := by
      obtain ⟨l,localHead,done⟩ := connect
      have equal := completed_connect_index_unique run generated localHead done event head (.inr nonbasic)
      exact (stageBefore.trans firstBefore).ne equal
    cases cause with
    | forward =>
      obtain ⟨c,earlier,l,t,connect⟩ := relay _ _ _ rfl
      exact ⟨c,earlier.trans (stageBefore.trans firstBefore),l,t,connect⟩
    | absorb lower _ =>
      exact (rejectEarlierCompletion ⟨_,front,.inl lower⟩).elim
    | announce _ mark =>
      exact (rejectEarlierCompletion ⟨_,front,.inr mark⟩).elim
  | test | accept | reject | report | changeRoot => exact control.elim

/-- A labeled inbox-head occurrence gives the full payload and
local port of its exact physical delivery. -/
theorem label_head_is_delivered_pair
    (run : r.IsExecution (network G)) {i n d p msg t ids}
    (delivered : r.events.get? d = some (.receive p msg,t))
    (atHead : inboxDeliveryLabels G r i n = d :: ids) :
    ∃ tail, (r.stateAt n (.inl i)).inbox = (G.reverse p,msg) :: tail := by
  cases shape : inboxOccurrences G r i n with
  | nil => simp [inboxDeliveryLabels,shape] at atHead
  | cons entry tail =>
    obtain ⟨label,q,packet⟩ := entry
    have same : label = d := by
      rw [inboxDeliveryLabels,shape,List.map_cons] at atHead
      exact (List.cons.inj atHead).1
    subst label
    have present : (d,q,packet) ∈ inboxOccurrences G r i n := by simp [shape]
    obtain ⟨_,u,origin,_⟩ := inbox_occurrence_label_is_delivery G present
    have action := congrArg Prod.fst (Option.some.inj (origin.symm.trans delivered))
    obtain ⟨wire,rfl⟩ := PointToPoint.Action.receive.inj action
    have samePort : q = G.reverse p := by
      simpa only [G.reverse_reverse] using congrArg G.reverse wire
    subst q
    refine ⟨tail.map Prod.snd,?_⟩
    have erased := inbox_occurrences_erase G run i n
    rw [shape,List.map_cons] at erased
    exact erased.symm

/-- The three possible earlier peer Connect services for a request
epoch, with the later parent replacement required by the reciprocal case. -/
def EarlierConnectServiceCases {i n}
    (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit) : Prop :=
    ∃ j < epoch.installation, ∃ t level tail,
      r.events.get? j = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt j (.inl (G.target debit.port))).inbox = (G.reverse debit.port,.connect level) :: tail ∧
      let s := {r.stateAt j (.inl (G.target debit.port)) with inbox := tail}
      let woken := wake (G.incident (G.target debit.port)) G.weight s
      (¬ CompletedConnect (G.incident (G.target debit.port)) G.weight s (G.reverse debit.port) level) ∨
      level < woken.level ∨
      (CoreAnnouncementAt G r (G.reverse debit.port) j (woken.level+1) ∧
        ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
          r.events.get? k = some (.internal i (),u) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
          (r.stateAt n (.inl i)).parent = some q)

/-- If a forward Connect preceded the exact request send, a service
of that Connect preceded the peer's installation. The earlier service
either deferred, absorbed, or announced a reciprocal core. In the
last case a nonparent Report debit requires a later parent replacement. -/
theorem ReportDebitOccurrence.earlier_connect_service_cases
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {c level t}
    (earlier : c < epoch.requestSend)
    (connect : r.events.get? c = some (.send debit.port (.connect level),t)) :
    EarlierConnectServiceCases debit epoch := by
  obtain ⟨d,_,before,v,received⟩ := wire_occurrence_earlier_sends_delivered run epoch.beforeDelivery
    epoch.matchOrdinal earlier connect
  have labels : inboxDeliveryLabels G r (G.target debit.port) epoch.installation =
      epoch.requestDelivery :: epoch.installationLabels.map Prod.fst := by
    simp [inboxDeliveryLabels,epoch.installationHead]
  obtain ⟨j,_,jBefore,u,ids,event,head⟩ := earlier_delivery_serviced_before_later_head G
    received epoch.deliveryEvent rfl rfl before epoch.beforeInstallation labels
  obtain ⟨tail,front⟩ := label_head_is_delivered_pair run received head
  refine ⟨j,jBefore,u,level,tail,event,front,?_⟩
  let s : State Port := {r.stateAt j (.inl (G.target debit.port)) with inbox := tail}
  let woken := wake (G.incident (G.target debit.port)) G.weight s
  by_cases lower : level < woken.level
  · exact Or.inr (Or.inl lower)
  · by_cases mark : woken.status (G.reverse debit.port) ≠ .basic
    · have reciprocal : CoreAnnouncementAt G r (G.reverse debit.port) j (woken.level+1) := by
        unfold CoreAnnouncementAt
        rw [G.source_reverse]
        exact ⟨level,tail,u,event,front,mark,Nat.le_of_not_gt lower,rfl⟩
      obtain ⟨_,_,_,_,_,k,q,_,t',_,rest,l',f,mode,_,_,before,different,_,_,service,installed,parent⟩ :=
        debit.reciprocal_announcement_requires_later_parent run epoch reciprocal jBefore
      exact Or.inr (Or.inr ⟨reciprocal,k,before,q,t',l',f,mode,rest,different,service,installed,parent⟩)
    · exact Or.inl (fun completion => completion.elim lower mark)


/-- An already-Branch announcement port supplies a prior Connect and
therefore the earlier peer service classification. -/
theorem ReportDebitOccurrence.branch_successor_service_cases
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (branch : (r.stateAt a (.inl (G.source debit.port))).status debit.port = .branch) :
    EarlierConnectServiceCases debit epoch := by
  obtain ⟨_,before,_,_,connect⟩ := announcement.branch_prestate_has_earlier_connect run branch
  exact debit.earlier_connect_service_cases epoch run (before.trans stageBefore) connect

/-- The actual successor announcement and its physical send bound a
window in which the sender cannot install another parent. -/
theorem successor_initiate_send_has_announcement_window
    (run : r.IsExecution (network G)) {a e l f mode t}
    (sent : r.events.get? a = some (.send e (.initiate l f mode),t))
    (successor : l = (r.stateAt a (.inl (G.source e))).level + 1) :
    ∃ j < a, CoreAnnouncementAt G r e j l ∧ NoInstallation r (G.source e) j a := by
  obtain ⟨j,prior,u,event,queued,cause⟩ := sent_initiate_handler_cases run sent
  rcases cause with ⟨same,_⟩ | ⟨tag,tail,head,complete,kind⟩
  · omega
  rcases kind with ⟨_,same⟩ | ⟨ready,_,rfl,rfl⟩
  · omega
  let i := G.source e
  have noInstall : NoInstallation r i j a := by
    intro n start before v p level core mode tail service nHead
    rcases start.eq_or_lt with atStart | later
    · subst n
      have different := congrArg Prod.snd (List.cons.inj (head.symm.trans nHead)).1
      cases different
    · have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (v (.inl i)) :=
        (run.2 n _ v service).2 (.inl i)
      have moving : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (v (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
      exact List.not_mem_nil (moving.2.2.2.2.1 ▸ queued n later before.le)
  have atSend := (metadata_preserved_without_installation run prior.le noInstall).2.1
  have sleepZero := fun asleep =>
    coreless_level_invariant.stateAt run j i (sleeping_core_invariant.stateAt run j i asleep)
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (ports := G.incident i) (w := G.weight)
    (s := {r.stateAt j (.inl i) with inbox := tail}) sleepZero
  have actual : l = (wake (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail}).level+1 :=
    successor.trans (congrArg (· + 1) (atSend.trans wakeLevel.symm))
  exact ⟨j,prior,⟨tag,tail,u,event,head,complete.resolve_left (Nat.not_lt_of_ge ready),ready,actual⟩,noInstall⟩

/-- A successor-level physical Initiate identifies the actual core
announcement service, without any global level monotonicity premise. -/
theorem successor_initiate_send_has_actual_announcement
    (run : r.IsExecution (network G)) {a e l f mode t}
    (sent : r.events.get? a = some (.send e (.initiate l f mode),t))
    (successor : l = (r.stateAt a (.inl (G.source e))).level + 1) :
    ∃ j < a, CoreAnnouncementAt G r e j l := by
  obtain ⟨j,before,announcement,_⟩ := successor_initiate_send_has_announcement_window run sent successor
  exact ⟨j,before,announcement⟩


end DistributedAlgorithms.GHS.Protocol

