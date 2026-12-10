import DistributedAlgorithms.IOA.AsyncGHSWinningInstallationChildren
import DistributedAlgorithms.IOA.AsyncGHSCountedSearchPhase

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- When a searching node absorbs a strictly lower Connect, it
stages a counted request with its unchanged level on that port. -/
theorem searching_absorption_stages_counted_request
    (run : r.IsExecution (network G)) {j i e tag core u tail}
    (event : r.events.get? j = some (.internal i (),u))
    (head : (r.stateAt j (.inl i)).inbox = (e,.connect tag) :: tail)
    (searching : (r.stateAt j (.inl i)).phase = .searching)
    (named : (r.stateAt j (.inl i)).core = some core)
    (lower : tag < (r.stateAt j (.inl i)).level) :
    let level := (r.stateAt j (.inl i)).level
    (e,Packet.initiate level core .searching) ∈ (u (.inl i)).outbox ∧
      (u (.inl i)).level = level := by
  let s : State Port := {r.stateAt j (.inl i) with inbox := tail}
  have awake : s.phase ≠ .asleep := by
    change (r.stateAt j (.inl i)).phase ≠ .asleep
    rw [searching]
    decide
  have wakeEq : wake (G.incident i) G.weight s = s := by
    unfold wake
    exact ite_eq_right awake
  have effect := service_head_effect run.2 event head
  change u (.inl i) = receiveConnect (G.incident i) G.weight s e tag at effect
  unfold receiveConnect at effect
  dsimp only at effect
  rw [wakeEq,ite_eq_left (show tag < s.level from lower),(show s.core = some core from named)] at effect
  dsimp only at effect
  rw [ite_eq_left (show s.phase = .searching from searching)] at effect
  rw [effect]
  simp [emit,select,s]

/-- A ready physical Report cannot coexist with a still queued
same-level searching request. The exact request staged earlier in
the same installation epoch has therefore already physically sent
and has a counted return into the Report's actual return path. -/
theorem ReportReturnPath.staged_search_child_returns
    (run : r.IsExecution (network G)) {i n root m s e p l f value t}
    (path : ReportReturnPath G r i n root m)
    (sentReport : r.events.get? n = some (.send p (.report value),t))
    (reportOwner : G.source p = i)
    (owner : G.source e = i)
    (staged : (e,Packet.initiate l f .searching) ∈ (r.stateAt (s+1) (.inl i)).outbox)
    (level : l = (r.stateAt (s+1) (.inl i)).level)
    (before : s < n) (steady : NoInstallation r i (s+1) n)
    (counts : ∀ h < n, ProbeMessageInvariant G (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin G r actor h)) :
    ∃ a, s < a ∧ a < n ∧ ∃ d < n, ∃ origin : CountedDebitOrigin G r i d,
      origin.epoch.requestSend = a ∧ origin.debit.port = e ∧ origin.epoch.mode = .searching ∧
      ReportReturnPath G r (G.target e) origin.debit.sentAt root m := by
  have ready := sent_report_has_ready_minimum run sentReport
  rw [reportOwner] at ready
  have idle : (r.stateAt n (.inl i)).phase ≠ .searching := by
    rw [ready.2.2.2.1]
    decide
  have preserved := (metadata_preserved_without_installation run
    (show s+1 ≤ n from before) steady).2.1
  have absent : (e,Packet.initiate l f .searching) ∉ (r.stateAt n (.inl i)).outbox := by
    rw [level.trans preserved.symm]
    exact nonsearching_outbox_has_no_counted_request run idle
  obtain ⟨a,sa,an,u,sent⟩ := outgoing_disappearance_has_send run
    (show s+1 ≤ n from before) staged absent
  have sameLevel := (metadata_preserved_without_installation run sa
    (fun h sh ha => steady h sh (ha.trans an))).2.1
  obtain ⟨d,dn,origin,originAt,returned⟩ := path.prepend_counted_request run counts origins
    ready.2.1 sent owner (level.trans sameLevel.symm) an (fun h ah hn =>
      steady h (sa.trans (Nat.le_of_succ_le ah)) hn)
  have same := origin.epoch.sendEvent
  rw [originAt,sent] at same
  simp only [Option.some.injEq,Prod.mk.injEq,PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  obtain ⟨⟨port,_,_,mode⟩,_⟩ := same
  exact ⟨a,sa,an,d,dn,origin,originAt,port.symm,mode.symm,returned⟩

/-- Every nonparent Branch edge present at a Report sender's latest
searching installation has an exact child return before that Report. -/
theorem ReportReturnPath.searching_report_initial_child_returns
    (run : r.IsExecution (network G)) {n root m p e value t}
    (path : ReportReturnPath G r (G.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation G r n p) (searching : installed.mode = .searching)
    (owner : G.source e = G.source p) (other : e ≠ p)
    (marked : HasBranch (r.stateAt installed.installation) (G.source p) e)
    (counts : ∀ h < n, ProbeMessageInvariant G (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin G r actor h)) :
    ∃ a, installed.installation < a ∧ a < n ∧ ∃ d < n,
      ∃ origin : CountedDebitOrigin G r (G.source p) d, origin.epoch.requestSend = a ∧
        origin.debit.port = e ∧ origin.epoch.mode = .searching ∧
        ReportReturnPath G r (G.target e) origin.debit.sentAt root m := by
  let i := G.source p
  let j := installed.installation
  let level := (r.stateAt n (.inl i)).level
  obtain ⟨u,_,_,_,_,installation,_⟩ := installed.actual
  have head := (inbox_occurrences_erase G run i j).symm
  rw [installed.installedHead,searching,List.map_cons] at head
  have next : r.stateAt (j+1) = u := by simp only [j,Path.stateAt,installation]
  have effect := service_head_effect run.2 installation head
  let s : State Port := {r.stateAt j (.inl i) with inbox := installed.deliveryLabels.map Prod.snd}
  have localMark : s.status e = .branch := marked
  have child := dispatch_initiate_stages_branch (G := G) (l := level) (f := installed.core)
    (mode := .searching) ((G.incident_exact _ _).mpr rfl) other localMark
  rw [owner] at child
  have staged :
      (e,Packet.initiate level installed.core .searching) ∈ (r.stateAt (j+1) (.inl i)).outbox := by
    rw [next,effect]
    exact child
  have same : level = (r.stateAt (j+1) (.inl i)).level := by
    rw [next,effect]
    exact (dispatch_initiate_sets_level (G.incident i) G.weight s p level installed.core .searching).symm
  exact path.staged_search_child_returns run sent rfl owner staged same
    installed.installedBeforeObservation installed.epoch counts origins

/-- A child absorbed while searching has the same actual counted
return path as a child present at the searching installation. -/
theorem ReportReturnPath.searching_report_absorbed_child_returns
    (run : r.IsExecution (network G)) {n root m p e value t j tag core u tail}
    (path : ReportReturnPath G r (G.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (owner : G.source e = G.source p)
    (event : r.events.get? j = some (.internal (G.source p) (),u))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (e,.connect tag) :: tail)
    (searching : (r.stateAt j (.inl (G.source p))).phase = .searching)
    (named : (r.stateAt j (.inl (G.source p))).core = some core)
    (lower : tag < (r.stateAt j (.inl (G.source p))).level)
    (before : j < n) (steady : NoInstallation r (G.source p) (j+1) n)
    (counts : ∀ h < n, ProbeMessageInvariant G (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin G r actor h)) :
    ∃ a, j < a ∧ a < n ∧ ∃ d < n, ∃ origin : CountedDebitOrigin G r (G.source p) d,
      origin.epoch.requestSend = a ∧ origin.debit.port = e ∧ origin.epoch.mode = .searching ∧
      ReportReturnPath G r (G.target e) origin.debit.sentAt root m := by
  obtain ⟨queued,same⟩ := searching_absorption_stages_counted_request run event head searching named lower
  have next : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  exact path.staged_search_child_returns run sent rfl owner (next.symm ▸ queued)
    (next.symm ▸ same.symm) before steady counts origins

/-- The exact request underlying a counted child debit is the
child's latest searching installation at its physical Report send.
This allows the return-path construction to continue into that child. -/
theorem CountedDebitOrigin.searching_child_report_installation
    (run : r.IsExecution (network G)) {i n} (origin : CountedDebitOrigin G r i n) :
    ∃ child : ParentInstallation G r origin.debit.sentAt (G.reverse origin.debit.port),
      child.installation = origin.epoch.installation ∧ child.mode = .searching := by
  let d := origin.debit
  let epoch := origin.epoch
  obtain ⟨e,l,f,u,physical,_,_⟩ := origin.counted
  have same := physical.symm.trans epoch.sendEvent
  simp only [Option.some.injEq,Prod.mk.injEq,PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  have searching : epoch.mode = .searching := same.1.2.2.2.symm
  let x := G.target d.port
  let parent := G.reverse d.port
  have owner : G.source parent = x := G.source_reverse d.port
  have head := (inbox_occurrences_erase G run x epoch.installation).symm
  rw [epoch.installationHead,List.map_cons,searching] at head
  have post : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have after := service_head_effect run.2 epoch.installationEvent head
  have outCore : (r.stateAt (epoch.installation+1) (.inl x)).core = some epoch.core := by
    rw [post,after]
    exact dispatch_initiate_stores_core ..
  have outLevel : (r.stateAt (epoch.installation+1) (.inl x)).level = epoch.level := by
    rw [post,after]
    exact dispatch_initiate_sets_level ..
  have preserved := metadata_preserved_without_installation run epoch.beforeReport epoch.stable
  have childLevel : (r.stateAt d.sentAt (.inl x)).level = epoch.level := preserved.2.1.trans outLevel
  have childCore : (r.stateAt d.sentAt (.inl x)).core = some epoch.core := preserved.1.trans outCore
  have install : InstallsOn r (G.source parent) epoch.installation parent := by
    rw [owner]
    exact ⟨epoch.installedState,epoch.level,epoch.core,.searching,_,epoch.installationEvent,head⟩
  refine ⟨{
    installation := epoch.installation
    sentAt := epoch.requestSend
    mode := .searching
    core := epoch.core
    sentState := epoch.sendState
    delivery := epoch.requestDelivery
    deliveryLabels := epoch.installationLabels
    deliveryBeforeInstallation := epoch.beforeInstallation
    installedHead := ?_
    ordinal := ?_
    sendBeforeInstallation := epoch.beforeDelivery.trans epoch.beforeInstallation
    installedBeforeObservation := epoch.beforeReport
    actual := install
    epoch := ?_
    coreAtObservation := ?_
    sent := ?_
  },rfl,rfl⟩
  · rw [owner,childLevel,← searching]
    exact epoch.installationHead
  · simpa only [parent,G.reverse_reverse] using epoch.matchOrdinal
  · rw [owner]
    exact epoch.stable
  · rw [owner]
    exact childCore
  · rw [owner,childLevel,← searching]
    simpa only [parent,G.reverse_reverse] using epoch.sendEvent


end DistributedAlgorithms.GHS.Protocol

