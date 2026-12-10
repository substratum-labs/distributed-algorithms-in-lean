import DistributedAlgorithms.IOA.AsyncGHSWakePeerConnect

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A completed Connect service stages an Initiate on its input port.
In strict absorption the receiver has a positive level and a stored
core, so the coreless absorption branch is unreachable. -/
theorem completed_peer_connect_stages_reply
    (run : r.IsExecution (network G)) {j i p tag tail t}
    (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect tag) :: tail)
    (complete : CompletedConnect (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail} p tag) :
    ∃ level core mode, (p,Packet.initiate level core mode) ∈ (t (.inl i)).outbox := by
  let st : State Port := {r.stateAt j (.inl i) with inbox := tail}
  let woken := wake (G.incident i) G.weight st
  rw [service_head_effect run.2 service head]
  change ∃ level core mode, (p,Packet.initiate level core mode) ∈
    (receiveConnect (G.incident i) G.weight st p tag).outbox
  unfold receiveConnect
  dsimp only
  by_cases lower : tag < (wake (G.incident i) G.weight st).level
  · have named : woken.core ≠ none := by
      intro empty
      have well : SleepingCore st := sleeping_core_invariant.stateAt run j i
      have same : woken.core = st.core := by
        unfold woken wake
        split
        · split <;> rfl
        · rfl
      have wasEmpty : st.core = none := same.symm.trans empty
      have zero : st.level = 0 := coreless_level_invariant.stateAt run j i wasEmpty
      have stays := (wake_coreless_level well wasEmpty zero
        (ports := G.incident i) (w := G.weight)).2
      change (wake (G.incident i) G.weight st).level = 0 at stays
      omega
    rw [ite_eq_left lower]
    split
    · rename_i empty
      exact (named empty).elim
    · split
      · exact ⟨_,_,.searching,List.mem_append_right _ (List.mem_cons_self ..)⟩
      · exact ⟨_,_,.settled,List.mem_append_right _ (List.mem_cons_self ..)⟩
  · have marked : (wake (G.incident i) G.weight st).status p ≠ .basic := complete.resolve_left lower
    rw [ite_eq_right lower,ite_eq_right marked]
    exact ⟨_,_,.searching,List.mem_append_right _ (List.mem_cons_self ..)⟩

/-- Before it installs the exact request, the peer must physically send
the Initiate it staged in the earlier completed Connect service. -/
theorem ReportDebitOccurrence.completed_peer_connect_exchange_before_installation
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {j tag tail t}
    (earlier : j < epoch.installation)
    (service : r.events.get? j = some (.internal (G.target debit.port) (),t))
    (head : (r.stateAt j (.inl (G.target debit.port))).inbox =
      (G.reverse debit.port,.connect tag) :: tail)
    (complete : CompletedConnect (G.incident (G.target debit.port)) G.weight
      {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) tag) :
    ∃ b < epoch.installation, ∃ level core mode v,
      r.events.get? b = some (.send (G.reverse debit.port) (.initiate level core mode),v) ∧
      ∃ c < b, ∃ w, r.events.get? c = some (.send debit.port (.connect tag),w) := by
  let peer := G.target debit.port
  obtain ⟨level,core,mode,queued⟩ := completed_peer_connect_stages_reply run service head complete
  have start : r.stateAt (j+1) = t := by simp only [Path.stateAt,service]
  have part : Participates (process G peer) (r.stateAt epoch.installation (.inl peer))
      (.internal peer ()) (epoch.installedState (.inl peer)) :=
    (run.2 epoch.installation _ _ epoch.installationEvent).2 (.inl peer)
  have move : localStep G peer (r.stateAt epoch.installation (.inl peer)) (.internal peer ())
      (epoch.installedState (.inl peer)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
  have empty : (r.stateAt epoch.installation (.inl (G.target debit.port))).outbox = [] :=
    move.2.2.2.2.1
  obtain ⟨b,stagedBefore,before,v,sent⟩ := outgoing_disappearance_has_send run earlier
    (start.symm ▸ queued) (fun pending => List.not_mem_nil (empty ▸ pending))
  obtain ⟨_,c,prior,w,forward,_,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  rw [G.reverse_reverse] at forward
  exact ⟨b,before,level,core,mode,v,sent,c,prior.trans_le ((Nat.le_succ j).trans stagedBefore),w,forward⟩

/-- Before it installs the exact request, the peer must physically send
the Initiate it staged in the earlier completed Connect service. -/
theorem ReportDebitOccurrence.completed_peer_connect_reply_before_installation
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {j tag tail t}
    (earlier : j < epoch.installation)
    (service : r.events.get? j = some (.internal (G.target debit.port) (),t))
    (head : (r.stateAt j (.inl (G.target debit.port))).inbox =
      (G.reverse debit.port,.connect tag) :: tail)
    (complete : CompletedConnect (G.incident (G.target debit.port)) G.weight
      {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) tag) :
    ∃ b < epoch.installation, ∃ level core mode v,
      r.events.get? b = some (.send (G.reverse debit.port) (.initiate level core mode),v) := by
  obtain ⟨b,before,level,core,mode,v,sent,_⟩ :=
    debit.completed_peer_connect_exchange_before_installation epoch run earlier service head complete
  exact ⟨b,before,level,core,mode,v,sent⟩

/-- Any completed peer Connect service before the Report sender's exact
request installation forces a subsequent different parent at the
debiter. Both strict absorption and a successor announcement suffice. -/
theorem ReportDebitOccurrence.completed_peer_connect_requires_later_parent
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {j tag tail t}
    (earlier : j < epoch.installation)
    (service : r.events.get? j = some (.internal (G.target debit.port) (),t))
    (head : (r.stateAt j (.inl (G.target debit.port))).inbox =
      (G.reverse debit.port,.connect tag) :: tail)
    (complete : CompletedConnect (G.incident (G.target debit.port)) G.weight
      {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) tag) :
    ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
      (r.stateAt n (.inl i)).parent = some q := by
  obtain ⟨b,before,l,f,m,v,sent⟩ :=
    debit.completed_peer_connect_reply_before_installation epoch run earlier service head complete
  obtain ⟨_,_,k,q,_,u,_,rest,l,f,m,_,_,_,_,beforeDebit,different,_,_,localService,localHead,parent⟩ :=
    debit.earlier_peer_initiate_requires_later_parent run sent (before.trans epoch.beforeReport)
  exact ⟨k,beforeDebit,q,u,l,f,m,rest,different,localService,localHead,parent⟩

/-- The earlier peer Connect service for a sleeping request always
completes. Thus any Report debit attributed to that request needs a
later parent installation on another port, even after absorption. -/
theorem ReportDebitOccurrence.sleeping_request_requires_later_parent
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep) :
    ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
      (r.stateAt n (.inl i)).parent = some q := by
  obtain ⟨j,earlier,t,tag,tail,service,head,_⟩ :=
    debit.sleeping_successor_service_cases epoch run announcement stageBefore asleep
  exact debit.completed_peer_connect_requires_later_parent epoch run earlier service head
    (announcement.sleeping_peer_connect_ready run asleep head)

/-- If the forward Connect of an already-Branch announcement defers
at the peer, that service preceded the peer's own reverse Connect
send. Otherwise a completed peer service forces parent replacement. -/
theorem ReportDebitOccurrence.branch_request_requires_early_deferral_or_later_parent
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (branch : (r.stateAt a (.inl (G.source debit.port))).status debit.port = .branch) :
    (∃ j < epoch.installation, ∃ t tag tail,
      r.events.get? j = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt j (.inl (G.target debit.port))).inbox = (G.reverse debit.port,.connect tag) :: tail ∧
      ¬ CompletedConnect (G.incident (G.target debit.port)) G.weight
        {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) tag ∧
      ∃ b, j < b ∧ b < a ∧ ∃ remote v,
        r.events.get? b = some (.send (G.reverse debit.port) (.connect remote),v)) ∨
    (∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
      (r.stateAt n (.inl i)).parent = some q) := by
  obtain ⟨j,before,t,tag,tail,service,head,branches⟩ :=
    debit.branch_successor_service_cases epoch run announcement stageBefore branch
  rcases branches with defer | absorbed | ⟨_,replacement⟩
  · refine Or.inl ⟨j,before,t,tag,tail,service,head,defer,?_⟩
    obtain ⟨remote,rest,u,atA,front,_,_,_⟩ := announcement
    obtain ⟨_,b,sentBefore,v,sent,_,mark⟩ :=
      inbox_connect_has_level_witness run (front ▸ List.mem_cons_self ..)
    have later : j < b := by
      by_contra! after
      have atHead := branch_persists run.2 after mark
      change (r.stateAt j (.inl (G.target debit.port))).status (G.reverse debit.port) = .branch at atHead
      have kept := wake_keeps (G.incident (G.target debit.port)) G.weight
        {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) atHead
      exact defer (.inr (fun basic => by rw [basic] at kept; cases kept))
    exact ⟨b,later,sentBefore,remote,v,sent⟩
  · exact Or.inr
      (debit.completed_peer_connect_requires_later_parent epoch run before service head (.inl absorbed))
  · exact Or.inr replacement


end DistributedAlgorithms.GHS.Protocol

