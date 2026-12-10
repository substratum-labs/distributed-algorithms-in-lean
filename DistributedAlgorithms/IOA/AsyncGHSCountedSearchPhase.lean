import DistributedAlgorithms.IOA.AsyncGHSReportCreditInterruption

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def noCounted (s : State Port) : Prop :=
  s.outbox.countP (childSearchAt s.level) = 0

omit [DecidableEq Port] in
private theorem noCounted_emit {s : State Port} {p : Port} {m : Packet}
    (prior : noCounted s) (other : childSearchAt s.level (p,m) = false) :
    noCounted (emit s p m) := by
  unfold noCounted at prior ⊢
  simp [emit,List.countP_append,prior,other]

omit [DecidableEq Port] in
private theorem noCounted_relay {s : State Port} (prior : noCounted s) :
    noCounted (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact prior
    · exact noCounted_emit (s := {s with phase := .settled}) prior rfl
  · exact prior

omit [DecidableEq Port] in
private theorem noCounted_probe {s : State Port} {ports : List Port} {w : Port → Nat}
    (prior : noCounted s) : noCounted (probe ports w s) := by
  unfold probe
  split
  · exact noCounted_relay (s := {s with testing := none}) prior
  · exact noCounted_emit (s := {s with testing := some _}) prior rfl

private theorem noCounted_follow {s : State Port} (prior : noCounted s) :
    noCounted (followBest s) := by
  unfold followBest
  split
  · exact prior
  · split
    · exact noCounted_emit prior rfl
    · exact noCounted_emit (s := select s _) prior rfl

private theorem noCounted_wake {s : State Port} {ports : List Port} {w : Port → Nat}
    (empty : s.outbox = []) : noCounted (wake ports w s) := by
  unfold wake
  split
  · split <;> simp [noCounted,empty,emit,select,childSearchAt]
  · simp [noCounted,empty]

private theorem noCounted_reject {s : State Port} {p : Port} (prior : noCounted s) :
    noCounted (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact prior

omit [DecidableEq Port] in
private theorem noCounted_update {s : State Port} {p : Port} {v : Option Nat} (prior : noCounted s) :
    noCounted (updateBest s p v) := by
  unfold updateBest
  split <;> exact prior

omit [DecidableEq Port] in
private theorem positive_probe_preserves_searching {s : State Port} {ports : List Port} {w : Port → Nat}
    (phase : s.phase = .searching) (positive : 0 < s.reportsDue) :
    (probe ports w s).phase = .searching := by
  unfold probe
  split
  · unfold relayReport
    split
    · rename_i complete
      exact (Nat.ne_of_gt positive complete.1).elim
    · exact phase
  · exact phase

private theorem nonsearching_dispatch_noCounted {s : State Port}
    (ports : List Port) (w : Port → Nat) (p : Port) (m : Packet) (empty : s.outbox = [])
    (phase : (dispatch ports w s p m).phase ≠ .searching) :
    noCounted (dispatch ports w s p m) := by
  have emptyCount : noCounted s := by simp [noCounted,empty]
  have woken : noCounted (wake ports w s) := noCounted_wake empty
  cases m with
  | connect level =>
    simp only [dispatch,receiveConnect] at phase ⊢
    by_cases lower : level < (wake ports w s).level
    · rw [ite_eq_left lower] at phase ⊢
      cases name : (wake ports w s).core with
      | none => simpa only [name,noCounted,select] using woken
      | some value =>
        simp only [name] at phase ⊢
        by_cases searching : (wake ports w s).phase = .searching
        · rw [ite_eq_left searching] at phase
          exact (phase searching).elim
        · rw [ite_eq_right searching]
          exact noCounted_emit (s := select (wake ports w s) p) woken rfl
    · rw [ite_eq_right lower]
      split
      · exact woken
      · exact noCounted_emit woken (by simp [childSearchAt])
  | initiate level core mode =>
    let children := ports.filter (fun e => e != p && s.status e == .branch)
    cases mode with
    | settled =>
      simp [dispatch,receiveInitiate,noCounted,empty,childSearchAt,Function.comp_def]
    | searching =>
      simp only [dispatch,receiveInitiate,ite_true] at phase ⊢
      by_cases childrenEmpty : children = []
      · apply noCounted_probe
        change (s.outbox ++ children.map (fun e => (e,Packet.initiate level core .searching))).countP
          (childSearchAt level) = 0
        simp [empty,childrenEmpty]
      · apply (phase (positive_probe_preserves_searching rfl ?_)).elim
        change 0 < s.reportsDue + children.length
        have positive := List.length_pos_iff.mpr childrenEmpty
        omega
  | test level core =>
    simp only [dispatch,receiveTest]
    split
    · exact woken
    · split
      · exact noCounted_emit woken rfl
      · split
        · exact noCounted_probe (noCounted_reject woken)
        · exact noCounted_emit (noCounted_reject woken) rfl
  | accept => exact noCounted_relay (noCounted_update (s := {s with testing := none}) emptyCount)
  | reject => exact noCounted_probe (noCounted_reject emptyCount)
  | report value =>
    simp only [dispatch,receiveReport]
    split
    · exact noCounted_relay (noCounted_update (s := {s with reportsDue := s.reportsDue - 1}) emptyCount)
    · split
      · exact emptyCount
      · split
        · exact noCounted_follow emptyCount
        · split <;> exact emptyCount
  | changeRoot => exact noCounted_follow emptyCount

omit [DecidableEq Node] in
private theorem nonsearching_local_noCounted {s t : State Port} {i : Node} {a : Action Node Port}
    (move : localStep G i s a t) (sleeping : s.phase = .asleep → s.outbox = [])
    (prior : s.phase ≠ .searching → noCounted s) (after : t.phase ≠ .searching) :
    noCounted t := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput at after ⊢
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at after ⊢
      exact prior after
    · rw [ite_eq_right stopped] at after ⊢
      by_cases asleep : s.phase = .asleep
      · exact noCounted_wake (sleeping asleep)
      · rw [wake,ite_eq_right asleep] at after ⊢
        exact prior after
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact prior after
  | send p msg =>
    obtain ⟨_,_,tail,head,rfl⟩ := move
    have before := prior after
    unfold noCounted at before ⊢
    rw [head,List.countP_cons] at before
    dsimp only
    omega
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,empty,rfl⟩ := move
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      rw [handle,head] at after ⊢
      exact nonsearching_dispatch_noCounted _ _ _ _ empty after

private theorem nonsearching_outbox_zero (run : r.IsExecution (network G)) {i} (k : Nat) :
    (r.stateAt k (.inl i)).phase ≠ .searching → noCounted (r.stateAt k (.inl i)) := by
  induction k with
  | zero => simp [Path.stateAt,show r.start (.inl i) = initial from run.1 (.inl i),noCounted,initial]
  | succ k ih =>
    intro after
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih (by simpa only [Path.stateAt,event] using after)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have part := (run.2 k _ _ event).2 (.inl i)
      unfold Participates at part
      rw [post] at after ⊢
      split at part
      · rw [part]
        exact ih (part ▸ after)
      · exact nonsearching_local_noCounted part (fun asleep => (sleeping_quiet_at run k i asleep).1) ih after

/-- No actual same-level searching request is queued after a node
has left searching. This also applies before a physical Report send. -/
theorem nonsearching_outbox_has_no_counted_request
    (run : r.IsExecution (network G)) {i k p f}
    (idle : (r.stateAt k (.inl i)).phase ≠ .searching) :
    (p,Packet.initiate (r.stateAt k (.inl i)).level f .searching) ∉
      (r.stateAt k (.inl i)).outbox := by
  intro queued
  have counted : childSearchAt (r.stateAt k (.inl i)).level
      (p,Packet.initiate (r.stateAt k (.inl i)).level f .searching) = true := by
    simp [childSearchAt]
  exact (List.countP_eq_zero.mp (nonsearching_outbox_zero run k idle) _ queued) counted

/-- Only an actual searching sender can physically send a counted
same-level search. A successor announcement has no such restriction. -/
theorem CountedSearchSend.sender_searching {i n}
    (request : CountedSearchSend (G := G) r i n) (run : r.IsExecution (network G)) :
    (r.stateAt n (.inl i)).phase = .searching := by
  by_contra nonsearching
  obtain ⟨p,l,f,t,event,owner,level⟩ := request
  have queued := sent_packet_in_outbox run event
  rw [owner] at queued
  have counted : childSearchAt (r.stateAt n (.inl i)).level
      (p,Packet.initiate l f .searching) = true := by simp [childSearchAt,level]
  have positive := List.countP_pos_iff.mpr ⟨_,queued,counted⟩
  have zero := nonsearching_outbox_zero run n nonsearching
  unfold noCounted at zero
  rw [zero] at positive
  exact (Nat.lt_irrefl 0) positive

/-- An outstanding counted request of a positively inherited settled
epoch was sent before its actual search interruption. Its exact return
occurs after the observed installation on a nonparent port. Both
chronologies refer to the same physical request. -/
theorem DebitRequestEpoch.inherited_return_crosses_absorption_interruption
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (counts : ∀ k < debit.sentAt, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k < debit.sentAt → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k))
    (inherited : 0 < (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue) :
    let peer := G.target debit.port
    ∃ j ≤ epoch.installation, ∃ p l f t tail,
      r.events.get? j = some (.internal peer (),t) ∧
      (r.stateAt j (.inl peer)).inbox = (p,.initiate l f .settled) :: tail ∧
      (r.stateAt j (.inl peer)).phase = .searching ∧
      (∃ root stage, stage < j ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
        Relation.ReflTransGen (CompletedSettledHop G r j l f)
          (G.source root) (G.source (G.reverse p))) ∧
      ∃ a < j, CountedSearchSend (G := G) r peer a ∧
        ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧
          ∃ answer : CountedDebitOrigin G r peer k,
            answer.epoch.requestSend = a ∧ answer.debit.port ≠ G.reverse debit.port ∧
            ∃ stage u, k ≤ stage ∧ stage < debit.sentAt ∧
              r.events.get? stage = some (.internal peer (),u) ∧
              ∀ h, stage < h → h ≤ debit.sentAt →
                (G.reverse debit.port,Packet.report debit.value) ∈ (r.stateAt h (.inl peer)).outbox := by
  let peer := G.target debit.port
  have positive (k : Nat) (before : k < debit.sentAt) (actor : Node) (observed : ChildReportDebit r actor k) :
      0 < (r.stateAt k (.inl actor)).reportsDue :=
    counted_origins_exclude_zero_debit run (fun h past => counts h (past.trans before))
      (fun v h past => origins v h (past.trans_lt before)) observed
  have part : Participates (process G peer) (r.stateAt epoch.installation (.inl peer))
      (.internal peer ()) (epoch.installedState (.inl peer)) :=
    (run.2 epoch.installation _ _ epoch.installationEvent).2 (.inl peer)
  have move : localStep G peer (r.stateAt epoch.installation (.inl peer))
      (.internal peer ()) (epoch.installedState (.inl peer)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
  obtain ⟨a,before,request,unanswered⟩ := positive_drained_report_counter_has_unanswered_request run
    (fun k past => positive k (past.trans epoch.beforeReport) peer) move.2.2.2.2.1 inherited
  have laterReturn := (epoch.inherited_counted_request_iff_exact_return run settled counts origins).mp
    ⟨before,request,unanswered⟩
  obtain ⟨j,earlier,p,l,f,t,tail,handler,head,searching,_,interval,_,root⟩ :=
    epoch.inherited_count_has_absorption_interruption run settled
      (fun k past => positive k (past.trans epoch.beforeReport)) inherited
  have requestBefore : a < j := by
    rcases lt_trichotomy a j with earlier | equal | later
    · exact earlier
    · obtain ⟨e,tag,name,u,sent,_,_⟩ := request
      have sameEvent := congrArg Prod.fst (Option.some.inj (sent.symm.trans (equal ▸ handler)))
      cases sameEvent
    · exact ((interval a later before.le).1 (request.sender_searching run)).elim
  obtain ⟨k,after,beforeSend,answer,same,different⟩ := laterReturn
  obtain ⟨stage,stageBefore,u,_,_,_,service,_,_,queued⟩ :=
    sent_report_has_actual_staging_window run debit.sendEvent
  rw [G.source_reverse] at service queued
  have beforeStage : k ≤ stage := by
    by_contra! tooLate
    have part : Participates (process G peer) (r.stateAt k (.inl peer))
        (.internal peer ()) (answer.debit.serviceState (.inl peer)) :=
      (run.2 k _ _ answer.debit.serviceEvent).2 (.inl peer)
    have move : localStep G peer (r.stateAt k (.inl peer))
        (.internal peer ()) (answer.debit.serviceState (.inl peer)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
    exact List.not_mem_nil (move.2.2.2.2.1 ▸ queued k tooLate beforeSend.le)
  exact ⟨j,earlier,p,l,f,t,tail,handler,head,searching,root,a,requestBefore,request,
    k,after,beforeSend,answer,same,different,stage,u,beforeStage,stageBefore,service,queued⟩


end DistributedAlgorithms.GHS.Protocol

