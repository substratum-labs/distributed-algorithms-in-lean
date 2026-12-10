import DistributedAlgorithms.IOA.AsyncGHSReportRequestIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

private def isReport (payload : Port × Packet) : Bool :=
  match payload.2 with
  | .report _ => true
  | _ => false

omit [DecidableEq Port] in
private theorem count_report_relay (s : State Port) (clean : s.outbox.countP isReport = 0) :
    (relayReport s).outbox.countP isReport ≤ 1 := by
  unfold relayReport
  split
  · split
    · simp [clean]
    · simp [emit,isReport,List.countP_append,clean]
  · simp [clean]

omit [DecidableEq Port] in
private theorem count_report_probe (ports : List Port) (w : Port → Nat)
    (s : State Port) (clean : s.outbox.countP isReport = 0) :
    (probe ports w s).outbox.countP isReport ≤ 1 := by
  unfold probe
  split
  · exact count_report_relay {s with testing := none} clean
  · simp [emit,isReport,List.countP_append,clean]

private theorem wake_keeps_report_count (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).outbox.countP isReport = s.outbox.countP isReport := by
  unfold wake
  split
  · split
    · rfl
    · simp [emit,select,isReport,List.countP_append]
  · rfl

private theorem reject_keeps_report_count (s : State Port) (p : Port) :
    (rejectBasic s p).outbox.countP isReport = s.outbox.countP isReport := by
  unfold rejectBasic
  split <;> rfl

private theorem follow_keeps_report_count (s : State Port) :
    (followBest s).outbox.countP isReport = s.outbox.countP isReport := by
  unfold followBest
  split
  · rfl
  · split <;> simp [emit,select,isReport,List.countP_append]

omit [DecidableEq Port] in
private theorem update_keeps_report_count (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).outbox.countP isReport = s.outbox.countP isReport := by
  unfold updateBest
  split <;> rfl

private theorem service_stages_at_most_one_report (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (msg : Packet) (clean : s.outbox.countP isReport = 0) :
    (dispatch ports w s p msg).outbox.countP isReport ≤ 1 := by
  have awake := wake_keeps_report_count ports w s
  cases msg with
  | connect l =>
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · simp [select,awake,clean]
      · split <;> simp [emit,select,isReport,List.countP_append,awake,clean]
    · split
      · simp [defer,awake,clean]
      · simp [emit,isReport,List.countP_append,awake,clean]
  | initiate l f mode =>
    unfold dispatch receiveInitiate
    dsimp only
    split
    · apply count_report_probe
      simp [isReport,List.countP_append,Function.comp_def,clean]
    · simp [isReport,List.countP_append,Function.comp_def,clean]
  | test l f =>
    unfold dispatch receiveTest
    dsimp only
    split
    · simp [defer,awake,clean]
    · split
      · simp [emit,isReport,List.countP_append,awake,clean]
      · split
        · apply count_report_probe
          rw [reject_keeps_report_count,awake,clean]
        · simp [emit,isReport,List.countP_append,reject_keeps_report_count,awake,clean]
  | accept =>
    apply count_report_relay
    rw [update_keeps_report_count]
    exact clean
  | reject =>
    apply count_report_probe
    rw [reject_keeps_report_count,clean]
  | report v =>
    simp only [dispatch,receiveReport]
    split
    · apply count_report_relay
      rw [update_keeps_report_count]
      exact clean
    · split
      · simp [defer,clean]
      · split
        · simp [follow_keeps_report_count,clean]
        · split <;> simp [clean]
  | changeRoot =>
    simp [dispatch,follow_keeps_report_count,clean]

private theorem local_outbox_report_bound {G : Links Node Port}
    {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (old : s.outbox.countP isReport ≤ 1) :
    t.outbox.countP isReport ≤ 1 := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact old
    · rwa [wake_keeps_report_count]
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact old
  | send e m =>
    obtain ⟨_,_,tail,head,rfl⟩ := step
    rw [head,List.countP_cons] at old
    change tail.countP isReport ≤ 1
    omega
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,_,empty,rfl⟩ := step
    cases shape : s.inbox with
    | nil => simpa only [handle,shape] using old
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      simp only [handle,shape]
      exact service_stages_at_most_one_report _ _ _ _ _ (by simp [empty])

variable [DecidableEq Node]

/-- One service can stage at most one Report, and there can never be
two Reports waiting in the same initialized process outbox. -/
private theorem outbox_report_bound {G : Links Node Port} :
    (network G).IsInvariant (fun s => ∀ i, (s (.inl i)).outbox.countP isReport ≤ 1) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    simp [initialized,initial]
  · intro s a t _ old step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact old i
    · exact local_outbox_report_bound part (old i)

/-- The physical send of a Report removes the last queued Report
at that owner. -/
theorem report_send_drains_reports {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p w t}
    (sent : r.events.get? n = some (.send p (.report w),t)) :
    ∀ e v, (e,Packet.report v) ∉ (t (.inl (G.source p))).outbox := by
  let i := G.source p
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.send p (.report w))
      (t (.inl i)) := (run.2 n _ t sent).2 (.inl i)
  have move : localStep G i (r.stateAt n (.inl i)) (.send p (.report w)) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  obtain ⟨_,_,tail,head,rflLocal⟩ := move
  have count := (outbox_report_bound (G := G)).stateAt run n i
  rw [head,List.countP_cons] at count
  simp only [isReport,ite_true] at count
  intro e v pending
  have shape : (t (.inl (G.source p))).outbox = tail := congrArg State.outbox rflLocal
  have mem : (e,Packet.report v) ∈ tail := shape ▸ pending
  have positive : 0 < tail.countP isReport := List.countP_pos_iff.mpr ⟨_,mem,rfl⟩
  omega


/-- An input that can reopen the local Report computation after a
completed Report. A parent Report does not reopen it. -/
def RestartsReport (s : State Port) (p : Port) (msg : Packet) : Prop :=
  match msg with
  | .initiate .. => True
  | .report _ => s.parent ≠ some p
  | _ => False

private def ReportIdle (s : State Port) : Prop :=
  s.phase ≠ .asleep ∧ s.phase ≠ .searching ∧ s.testing = none ∧
    s.reportsDue = 0 ∧ s.outbox.countP isReport = 0

omit [DecidableEq Port] in
private theorem idle_nonreport_emit {s : State Port} {p : Port} {m : Packet}
    (old : ReportIdle s) (skip : isReport (p,m) = false) : ReportIdle (emit s p m) :=
  ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,
    by simp [emit,List.countP_append,skip,old.2.2.2.2]⟩

private theorem idle_follow (s : State Port) (old : ReportIdle s) : ReportIdle (followBest s) := by
  unfold followBest
  split
  · exact old
  · split
    · exact idle_nonreport_emit old rfl
    · exact idle_nonreport_emit (s := select s _) old rfl

private theorem idle_reject_mark (s : State Port) (p : Port) (old : ReportIdle s) :
    ReportIdle (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact old

private theorem idle_dispatch (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (msg : Packet) (old : ReportIdle s)
    (noRestart : ¬ RestartsReport s p msg)
    (noReply : testReply msg = false) :
    ReportIdle (dispatch ports w s p msg) := by
  cases msg with
  | connect l =>
    unfold dispatch receiveConnect
    simp only [wake,ite_eq_right old.1]
    split
    · split
      · exact old
      · rw [ite_eq_right old.2.1]
        exact idle_nonreport_emit (s := select s p) old rfl
    · split
      · exact old
      · exact idle_nonreport_emit old rfl
  | initiate l f m => exact (noRestart True.intro).elim
  | test l f =>
    unfold dispatch receiveTest
    simp only [wake,ite_eq_right old.1]
    split
    · exact old
    · split
      · exact idle_nonreport_emit old rfl
      · simp [old.2.2.1]
        exact idle_nonreport_emit (idle_reject_mark s p old) rfl
  | accept | reject => cases noReply
  | report v =>
    have parent : s.parent = some p := not_not.mp noRestart
    simp only [dispatch,receiveReport]
    simp only [ite_eq_right (not_not_intro parent),ite_eq_right old.2.1]
    split
    · exact idle_follow s old
    · split
      · exact ⟨Phase.noConfusion,Phase.noConfusion,old.2.2.1,old.2.2.2.1,old.2.2.2.2⟩
      · exact old
  | changeRoot => exact idle_follow s old

private theorem idle_dispatch_keeps_weight (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (msg : Packet) (old : ReportIdle s)
    (noRestart : ¬ RestartsReport s p msg) (noReply : testReply msg = false) :
    (dispatch ports w s p msg).bestWeight = s.bestWeight := by
  have selectWeight (u : State Port) (e : Port) : (select u e).bestWeight = u.bestWeight := rfl
  have rejectWeight (u : State Port) (e : Port) : (rejectBasic u e).bestWeight = u.bestWeight := by
    unfold rejectBasic
    split <;> rfl
  have followWeight (u : State Port) : (followBest u).bestWeight = u.bestWeight := by
    unfold followBest
    split
    · rfl
    · split <;> rfl
  cases msg with
  | connect l =>
    unfold dispatch receiveConnect
    simp only [wake,ite_eq_right old.1]
    split
    · split
      · exact selectWeight s p
      · split <;> rfl
    · split <;> rfl
  | initiate => exact (noRestart True.intro).elim
  | test l f =>
    unfold dispatch receiveTest
    simp only [wake,ite_eq_right old.1]
    split
    · rfl
    · split
      · rfl
      · simp only [old.2.2.1,reduceCtorEq,ite_false]
        exact rejectWeight s p
  | accept | reject => cases noReply
  | report v =>
    have parent : s.parent = some p := not_not.mp noRestart
    simp only [dispatch,receiveReport,ite_eq_right (not_not_intro parent),ite_eq_right old.2.1]
    split
    · exact followWeight s
    · split <;> rfl
  | changeRoot => exact followWeight s

omit [DecidableEq Node] in
private theorem local_idle_or_service {G : Links Node Port} {i : Node}
    {s t : State Port} {a : Action Node Port} (step : localStep G i s a t)
    (old : ReportIdle s) :
    (ReportIdle t ∧ t.bestWeight = s.bestWeight) ∨ ∃ p msg tail, a = .internal i () ∧ s.inbox = (p,msg) :: tail ∧
      (RestartsReport s p msg ∨ testReply msg = true) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    left
    unfold wakeInput
    split
    · exact ⟨old,rfl⟩
    · simpa only [wake,ite_eq_right old.1] using And.intro old (Eq.refl s.bestWeight)
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl ⟨old,rfl⟩
  | send =>
    obtain ⟨_,_,tail,head,rfl⟩ := step
    left
    have count := old.2.2.2.2
    rw [head,List.countP_cons] at count
    have zero : tail.countP isReport = 0 := by omega
    exact ⟨⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,zero⟩,rfl⟩
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,msg⟩ := entry
      by_cases restart : RestartsReport s p msg
      · exact Or.inr ⟨p,msg,tail,rfl,rfl,Or.inl restart⟩
      · cases reply : testReply msg
        · left
          have stable : ¬ RestartsReport {s with inbox := tail} p msg := by
            cases msg <;> exact restart
          simpa only [handle,head] using
            And.intro (idle_dispatch (G.incident j) G.weight {s with inbox := tail} p msg old stable reply)
              (idle_dispatch_keeps_weight (G.incident j) G.weight {s with inbox := tail} p msg old stable reply)
        · exact Or.inr ⟨p,msg,tail,rfl,rfl,Or.inr reply⟩

private theorem explicit_reply_needs_slot {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p msg}
    (mem : (p,msg) ∈ (r.stateAt n (.inl i)).inbox)
    (reply : testReply msg = true)
    (counts : ProbeMessageInvariant G (r.stateAt n)) :
    (r.stateAt n (.inl i)).testing ≠ none := by
  intro idle
  obtain ⟨owner,positive⟩ := buffered_count_positive G run n mem testReply reply
  have tracked := counts p
  rw [owner,idle] at tracked
  simp [probeMessages] at tracked
  omega

private theorem idle_after_report_send {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a p v t}
    (sent : r.events.get? a = some (.send p (.report v),t)) :
    ReportIdle (r.stateAt (a+1) (.inl (G.source p))) := by
  obtain ⟨_,owing,slot,phase,_⟩ := sent_report_has_ready_minimum run sent
  have part : Participates (process G (G.source p)) (r.stateAt a (.inl (G.source p)))
      (.send p (.report v)) (t (.inl (G.source p))) := (run.2 a _ t sent).2 (.inl (G.source p))
  have move : localStep G (G.source p) (r.stateAt a (.inl (G.source p)))
      (.send p (.report v)) (t (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,_,tail,_,effect⟩ := move
  have post : r.stateAt (a+1) = t := by simp only [Path.stateAt,sent]
  have drained : (t (.inl (G.source p))).outbox.countP isReport = 0 := by
    by_contra positive
    have someReport := List.countP_pos_iff.mp (Nat.pos_of_ne_zero positive)
    obtain ⟨⟨port,msg⟩,mem,report⟩ := someReport
    cases msg <;> simp only [isReport, Bool.false_eq_true] at report
    exact report_send_drains_reports run sent _ _ mem
  refine ⟨?_,?_,?_,?_,post.symm ▸ drained⟩
  · rw [post,effect,phase]
    decide
  · rw [post,effect,phase]
    decide
  · rw [post,effect]
    exact slot
  · rw [post,effect]
    exact owing


private theorem report_send_requires_restart_from_idle
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a b p w u}
    (idleAtStart : ReportIdle (r.stateAt a (.inl (G.source p))))
    (sent : r.events.get? b = some (.send p (.report w),u))
    (before : a ≤ b)
    (counts : ∀ k, a ≤ k → k < b → ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ t e msg tail,
      r.events.get? k = some (.internal (G.source p) (),t) ∧
      (r.stateAt k (.inl (G.source p))).inbox = (e,msg) :: tail ∧
      RestartsReport (r.stateAt k (.inl (G.source p))) e msg ∧
      (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
      (r.stateAt k (.inl (G.source p))).testing = none := by
  classical
  let i := G.source p
  by_contra! never
  have persistent (n : Nat) (start : a ≤ n) (finish : n ≤ b) :
      ReportIdle (r.stateAt n (.inl i)) := by
    induction start with
    | refl => exact idleAtStart
    | @step k start ih =>
      have old := ih ((Nat.le_succ k).trans finish)
      cases event : r.events.get? k with
      | none => simpa only [Path.stateAt,event] using old
      | some hit =>
        obtain ⟨action,t⟩ := hit
        have part : Participates (process G i) (r.stateAt k (.inl i)) action (t (.inl i)) :=
          (run.2 k action t event).2 (.inl i)
        unfold Participates at part
        have kept : ReportIdle (t (.inl i)) := by
          split at part
          · rwa [part]
          · rcases local_idle_or_service part old with idle | ⟨e,msg,tail,rfl,head,restart | reply⟩
            · exact idle.1
            · exact (never k start finish t e msg tail event head restart old.2.2.2.1 old.2.2.1).elim
            · have hasSlot := explicit_reply_needs_slot run (head ▸ List.mem_cons_self ..)
                reply (counts k start finish)
              exact (hasSlot old.2.2.1).elim
        simpa only [Path.stateAt,event] using kept
  have idle := persistent b before le_rfl
  have actual := sent_packet_in_outbox run sent
  have positive : 0 < (r.stateAt b (.inl i)).outbox.countP isReport :=
    List.countP_pos_iff.mpr ⟨_,actual,rfl⟩
  exact (Nat.ne_of_gt positive) idle.2.2.2.2


/-- Without a probe-count failure, a change to a physically reported
minimum has an actual intervening installation or a zero-count debit. -/
theorem reported_minimum_retained_or_restart
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a b p v t}
    (sent : r.events.get? a = some (.send p (.report v),t))
    (ordered : a ≤ b)
    (counts : ∀ k, a < k → k < b → ProbeMessageInvariant G (r.stateAt k)) :
    (r.stateAt b (.inl (G.source p))).bestWeight = v ∨
      ∃ k, a < k ∧ k < b ∧ ∃ t e msg tail,
        r.events.get? k = some (.internal (G.source p) (),t) ∧
        (r.stateAt k (.inl (G.source p))).inbox = (e,msg) :: tail ∧
        RestartsReport (r.stateAt k (.inl (G.source p))) e msg ∧
        (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
        (r.stateAt k (.inl (G.source p))).testing = none := by
  classical
  let i := G.source p
  have weight := (sent_report_has_ready_minimum run sent).1
  rcases lt_or_eq_of_le ordered with interval | equal
  · by_cases restart : ∃ k, a < k ∧ k < b ∧ ∃ t e msg tail,
          r.events.get? k = some (.internal i (),t) ∧
          (r.stateAt k (.inl i)).inbox = (e,msg) :: tail ∧
          RestartsReport (r.stateAt k (.inl i)) e msg ∧
          (r.stateAt k (.inl i)).reportsDue = 0 ∧
          (r.stateAt k (.inl i)).testing = none
    · exact Or.inr restart
    · left
      have part : Participates (process G i) (r.stateAt a (.inl i))
          (.send p (.report v)) (t (.inl i)) := (run.2 a _ t sent).2 (.inl i)
      have move : localStep G i (r.stateAt a (.inl i)) (.send p (.report v)) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
      obtain ⟨_,_,_,_,effect⟩ := move
      have baseWeight : (r.stateAt (a+1) (.inl i)).bestWeight = v := by
        simpa only [Path.stateAt,sent,effect] using weight
      have kept (n : Nat) (first : a+1 ≤ n) (last : n ≤ b) :
          ReportIdle (r.stateAt n (.inl i)) ∧ (r.stateAt n (.inl i)).bestWeight = v := by
        induction first with
        | refl => exact ⟨idle_after_report_send run sent,baseWeight⟩
        | @step k start ih =>
          have old := ih ((Nat.le_succ k).trans last)
          cases event : r.events.get? k with
          | none => simpa only [Path.stateAt,event] using old
          | some hit =>
            obtain ⟨action,u⟩ := hit
            have participation : Participates (process G i) (r.stateAt k (.inl i)) action
                (u (.inl i)) := (run.2 k action u event).2 (.inl i)
            unfold Participates at participation
            have current : ReportIdle (u (.inl i)) ∧ (u (.inl i)).bestWeight = v := by
              split at participation
              · rwa [participation]
              · rcases local_idle_or_service participation old.1 with steady |
                    ⟨e,msg,tail,rfl,head,reopens | reply⟩
                · exact ⟨steady.1,steady.2.trans old.2⟩
                · exact (restart ⟨k,start,last,u,e,msg,tail,event,head,reopens,
                    old.1.2.2.2.1,old.1.2.2.1⟩).elim
                · have slot := explicit_reply_needs_slot run (head ▸ List.mem_cons_self ..) reply (counts k start last)
                  exact (slot old.1.2.2.1).elim
            simpa only [Path.stateAt,event] using current
      exact (kept b interval le_rfl).2
  · exact Or.inl (equal ▸ weight)

/-- After a physical Report, another physical Report from the same
process requires an intervening Initiate service or nonparent
Report. This uses the probe-count invariant along the interval,
which rules out receiving a probe reply while the slot is empty. -/
theorem two_reports_require_intervening_input
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a b p q v w t u}
    (first : r.events.get? a = some (.send p (.report v),t))
    (second : r.events.get? b = some (.send q (.report w),u))
    (ordered : a < b) (sameSender : G.source q = G.source p)
    (counts : ∀ k, a < k → k < b → ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k, a < k ∧ k < b ∧ ∃ t e msg tail,
      r.events.get? k = some (.internal (G.source p) (),t) ∧
      (r.stateAt k (.inl (G.source p))).inbox = (e,msg) :: tail ∧
      RestartsReport (r.stateAt k (.inl (G.source p))) e msg ∧
      (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
      (r.stateAt k (.inl (G.source p))).testing = none := by
  have idle := idle_after_report_send run first
  have idle' : ReportIdle (r.stateAt (a+1) (.inl (G.source q))) := by
    rw [sameSender]
    exact idle
  have reopened := report_send_requires_restart_from_idle run idle' second ordered counts
  rwa [sameSender] at reopened

/-- A repeated Report from the same installation requires an actual
nonparent Report debit at zero outstanding requests. -/
theorem repeated_report_without_installation_requires_zero_debit
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a b p q v w t u}
    (first : r.events.get? a = some (.send p (.report v),t))
    (second : r.events.get? b = some (.send q (.report w),u))
    (ordered : a < b) (sameSender : G.source q = G.source p)
    (counts : ∀ k, a < k → k < b → ProbeMessageInvariant G (r.stateAt k))
    (stable : NoInstallation r (G.source p) (a+1) b) :
    ∃ k, a < k ∧ k < b ∧
      (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
      (r.stateAt k (.inl (G.source p))).testing = none ∧
      Nonempty (ReportDebitOccurrence G r (G.source p) k) := by
  obtain ⟨k,prior,before,t,e,msg,tail,event,head,reopened,zero,slot⟩ :=
    two_reports_require_intervening_input run first second ordered sameSender counts
  cases msg with
  | initiate l f mode =>
    exact (stable k prior before t e l f mode tail event head).elim
  | report value =>
    exact ⟨k,prior,before,zero,slot,nonparent_report_has_debit_occurrence run event head reopened⟩
  | connect | test | accept | reject | changeRoot => exact reopened.elim


/-- A settled installation entered with no outstanding child report
or test slot cannot by itself generate a later Report. If the
installed state is retained until that send, an intervening debit
at zero must have reopened it. -/
theorem quiet_settled_installation_report_requires_zero_debit
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j a p v t u q tail level core}
    (install : r.events.get? j = some (.internal (G.source p) (),t))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (q,.initiate level core .settled) :: tail)
    (owing : (r.stateAt j (.inl (G.source p))).reportsDue = 0)
    (slot : (r.stateAt j (.inl (G.source p))).testing = none)
    (sent : r.events.get? a = some (.send p (.report v),u))
    (earlier : j < a)
    (stable : NoInstallation r (G.source p) (j+1) a)
    (counts : ∀ k, j < k → k < a → ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k, j < k ∧ k < a ∧ (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
      Nonempty (ReportDebitOccurrence G r (G.source p) k) := by
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,install]
  have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p)))
      (.internal (G.source p) ()) (t (.inl (G.source p))) :=
    (run.2 j _ t install).2 (.inl (G.source p))
  have localStep' : localStep G (G.source p) (r.stateAt j (.inl (G.source p)))
      (.internal (G.source p) ()) (t (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have empty := localStep'.2.2.2.2.1
  have idle : ReportIdle (r.stateAt (j+1) (.inl (G.source p))) := by
    rw [post,service_head_effect run.2 install head]
    simp [ReportIdle,dispatch,receiveInitiate,slot,owing,empty,isReport,Function.comp_def]
  obtain ⟨k,prior,before,t',e,msg,rest,event,front,reopened,zero,_⟩ :=
    report_send_requires_restart_from_idle run idle sent earlier counts
  cases msg with
  | initiate l f m => exact (stable k prior before t' e l f m rest event front).elim
  | report value =>
    exact ⟨k,prior,before,zero,nonparent_report_has_debit_occurrence run event front reopened⟩
  | connect | test | accept | reject | changeRoot => exact reopened.elim


end DistributedAlgorithms.GHS.Protocol

