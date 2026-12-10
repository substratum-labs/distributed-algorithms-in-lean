import DistributedAlgorithms.IOA.AsyncGHSBranchCutBasic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

private def NoQueuedReport (s : State Port) : Prop :=
  ∀ e v, (e,Packet.report v) ∉ s.outbox

/-- A Report in the outbox records the sender's current best and the
completed local search checks that made it eligible for reporting. -/
def QueuedReportSnapshot (s : State Port) : Prop :=
  ∀ e v, (e,Packet.report v) ∈ s.outbox →
    s.bestWeight = v ∧ s.reportsDue = 0 ∧ s.testing = none ∧ s.phase = .settled

omit [DecidableEq Port] in
private theorem noReport_emit {s : State Port} {e : Port} {m : Packet}
    (old : NoQueuedReport s) (different : ∀ v, m ≠ .report v) :
    NoQueuedReport (emit s e m) := by
  intro p v queued
  rcases List.mem_append.mp queued with prior | added
  · exact old p v prior
  · exact different v (congrArg Prod.snd (List.mem_singleton.mp added)).symm

private theorem noReport_wake {ports : List Port} {w : Port → Nat} {s : State Port}
    (old : NoQueuedReport s) : NoQueuedReport (wake ports w s) := by
  unfold wake
  split
  · split
    · exact old
    · exact noReport_emit old (by simp)
  · exact old

private theorem noReport_reject {s : State Port} {p : Port}
    (old : NoQueuedReport s) : NoQueuedReport (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact old

omit [DecidableEq Port] in
private theorem noReport_update {s : State Port} {p : Port} {v : Option Nat}
    (old : NoQueuedReport s) : NoQueuedReport (updateBest s p v) := by
  unfold updateBest
  split <;> exact old

private theorem noReport_follow {s : State Port} (old : NoQueuedReport s) :
    NoQueuedReport (followBest s) := by
  unfold followBest
  split
  · exact old
  · split <;> exact noReport_emit old (by simp)

omit [DecidableEq Port] in
private theorem reports_relay {s : State Port} (old : NoQueuedReport s) :
    QueuedReportSnapshot (relayReport s) := by
  unfold relayReport
  split
  · rename_i eligible
    split
    · exact fun e v mem => (old e v mem).elim
    · intro e v mem
      rcases List.mem_append.mp mem with prior | fresh
      · exact (old e v prior).elim
      · have payload := congrArg Prod.snd (List.mem_singleton.mp fresh)
        exact ⟨Packet.report.inj payload.symm,eligible.1,eligible.2,rfl⟩
  · exact fun e v mem => (old e v mem).elim

omit [DecidableEq Port] in
private theorem reports_probe {ports : List Port} {w : Port → Nat} {s : State Port}
    (old : NoQueuedReport s) : QueuedReportSnapshot (probe ports w s) := by
  unfold probe
  split
  · exact reports_relay (s := {s with testing := none}) old
  · exact fun e v mem => (noReport_emit (s := {s with testing := some _}) old (by simp) e v mem).elim

private theorem reports_dispatch {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} (m : Packet) (empty : s.outbox = []) :
    QueuedReportSnapshot (dispatch ports w s p m) := by
  have clean : NoQueuedReport s := by simp [NoQueuedReport,empty]
  have woken : NoQueuedReport (wake ports w s) := noReport_wake clean
  have discarded {t : State Port} (noneQueued : NoQueuedReport t) :
      QueuedReportSnapshot t := fun e v mem => (noneQueued e v mem).elim
  cases m with
  | connect level =>
    apply discarded
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · exact woken
      · split <;> exact noReport_emit woken (by simp)
    · split
      · exact woken
      · exact noReport_emit woken (by simp)
  | initiate level core mode =>
    have forwarded {e : Port} {v : Option Nat} {children : List Port}
        (mem : (e,Packet.report v) ∈
          s.outbox ++ children.map (fun d => (d,Packet.initiate level core mode))) : False := by
      rw [empty,List.nil_append] at mem
      obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
      cases congrArg Prod.snd eq
    unfold dispatch receiveInitiate
    dsimp only
    split
    · exact reports_probe (fun _ _ mem => forwarded mem)
    · exact discarded (fun _ _ mem => forwarded mem)
  | test level core =>
    unfold dispatch receiveTest
    dsimp only
    split
    · exact discarded woken
    · split
      · exact discarded (noReport_emit woken (by simp))
      · split
        · exact reports_probe (noReport_reject woken)
        · exact discarded (noReport_emit (noReport_reject woken) (by simp))
  | accept =>
    exact reports_relay (noReport_update (s := {s with testing := none}) clean)
  | reject =>
    exact reports_probe (noReport_reject clean)
  | report value =>
    unfold dispatch receiveReport
    dsimp only
    split
    · exact reports_relay (noReport_update (s := {s with reportsDue := s.reportsDue - 1}) clean)
    · split
      · exact discarded clean
      · split
        · exact discarded (noReport_follow clean)
        · split <;> exact discarded clean
  | changeRoot =>
    exact discarded (noReport_follow clean)

omit [DecidableEq Node] in
private theorem local_keeps_report_snapshot {G : Links Node Port}
    {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (old : QueuedReportSnapshot s) :
    QueuedReportSnapshot t := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact old
    · by_cases asleep : s.phase = .asleep
      · have clean : NoQueuedReport s := by
          intro e v mem
          exact Phase.asleep.noConfusion (asleep.symm.trans (old e v mem).2.2.2)
        exact fun e v mem => (noReport_wake clean e v mem).elim
      · simp only [wake,ite_eq_right asleep]
        exact old
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact old
  | send =>
    obtain ⟨_,_,_,front,rfl⟩ := step
    exact fun e v mem => old e v (front ▸ List.mem_cons_of_mem _ mem)
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,empty,rfl⟩ := step
    cases head : s.inbox with
    | nil => simpa only [handle,head] using old
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      simp only [handle,head]
      exact reports_dispatch m empty

theorem report_snapshot_invariant {G : Links Node Port} :
    (network G).IsInvariant (fun s => ∀ i, QueuedReportSnapshot (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    simp [initialized,QueuedReportSnapshot,initial]
  · intro s a t _ old step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact old i
    · exact local_keeps_report_snapshot part (old i)

/-- The physical Report still advertises the sender's exact stored
minimum while the sender is settled and has no outstanding local
test or expected child report. -/
theorem sent_report_has_ready_minimum {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e v t}
    (sent : r.events.get? n = some (.send e (.report v),t)) :
    let sender := r.stateAt n (.inl (G.source e))
    sender.bestWeight = v ∧ sender.reportsDue = 0 ∧ sender.testing = none ∧
      sender.phase = .settled ∧ sender.parent = some e := by
  obtain ⟨weight,remaining,slot,phase⟩ := report_snapshot_invariant.stateAt run n _ e v
    (sent_packet_in_outbox run sent)
  exact ⟨weight,remaining,slot,phase,sent_report_uses_parent run sent⟩


/-- A buffered Report has a real sender snapshot with the advertised
minimum. This need not be the sender's state at receipt or service. -/
theorem buffered_report_has_sender_snapshot {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p v}
    (buffered : (p,Packet.report v) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ a d t u, a < d ∧ d < n ∧
      r.events.get? a = some (.send (G.reverse p) (.report v),t) ∧
      r.events.get? d = some (.receive (G.reverse p) (.report v),u) ∧
      let sender := r.stateAt a (.inl (G.target p))
      sender.bestWeight = v ∧ sender.reportsDue = 0 ∧ sender.testing = none ∧
        sender.phase = .settled ∧ sender.parent = some (G.reverse p) := by
  obtain ⟨owner,d,before,u,received⟩ := inbox_packet_has_receive run n buffered
  obtain ⟨a,earlier,t,sent,_⟩ := receive_has_wire_residence run received
  have snapshot := sent_report_has_ready_minimum run sent
  refine ⟨owner,a,d,t,u,earlier,before,sent,received,?_⟩
  exact Eq.mp (congrArg (fun node =>
    let sender := r.stateAt a (.inl node)
    sender.bestWeight = v ∧ sender.reportsDue = 0 ∧ sender.testing = none ∧
      sender.phase = .settled ∧ sender.parent = some (G.reverse p))
    (G.source_reverse p)) snapshot

/-- Input cases that may freshly stage a Report. A report generated
by another Report requires a nonparent input port. -/
def ReportTrigger (ports : List Port) (w : Port → Nat) (s : State Port) (p : Port) :
    Packet → Prop
  | .initiate .. | .accept | .reject => True
  | .test l _ => l ≤ (wake ports w s).level
  | .report _ => s.parent ≠ some p
  | _ => False

private theorem report_queue_has_trigger {ports : List Port} {w : Port → Nat}
    {s : State Port} {p q : Port} {m : Packet} {v : Option Nat}
    (notQueued : NoQueuedReport s) (queued : (q,.report v) ∈ (dispatch ports w s p m).outbox) :
    ReportTrigger ports w s p m := by
  cases m with
  | initiate | accept | reject => trivial
  | connect level =>
    have awake : NoQueuedReport (wake ports w s) := noReport_wake notQueued
    have none : NoQueuedReport (receiveConnect ports w s p level) := by
      unfold receiveConnect
      dsimp only
      split
      · split
        · exact awake
        · split <;> exact noReport_emit awake (by simp)
      · split
        · exact awake
        · exact noReport_emit awake (by simp)
    exact (none q v queued).elim
  | changeRoot => exact (noReport_follow notQueued q v queued).elim
  | test l f =>
    change l ≤ (wake ports w s).level
    by_contra! early
    change (q,.report v) ∈ (receiveTest ports w s p l f).outbox at queued
    have noReport : NoQueuedReport (wake ports w s) := noReport_wake notQueued
    simp only [receiveTest,ite_eq_left early,defer] at queued
    exact noReport q v queued
  | report best =>
    change s.parent ≠ some p
    intro parent
    change (q,.report v) ∈ (receiveReport s p best).outbox at queued
    unfold receiveReport at queued
    rw [ite_eq_right (not_not_intro parent)] at queued
    split at queued
    · exact notQueued q v queued
    · split at queued
      · exact noReport_follow notQueued q v queued
      · split at queued <;> exact notQueued q v queued

/-- A physical Report comes from one actual handler, and its pair
is continuously queued after the handler through the send prestate. -/
theorem sent_report_has_actual_staging_window {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e v t}
    (sent : r.events.get? n = some (.send e (.report v),t)) :
    ∃ j < n, ∃ u p packet tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: tail ∧
      ReportTrigger (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail} p packet ∧
      ∀ k, j < k → k ≤ n → (e,Packet.report v) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨j,prior,a,u,event,fresh,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  let i := G.source e
  let s : State Port := r.stateAt j (.inl i)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) prior).1
  have part : Participates (process G i) s a (u (.inl i)) :=
    (run.2 j a u event).2 (.inl i)
  change (e,Packet.report v) ∉ s.outbox at fresh
  change (e,Packet.report v) ∈ (u (.inl i)).outbox at staged
  unfold Participates at part
  split at part
  · rw [part] at staged
    exact (fresh staged).elim
  · have step : localStep G i s a (u (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke k x =>
      cases x
      obtain ⟨_,effect⟩ := step
      have pending : (e,Packet.report v) ∈ (wakeInput G i s).outbox := effect ▸ staged
      unfold wakeInput at pending
      split at pending
      · exact (fresh pending).elim
      · unfold wake at pending
        split at pending
        · split at pending
          · exact (fresh pending).elim
          · change (e,Packet.report v) ∈ s.outbox ++ [(_,Packet.connect 0)] at pending
            rcases List.mem_append.mp pending with earlier | changed
            · exact (fresh earlier).elim
            · cases congrArg Prod.snd (List.mem_singleton.mp changed)
        · exact (fresh pending).elim
    | stop | receive =>
      obtain ⟨_,effect⟩ := step
      rw [effect] at staged
      exact (fresh staged).elim
    | send q msg =>
      obtain ⟨_,_,rest,front,effect⟩ := step
      have retained : (e,Packet.report v) ∈ rest := by
        rw [effect] at staged
        exact staged
      exact (fresh (front ▸ List.mem_cons_of_mem _ retained)).elim
    | internal k x =>
      cases x
      obtain ⟨rfl,_,_,waiting,empty,_⟩ := step
      obtain ⟨⟨p,m⟩,tail,head⟩ := List.exists_cons_of_ne_nil waiting
      have after := service_head_effect run.2 event head
      have output : (e,Packet.report v) ∈
          (dispatch (G.incident i) G.weight {s with inbox := tail} p m).outbox := after ▸ staged
      have clean : NoQueuedReport {s with inbox := tail} := by intro q w h; simp [empty] at h
      exact ⟨j,prior,u,p,m,tail,event,head,report_queue_has_trigger clean output,
        fun k after before => (window k after before).1⟩




end DistributedAlgorithms.GHS.Protocol

