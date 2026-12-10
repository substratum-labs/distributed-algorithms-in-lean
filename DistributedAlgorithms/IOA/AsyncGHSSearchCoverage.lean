import DistributedAlgorithms.IOA.AsyncGHSReportAggregation
import DistributedAlgorithms.IOA.AsyncGHSReportReopen
import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Port] in
private theorem empty_of_least_none {ports : List Port} {w : Port → Nat}
    (none : least w ports = none) : ports = [] := by
  cases ports with
  | nil => rfl
  | cons p tail =>
    simp only [least] at none
    split at none <;> contradiction

omit [DecidableEq Port] in
private theorem probe_testing_of_basic {ports : List Port} {w : Port → Nat} {s : State Port}
    {q : Port} (incident : q ∈ ports) (basic : (probe ports w s).status q = .basic) :
    (probe ports w s).testing ≠ none := by
  have old : s.status q = .basic := (probe_keeps_status ports w s) ▸ basic
  have mem : q ∈ ports.filter (fun e => s.status e == .basic) :=
    List.mem_filter.mpr ⟨incident,by simp [old]⟩
  unfold probe
  split
  · rename_i none
    rw [empty_of_least_none none] at mem
    exact (List.not_mem_nil mem).elim
  · simp [emit]

private theorem wake_testing_eq (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem relay_testing_eq (s : State Port) : (relayReport s).testing = s.testing := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem update_testing_eq (s : State Port) (e : Port) (w : Option Nat) :
    (updateBest s e w).testing = s.testing := by
  unfold updateBest
  split <;> rfl

private theorem follow_testing_eq (s : State Port) : (followBest s).testing = s.testing := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

private theorem dispatch_clears_test_with_basic (ports : List Port) (w : Port → Nat)
    (s : State Port) (p q : Port) (m : Packet)
    (active : s.testing ≠ none) (incident : q ∈ ports)
    (cleared : (dispatch ports w s p m).testing = none)
    (basic : (dispatch ports w s p m).status q = .basic) :
    m = .accept ∨ ∃ l f mode, m = .initiate l f mode := by
  cases m with
  | accept => exact Or.inl rfl
  | initiate l f mode => exact Or.inr ⟨l,f,mode,rfl⟩
  | reject => exact (probe_testing_of_basic incident basic cleared).elim
  | connect l =>
    unfold dispatch receiveConnect at cleared
    dsimp only at cleared
    have awake : (wake ports w s).testing ≠ none := by rwa [wake_testing_eq]
    split at cleared
    · split at cleared
      · exact (awake cleared).elim
      · split at cleared <;> exact (awake cleared).elim
    · split at cleared <;> exact (awake cleared).elim
  | test l f =>
    unfold dispatch receiveTest at cleared basic
    dsimp only at cleared basic
    have awake : (wake ports w s).testing ≠ none := by rwa [wake_testing_eq]
    split at cleared
    · exact (awake cleared).elim
    · rename_i ready
      split at cleared
      · exact (awake cleared).elim
      · rename_i matching
        split at cleared
        · rename_i atSlot
          simp only [ite_eq_right ready,ite_eq_right matching,ite_eq_left atSlot] at basic
          exact (probe_testing_of_basic incident basic cleared).elim
        · unfold rejectBasic at cleared
          split at cleared <;> exact (awake cleared).elim
  | report value =>
    unfold dispatch receiveReport at cleared
    dsimp only at cleared
    split at cleared
    · rw [relay_testing_eq,update_testing_eq] at cleared
      exact (active cleared).elim
    · split at cleared
      · exact (active cleared).elim
      · split at cleared
        · rw [follow_testing_eq] at cleared
          exact (active cleared).elim
        · split at cleared <;> exact (active cleared).elim
  | changeRoot =>
    rw [dispatch,follow_testing_eq] at cleared
    exact (active cleared).elim

omit [DecidableEq Node] in
private theorem local_slot_clear_has_head {s t : State Port} {a : Action Node Port}
    {i : Node} {q : Port} (step : localStep G i s a t)
    (active : s.testing ≠ none) (cleared : t.testing = none)
    (incident : q ∈ G.incident i) (basic : t.status q = .basic) :
    ∃ p tail, a = .internal i () ∧
      (s.inbox = (p,.accept) :: tail ∨ ∃ l f m, s.inbox = (p,.initiate l f m) :: tail) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput at cleared
    split at cleared
    · exact (active cleared).elim
    · rw [wake_testing_eq] at cleared
      exact (active cleared).elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact (active cleared).elim
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact (active cleared).elim
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    obtain ⟨⟨p,m⟩,tail,head⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [handle,head] at basic cleared
    rcases dispatch_clears_test_with_basic _ _ {s with inbox := tail} p q m active incident
      cleared basic with accept | ⟨l,f,mode,initiate⟩
    · exact ⟨p,tail,rfl,Or.inl (accept ▸ head)⟩
    · exact ⟨p,tail,rfl,Or.inr ⟨l,f,mode,initiate ▸ head⟩⟩

/-- A live Test slot that becomes empty in an uninterrupted epoch
must contribute a real Accept if any Basic port remains. The
installation need not have been the event that selected the probe. -/
theorem live_slot_empty_later_covers_basic
    (run : r.IsExecution (network G)) {a n i q}
    (ordered : a < n) (stable : NoInstallation r i (a+1) n)
    (live : (r.stateAt (a+1) (.inl i)).testing ≠ none)
    (empty : (r.stateAt n (.inl i)).testing = none)
    (owner : G.source q = i) (basic : (r.stateAt n (.inl i)).status q = .basic) :
    ∃ j p, a < j ∧ j < n ∧ ∃ _probe : AcceptExchange G r j i p,
      G.weight p ≤ G.weight q ∧ ReportContribution G r (G.weight p) i n := by
  classical
  have incident := (G.incident_exact i q).2 owner
  have basicEarlier (k : Nat) (byN : k ≤ n) : (r.stateAt k (.inl i)).status q = .basic := by
    by_contra nonbasic
    exact nonbasic_persists run.2 byN nonbasic basic
  let cleared (k : Nat) := a+1 ≤ k ∧ (r.stateAt k (.inl i)).testing = none
  have existsClear : ∃ k, cleared k := ⟨n,ordered,empty⟩
  have first := Nat.find_spec existsClear
  have byN := Nat.find_min' existsClear (show cleared n from ⟨ordered,empty⟩)
  cases boundary : Nat.find existsClear with
  | zero => exact (Nat.not_succ_le_zero _ (boundary ▸ first.1)).elim
  | succ j =>
    rw [boundary] at first byN
    have aj : a < j := by
      by_contra! tooEarly
      have same : j = a := Nat.le_antisymm tooEarly (Nat.le_of_succ_le_succ first.1)
      exact live (same ▸ first.2)
    have active : (r.stateAt j (.inl i)).testing ≠ none :=
      fun already => Nat.find_min existsClear (by rw [boundary]; exact Nat.lt_succ_self _)
        ⟨aj,already⟩
    cases event : r.events.get? j with
    | none => exact (active (by simpa only [Path.stateAt,event] using first.2)).elim
    | some hit =>
      obtain ⟨a',t⟩ := hit
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      have localBasic := post ▸ basicEarlier (j+1) byN
      have part : Participates (process G i) (r.stateAt j (.inl i)) a' (t (.inl i)) :=
        (run.2 _ _ _ event).2 (.inl i)
      unfold Participates at part
      split at part
      · exact (active (part ▸ (post ▸ first.2))).elim
      · obtain ⟨p',rest,rfl,accept | ⟨tag,name,mode,init⟩⟩ :=
          local_slot_clear_has_head part active (post ▸ first.2) incident localBasic
        · obtain ⟨exchange⟩ := buffered_accept_has_exchange run j (accept ▸ List.mem_cons_self ..)
          have probeBefore := exchange.timeProbe.trans (exchange.timeTest.trans
            (exchange.timeReply.trans (exchange.timeSend.trans
            (exchange.timeDelivery.trans exchange.timeBuffered))))
          have atProbe : (r.stateAt (exchange.probeService+1) (.inl i)).status q = .basic :=
            basicEarlier _ (probeBefore.trans_le (Nat.le_of_succ_le byN))
          have effect := service_head_effect run.2 exchange.probeEvent exchange.probeHead
          have probePost : r.stateAt (exchange.probeService+1) = exchange.afterProbe := by
            simp only [Path.stateAt,exchange.probeEvent]
          rw [probePost,effect] at atProbe
          have bound := exchange.probeResult.least_basic_after_dispatch |>.2.2 q incident atProbe
          exact ⟨j,p',aj,byN,exchange,bound,
            .hold (.accept event accept rfl) byN (fun k start => stable k ((Nat.succ_le_succ aj.le).trans start))⟩
        · exact (stable j aj byN t p' tag name mode rest event init).elim

/-- Within a searching installation's uninterrupted epoch, a node
with an empty test slot and a remaining Basic port must have
serviced an actual Accept. Its exact probe and propagated report
contribution bound the weight of that Basic port. -/
theorem searching_epoch_empty_slot_covers_basic
    (run : r.IsExecution (network G)) {a n i p q l f u tail}
    (installation : r.events.get? a = some (.internal i (),u))
    (initHead : (r.stateAt a (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (ordered : a < n) (stable : NoInstallation r i (a+1) n)
    (empty : (r.stateAt n (.inl i)).testing = none)
    (owner : G.source q = i) (basic : (r.stateAt n (.inl i)).status q = .basic) :
    ∃ j p', a < j ∧ j < n ∧ ∃ _probe : AcceptExchange G r j i p',
      G.weight p' ≤ G.weight q ∧ ReportContribution G r (G.weight p') i n := by
  apply live_slot_empty_later_covers_basic run ordered stable ?_ empty owner basic
  have incident := (G.incident_exact i q).2 owner
  have startBasic : (r.stateAt (a+1) (.inl i)).status q = .basic := by
    by_contra nonbasic
    exact nonbasic_persists run.2 ordered nonbasic basic
  have post : r.stateAt (a+1) = u := by simp only [Path.stateAt,installation]
  have effect := service_head_effect run.2 installation initHead
  rw [post,effect] at startBasic ⊢
  simp only [dispatch,receiveInitiate,ite_true] at startBasic ⊢
  exact probe_testing_of_basic incident startBasic

/-- Coverage at the sender of a physical Report in its latest
searching installation epoch. -/
theorem searching_report_covers_basic_port
    (run : r.IsExecution (network G)) {n e q value t}
    (sent : r.events.get? n = some (.send e (.report value),t))
    (installed : ParentInstallation G r n e) (searching : installed.mode = .searching)
    (owner : G.source q = G.source e)
    (basic : (r.stateAt n (.inl (G.source e))).status q = .basic) :
    ∃ j p, installed.installation < j ∧ j < n ∧
      ∃ _probe : AcceptExchange G r j (G.source e) p,
        G.weight p ≤ G.weight q ∧ ReportContribution G r (G.weight p) (G.source e) n := by
  have erased := inbox_occurrences_erase G run (G.source e) installed.installation
  rw [installed.installedHead,searching] at erased
  obtain ⟨u,l,f,mode,tail,handler,head⟩ := installed.actual
  have expected : (r.stateAt installed.installation (.inl (G.source e))).inbox =
      (e,.initiate (r.stateAt n (.inl (G.source e))).level installed.core .searching) ::
        installed.deliveryLabels.map Prod.snd := erased.symm
  exact searching_epoch_empty_slot_covers_basic run handler expected installed.installedBeforeObservation
    installed.epoch (sent_report_has_ready_minimum run sent).2.2.1 owner basic

/-- An ordinal-matched nonparent Report debit forwards a concrete
contribution to its actual receiver. -/
theorem ReportDebitOccurrence.forwards_contribution
    (run : r.IsExecution (network G)) {i n v} (debit : ReportDebitOccurrence G r i n)
    (contributed : ReportContribution G r v (G.target debit.port) debit.sentAt) :
    ReportContribution G r v i (n+1) := by
  have erased := inbox_occurrences_erase G run i n
  rw [debit.head] at erased
  have head : (r.stateAt n (.inl i)).inbox =
      (debit.port,.report debit.value) :: debit.labels.map Prod.snd := erased.symm
  have source := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have service : r.events.get? n =
      some (.internal (G.source debit.port) (), debit.serviceState) := by
    simpa only [source] using debit.serviceEvent
  have forwarded := ReportContribution.forward contributed debit.sendBeforeDelivery debit.deliveryBeforeService
    debit.sendEvent debit.deliveryEvent service (by rw [source]; exact head)
    (by rw [source]; exact debit.nonparent)
  simpa only [source] using forwarded

/-- An edge leaving the completed component is Basic at its owner
or carries an actual pending Connect, as long as Initiates have
stayed on completed links in this prefix. -/
theorem outgoing_completed_port_basic_or_pending (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n q} (good : InitiatesUseCompletedLinks W r n)
    (outside : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    (r.stateAt n (.inl (W.source q))).status q = .basic ∨
      PendingJoin W.toLinks (r.stateAt n) q := by
  cases mark : (r.stateAt n (.inl (W.source q))).status q with
  | basic => exact Or.inl rfl
  | branch =>
    rcases branch_has_pending_or_completed_join run mark with pending | forward | reverse
    · exact Or.inr pending
    · exact (outside ((show (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) from
        Or.inl ⟨q,rfl,rfl,forward⟩).reachable)).elim
    · exact (outside ((show (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) from
        Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,reverse⟩).reachable)).elim
  | rejected =>
    obtain ⟨j,jn,t,msg,tail,event,_,head,cause⟩ := rejected_mark_has_basic_origin run mark
    have joined := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
    exact (outside ((good.reachable jn.le joined).mono (completed_join_graph_mono W jn.le))).elim


end DistributedAlgorithms.GHS.Protocol

