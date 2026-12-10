import DistributedAlgorithms.IOA.AsyncGHSInheritedCreditMatch
import DistributedAlgorithms.IOA.AsyncGHSThresholdConnectivity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def SuspendedCredit (s : State Port) : Prop :=
  s.phase ≠ .searching ∧ 0 < s.reportsDue

omit [DecidableEq Port] in
private theorem suspended_relay {s : State Port} (after : SuspendedCredit (relayReport s)) :
    SuspendedCredit s := by
  unfold relayReport at after
  split at after
  · rename_i complete
    split at after
    · exact after
    · exact (Nat.ne_of_gt after.2 complete.1).elim
  · exact after

omit [DecidableEq Port] in
private theorem suspended_probe {s : State Port} {ports : List Port} {w : Port → Nat}
    (after : SuspendedCredit (probe ports w s)) : SuspendedCredit s := by
  unfold probe at after
  split at after
  · exact suspended_relay (s := {s with testing := none}) after
  · exact after

omit [DecidableEq Port] in
private theorem suspended_update {s : State Port} {p : Port} {v : Option Nat}
    (after : SuspendedCredit (updateBest s p v)) : SuspendedCredit s := by
  unfold updateBest at after
  split at after <;> exact after

private theorem suspended_reject {s : State Port} {p : Port}
    (after : SuspendedCredit (rejectBasic s p)) : SuspendedCredit s := by
  unfold rejectBasic at after
  split at after <;> exact after

private theorem suspended_follow {s : State Port} (after : SuspendedCredit (followBest s)) :
    SuspendedCredit s := by
  unfold followBest at after
  split at after
  · exact after
  · split at after <;> exact after

private theorem suspended_wake {s : State Port} {ports : List Port} {w : Port → Nat}
    (sleeping : s.phase = .asleep → s.reportsDue = 0)
    (after : SuspendedCredit (wake ports w s)) : SuspendedCredit s := by
  unfold wake at after
  split at after
  · rename_i asleep
    split at after
    · exact ((Nat.ne_of_gt after.2) (sleeping asleep)).elim
    · exact (Nat.lt_irrefl 0 after.2).elim
  · exact after

/-- A nonsearching state with an outstanding counter can originate
only by a settled Initiate interrupting an actual searching state.
All other dispatcher outcomes with this property inherit it. -/
private theorem suspended_dispatch {s : State Port} {ports : List Port} {w : Port → Nat}
    {p : Port} {msg : Packet} (sleeping : s.phase = .asleep → s.reportsDue = 0)
    (after : SuspendedCredit (dispatch ports w s p msg)) :
    SuspendedCredit s ∨
      (s.phase = .searching ∧ 0 < s.reportsDue ∧ ∃ l f, msg = .initiate l f .settled) := by
  cases msg with
  | connect l =>
    unfold dispatch receiveConnect at after
    dsimp only at after
    apply Or.inl
    split at after
    · split at after
      · exact suspended_wake sleeping after
      · split at after
        · rename_i searching
          exact (after.1 searching).elim
        · exact suspended_wake sleeping after
    · split at after <;> exact suspended_wake sleeping after
  | initiate l f mode =>
    cases mode with
    | searching =>
      simp only [dispatch,receiveInitiate,ite_true] at after
      exact ((suspended_probe after).1 rfl).elim
    | settled =>
      have positive : 0 < s.reportsDue := by
        simpa [dispatch,receiveInitiate] using after.2
      by_cases searching : s.phase = .searching
      · exact Or.inr ⟨searching,positive,l,f,rfl⟩
      · exact Or.inl ⟨searching,positive⟩
  | test l f =>
    unfold dispatch receiveTest at after
    dsimp only at after
    apply Or.inl
    split at after
    · exact suspended_wake sleeping after
    · split at after
      · exact suspended_wake sleeping after
      · split at after
        · exact suspended_wake sleeping (suspended_reject (suspended_probe after))
        · exact suspended_wake sleeping (suspended_reject after)
  | accept =>
    exact Or.inl (suspended_update (s := {s with testing := none}) (suspended_relay after))
  | reject =>
    exact Or.inl (suspended_reject (suspended_probe after))
  | report v =>
    simp only [dispatch,receiveReport] at after
    apply Or.inl
    split at after
    · have prior := suspended_update (s := {s with reportsDue := s.reportsDue - 1})
        (suspended_relay after)
      exact ⟨prior.1,by have positive := prior.2; dsimp only at positive; omega⟩
    · split at after
      · exact after
      · rename_i notSearching
        split at after
        · exact suspended_follow after
        · split at after
          · exact ⟨notSearching,after.2⟩
          · exact after
  | changeRoot => exact Or.inl (suspended_follow after)

omit [DecidableEq Node] in
private theorem suspended_local_step {i : Node} {s t : State Port} {a : Action Node Port}
    (move : localStep G i s a t) (sleeping : s.phase = .asleep → s.reportsDue = 0)
    (after : SuspendedCredit t) :
    SuspendedCredit s ∨
      (s.phase = .searching ∧ 0 < s.reportsDue ∧ a = .internal i () ∧ ∃ p l f tail,
        s.inbox = (p,.initiate l f .settled) :: tail) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput at after
    split at after
    · exact Or.inl after
    · exact Or.inl (suspended_wake sleeping after)
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl after
  | send p m =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact Or.inl after
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := move
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,msg⟩ := entry
      have result := suspended_dispatch (p := p) (msg := msg) (s := {s with inbox := tail})
        (ports := G.incident j) (w := G.weight) sleeping (by simpa only [handle,head] using after)
      rcases result with prior | ⟨searching,positive,l,f,rfl⟩
      · exact Or.inl prior
      · exact Or.inr ⟨searching,positive,rfl,p,l,f,tail,rfl⟩

/-- Nonsearching report credit has a physical interruption as its origin.
At the interruption the process was searching with positive credit, then
serviced a settled Initiate. Up to the observation its credit has stayed
positive and the process has stayed nonsearching. -/
theorem nonsearching_positive_counter_traces_to_settled_interruption
    (run : r.IsExecution (network G)) {i n}
    (nonsearching : (r.stateAt n (.inl i)).phase ≠ .searching)
    (positive : 0 < (r.stateAt n (.inl i)).reportsDue) :
    ∃ j < n, ∃ p l f t tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,.initiate l f .settled) :: tail ∧
      (r.stateAt j (.inl i)).phase = .searching ∧ 0 < (r.stateAt j (.inl i)).reportsDue ∧
      ∀ k, j < k → k ≤ n →
        (r.stateAt k (.inl i)).phase ≠ .searching ∧ 0 < (r.stateAt k (.inl i)).reportsDue := by
  induction n with
  | zero => exact (Nat.ne_of_gt positive (sleeping_reports_due_zero run 0 i (by
      simp [Path.stateAt,show r.start (.inl i) = initial from run.1 (.inl i),initial]))).elim
  | succ n ih =>
    have after : SuspendedCredit (r.stateAt (n+1) (.inl i)) := ⟨nonsearching,positive⟩
    have extend (prior : SuspendedCredit (r.stateAt n (.inl i))) :
        ∃ j < n+1, ∃ p l f t tail, r.events.get? j = some (.internal i (),t) ∧
          (r.stateAt j (.inl i)).inbox = (p,.initiate l f .settled) :: tail ∧
          (r.stateAt j (.inl i)).phase = .searching ∧ 0 < (r.stateAt j (.inl i)).reportsDue ∧
          ∀ k, j < k → k ≤ n+1 →
            (r.stateAt k (.inl i)).phase ≠ .searching ∧ 0 < (r.stateAt k (.inl i)).reportsDue := by
      obtain ⟨j,earlier,p,l,f,t,tail,event,head,searching,due,interval⟩ := ih prior.1 prior.2
      refine ⟨j,earlier.trans (Nat.lt_succ_self _),p,l,f,t,tail,event,head,searching,due,?_⟩
      intro k later endBound
      rcases lt_or_eq_of_le endBound with before | rfl
      · exact interval k later (Nat.le_of_lt_succ before)
      · exact after
    cases event : r.events.get? n with
    | none => exact extend (by simpa only [Path.stateAt,event] using after)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      have part := (run.2 n _ _ event).2 (.inl i)
      unfold Participates at part
      rw [post] at after
      split at part
      · exact extend (part ▸ after)
      · rcases suspended_local_step part (sleeping_reports_due_zero run n i) after with
          prior | ⟨searching,due,rfl,p,l,f,tail,head⟩
        · exact extend prior
        · refine ⟨n,Nat.lt_succ_self _,p,l,f,t,tail,event,head,searching,due,?_⟩
          intro k start finish
          have equal : k = n+1 := Nat.le_antisymm finish start
          subst k
          exact ⟨nonsearching,positive⟩

/-- A positive counter inherited by a settled epoch traces back to an
actual interruption of searching with an unanswered counted request.
The interrupting Initiate follows a completed settled relay prefix
rooted at a strict lower-level Connect absorption. -/
theorem DebitRequestEpoch.inherited_count_has_absorption_interruption
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (positive : ∀ k < epoch.installation, ∀ v, ChildReportDebit r v k →
      0 < (r.stateAt k (.inl v)).reportsDue)
    (inherited : 0 < (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue) :
    let peer := G.target debit.port
    ∃ j ≤ epoch.installation, ∃ p level core t tail,
      r.events.get? j = some (.internal peer (),t) ∧
      (r.stateAt j (.inl peer)).inbox = (p,.initiate level core .settled) :: tail ∧
      (r.stateAt j (.inl peer)).phase = .searching ∧
      0 < (r.stateAt j (.inl peer)).reportsDue ∧
      (∀ k, j < k → k ≤ epoch.installation →
        (r.stateAt k (.inl peer)).phase ≠ .searching ∧ 0 < (r.stateAt k (.inl peer)).reportsDue) ∧
      (∃ a < j, CountedSearchSend (G := G) r peer a ∧
        ∀ k < j, ∀ (earlier : ReportDebitOccurrence G r peer k) (request : DebitRequestEpoch earlier),
          request.requestSend ≠ a) ∧
      (∃ root stage, stage < j ∧ Nonempty (SettledAbsorption G r root stage level core) ∧
        Relation.ReflTransGen (CompletedSettledHop G r j level core)
          (G.source root) (G.source (G.reverse p))) := by
  let peer := G.target debit.port
  have stoppedAt : ∃ j ≤ epoch.installation, ∃ p l f t tail,
      r.events.get? j = some (.internal peer (),t) ∧
      (r.stateAt j (.inl peer)).inbox = (p,.initiate l f .settled) :: tail ∧
      (r.stateAt j (.inl peer)).phase = .searching ∧ 0 < (r.stateAt j (.inl peer)).reportsDue ∧
      ∀ k, j < k → k ≤ epoch.installation →
        (r.stateAt k (.inl peer)).phase ≠ .searching ∧ 0 < (r.stateAt k (.inl peer)).reportsDue := by
    by_cases searching : (r.stateAt epoch.installation (.inl peer)).phase = .searching
    · have head := (inbox_occurrences_erase G run peer epoch.installation).symm
      rw [epoch.installationHead,List.map_cons,settled] at head
      exact ⟨_,le_rfl,_,_,_,_,_,epoch.installationEvent,head,searching,inherited,
        fun _ after before => (after.not_ge before).elim⟩
    · obtain ⟨j,earlier,p,l,f,t,tail,event,head,phase,credit,interval⟩ :=
        nonsearching_positive_counter_traces_to_settled_interruption run searching inherited
      exact ⟨j,earlier.le,p,l,f,t,tail,event,head,phase,credit,interval⟩
  obtain ⟨j,earlier,p,l,f,t,tail,event,head,phase,credit,interval⟩ := stoppedAt
  have part : Participates (process G peer) (r.stateAt j (.inl peer))
      (.internal peer ()) (t (.inl peer)) := (run.2 j _ t event).2 (.inl peer)
  have move : localStep G peer (r.stateAt j (.inl peer)) (.internal peer ()) (t (.inl peer)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
  have unanswered := positive_drained_report_counter_has_unanswered_request run
    (fun k before => positive k (before.trans_le earlier) peer) move.2.2.2.2.1 credit
  obtain ⟨_,send,delivery,sendBefore,deliveryBefore,chain,_,_⟩ :=
    settled_installation_has_chain run event head
  obtain ⟨root,stage,origin,absorption,path⟩ :=
    chain.completed_prefix run (sendBefore.trans deliveryBefore).le
  exact ⟨j,earlier,p,l,f,t,tail,event,head,phase,credit,interval,unanswered,
    root,stage,origin.trans (sendBefore.trans deliveryBefore),absorption,path⟩


end DistributedAlgorithms.GHS.Protocol

