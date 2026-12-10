import DistributedAlgorithms.IOA.AsyncGHSReportSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

/-- The searching Initiates at the sender's own level request child
reports. The searching core announcement advertises the successor
level and is excluded. -/
def childSearchAt (level : Nat) (entry : Port × Packet) : Bool :=
  match entry.2 with
  | .initiate l _ .searching => l == level
  | _ => false

def reportDebit (s : State Port) (p : Port) (message : Packet) : Nat :=
  match message with
  | .report _ => if s.parent = some p then 0 else 1
  | _ => 0

omit [DecidableEq Port] in
private theorem relay_report_counter_effect (s : State Port) (level : Nat) :
    (relayReport s).reportsDue = s.reportsDue ∧
      (relayReport s).outbox.countP (childSearchAt level) = s.outbox.countP (childSearchAt level) := by
  unfold relayReport
  split
  · split
    · exact ⟨rfl,rfl⟩
    · simp [emit,childSearchAt,List.countP_append]
  · exact ⟨rfl,rfl⟩

omit [DecidableEq Port] in
private theorem probe_report_counter_effect (ports : List Port) (w : Port → Nat)
    (s : State Port) (level : Nat) :
    (probe ports w s).reportsDue = s.reportsDue ∧
      (probe ports w s).outbox.countP (childSearchAt level) = s.outbox.countP (childSearchAt level) ∧
      (probe ports w s).level = s.level := by
  unfold probe
  split
  · refine ⟨(relay_report_counter_effect _ level).1,(relay_report_counter_effect _ level).2,?_⟩
    unfold relayReport
    split
    · split <;> rfl
    · rfl
  · simp [emit,childSearchAt,List.countP_append]

private theorem wake_no_child_search (ports : List Port) (w : Port → Nat)
    {s : State Port} (empty : s.outbox = []) (level : Nat) :
    (wake ports w s).outbox.countP (childSearchAt level) = 0 := by
  unfold wake
  split
  · split <;> simp [empty,emit,select,childSearchAt]
  · simp [empty]

private theorem wake_keeps_report_count (ports : List Port) (w : Port → Nat)
    {s : State Port} (sleeping : s.phase = .asleep → s.reportsDue = 0) :
    (wake ports w s).reportsDue = s.reportsDue := by
  unfold wake
  split
  · rename_i asleep
    split
    · rfl
    · exact (sleeping asleep).symm
  · rfl

private theorem dispatch_report_counter_balance
    (ports : List Port) (w : Port → Nat) {s : State Port} (p : Port) (msg : Packet)
    (empty : s.outbox = []) (sleeping : s.phase = .asleep → s.reportsDue = 0) :
    let after := dispatch ports w s p msg
    after.reportsDue =
      s.reportsDue - reportDebit s p msg + after.outbox.countP (childSearchAt after.level) := by
  let woken := wake ports w s
  have awakeDue : woken.reportsDue = s.reportsDue := wake_keeps_report_count ports w sleeping
  have awakeSearch (l : Nat) : woken.outbox.countP (childSearchAt l) = 0 :=
    wake_no_child_search ports w empty l
  simp only [woken] at awakeDue awakeSearch
  have followEmpty : (followBest s).reportsDue = s.reportsDue ∧
      (followBest s).outbox.countP (childSearchAt (followBest s).level) = 0 := by
    unfold followBest
    split
    · simp [empty]
    · split <;> simp [empty,emit,select,childSearchAt]
  cases msg with
  | connect l =>
    change (receiveConnect ports w s p l).reportsDue =
      s.reportsDue - 0 + (receiveConnect ports w s p l).outbox.countP
        (childSearchAt (receiveConnect ports w s p l).level)
    unfold receiveConnect
    dsimp only
    split
    · split
      · simp [select,awakeDue,awakeSearch]
      · split <;> simp [select,emit,childSearchAt,awakeDue,awakeSearch,List.countP_append]
    · split
      · simp [defer,awakeDue,awakeSearch]
      · simp [emit,childSearchAt,awakeDue,awakeSearch,List.countP_append]
  | initiate l f m =>
    cases m with
    | settled =>
      simp [dispatch,receiveInitiate,reportDebit,empty,childSearchAt]
    | searching =>
      simp only [dispatch,receiveInitiate,ite_true,reportDebit,Nat.sub_zero]
      rw [(probe_report_counter_effect _ _ _ l).2.2,
        (probe_report_counter_effect _ _ _ l).2.1,
        (probe_report_counter_effect _ _ _ l).1]
      simp [empty,childSearchAt,Function.comp_def]
  | test l f =>
    change (receiveTest ports w s p l f).reportsDue =
      s.reportsDue - 0 + (receiveTest ports w s p l f).outbox.countP
        (childSearchAt (receiveTest ports w s p l f).level)
    have rejection : (rejectBasic woken p).reportsDue = s.reportsDue ∧
        ∀ l, (rejectBasic woken p).outbox.countP (childSearchAt l) = 0 := by
      unfold rejectBasic
      split <;> exact ⟨awakeDue,awakeSearch⟩
    simp only [woken] at rejection
    unfold receiveTest
    dsimp only
    split
    · simp [defer,awakeDue,awakeSearch]
    · split
      · simp [emit,childSearchAt,awakeDue,awakeSearch,List.countP_append]
      · split
        · rw [(probe_report_counter_effect _ _ _ (rejectBasic woken p).level).2.2,
            (probe_report_counter_effect _ _ _ _).2.1,
            (probe_report_counter_effect _ _ _ 0).1]
          simp [rejection]
        · simp [emit,childSearchAt,rejection,List.countP_append]
  | accept =>
    simp only [dispatch,reportDebit,Nat.sub_zero]
    rw [(relay_report_counter_effect _ 0).1,(relay_report_counter_effect _ _).2]
    unfold updateBest
    split <;> simp [empty]
  | reject =>
    simp only [dispatch,reportDebit,Nat.sub_zero]
    rw [(probe_report_counter_effect _ _ _ (rejectBasic s p).level).2.2,
        (probe_report_counter_effect _ _ _ _).2.1,(probe_report_counter_effect _ _ _ 0).1]
    unfold rejectBasic
    split <;> simp [empty]
  | report value =>
    simp only [dispatch,receiveReport,reportDebit]
    split
    · rw [(relay_report_counter_effect _ 0).1,(relay_report_counter_effect _ _).2]
      unfold updateBest
      split <;> simp [empty]
    · rename_i parent
      rw [ite_eq_left (not_not.mp parent)]
      split
      · simp [defer,empty]
      · split
        · simp [followEmpty]
        · split <;> simp [empty]
  | changeRoot =>
    simp [dispatch,reportDebit,followEmpty]

variable [DecidableEq Node]

/-- For an actual service, the counter subtracts a nonparent Report
with saturation and adds exactly the searching Initiates staged at
the sender's own poststate level. -/
private theorem service_report_counter_balance_aux {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i t p m tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail)
    (sleeping : (r.stateAt n (.inl i)).phase = .asleep →
      (r.stateAt n (.inl i)).reportsDue = 0) :
    let after := t (.inl i)
    after.reportsDue = (r.stateAt n (.inl i)).reportsDue -
      reportDebit (r.stateAt n (.inl i)) p m +
        after.outbox.countP (childSearchAt after.level) := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    exact (run.2 n _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  rw [service_head_effect run.2 event head]
  exact dispatch_report_counter_balance _ _ _ _ move.2.2.2.2.1 sleeping


/-- An asleep process has no outstanding report obligations. -/
theorem sleeping_reports_due_zero {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (asleep : (r.stateAt n (.inl i)).phase = .asleep) :
    (r.stateAt n (.inl i)).reportsDue = 0 := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial]
  | succ k ih =>
    cases event : r.events.get? k with
    | none =>
      have previous : (r.stateAt k (.inl i)).phase = .asleep := by
        simpa only [Path.stateAt,event] using asleep
      simpa only [Path.stateAt,event] using ih previous
    | some hit =>
      obtain ⟨action,t⟩ := hit
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      rw [post] at asleep ⊢
      have part : Participates (process G i) (r.stateAt k (.inl i)) action (t (.inl i)) :=
        (run.2 k action t event).2 (.inl i)
      unfold Participates at part
      split at part
      · rw [part] at asleep ⊢
        exact ih asleep
      · have sleeping : SleepingCore (r.stateAt k (.inl i)) :=
          sleeping_core_invariant.stateAt run k i
        have prior := local_sleep_persists_backwards part sleeping asleep
        have countZero := ih prior
        cases action with
        | respond _ x => exact x.elim
        | invoke j x =>
          cases x
          have effect := part.2
          rw [effect]
          let localState : State Port := r.stateAt k (.inl i)
          change (wakeInput G i localState).reportsDue = 0
          have stoppedZero (u : State Port) (zero : u.reportsDue = 0) :
              (wakeInput G i u).reportsDue = 0 := by
            unfold wakeInput
            split
            · exact zero
            · exact (wake_keeps_report_count _ _ (fun _ => zero)).trans zero
          exact stoppedZero localState countZero
        | stop | receive =>
          rw [part.2]
          exact countZero
        | send =>
          obtain ⟨_,_,_,_,effect⟩ := part
          rw [effect]
          exact countZero
        | internal j x =>
          cases x
          obtain ⟨rfl,_,_,nonempty,_,_⟩ := part
          cases head : (r.stateAt k (.inl j)).inbox with
          | nil => exact (nonempty head).elim
          | cons entry tail =>
            obtain ⟨p,m⟩ := entry
            have empty := (sleeping_quiet_at run (k+1) j (post.symm ▸ asleep)).1
            rw [post] at empty
            have counter := service_report_counter_balance_aux run event head ih
            simpa only [countZero,empty,List.countP_nil,Nat.zero_sub,Nat.zero_add] using counter

/-- Every local service subtracts a nonparent Report with saturation
and adds exactly one obligation per staged searching Initiate at the
process's poststate level. -/
theorem service_report_counter_balance {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i t p m tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail) :
    let after := t (.inl i)
    after.reportsDue = (r.stateAt n (.inl i)).reportsDue -
      reportDebit (r.stateAt n (.inl i)) p m +
        after.outbox.countP (childSearchAt after.level) :=
  service_report_counter_balance_aux run event head (sleeping_reports_due_zero run n i)


/-- If the process later services another input, every request counted
in the earlier service outbox has a physical send before that service.
The event may carry an identical payload to a separate obligation;
this result does not identify the later child Report. -/
theorem counted_search_sent_before_next_service {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j n i p msg t u}
    (generated : r.events.get? j = some (.internal i (),t))
    (queued : (p,msg) ∈ (t (.inl i)).outbox)
    (counted : childSearchAt (t (.inl i)).level (p,msg) = true)
    (later : j < n)
    (service : r.events.get? n = some (.internal i (),u)) :
    ∃ k, j < k ∧ k < n ∧ ∃ f v, msg = .initiate (t (.inl i)).level f .searching ∧
      r.events.get? k = some (.send p msg,v) := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (u (.inl i)) :=
    (run.2 n _ u service).2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,generated]
  have pending : (p,msg) ∈ (r.stateAt (j+1) (.inl i)).outbox := post.symm ▸ queued
  obtain ⟨k,start,finish,v,send⟩ := outgoing_disappearance_has_send run later pending
    (by simp [localMove.2.2.2.2.1])
  have form : ∃ f, msg = .initiate (t (.inl i)).level f .searching := by
    cases msg with
    | initiate l f m =>
      cases m <;> simp [childSearchAt] at counted
      exact ⟨f,by rw [counted]⟩
    | connect | test | accept | reject | report | changeRoot => simp [childSearchAt] at counted
  obtain ⟨f,packetForm⟩ := form
  exact ⟨k,start,finish,f,v,packetForm,send⟩


end DistributedAlgorithms.GHS.Protocol

