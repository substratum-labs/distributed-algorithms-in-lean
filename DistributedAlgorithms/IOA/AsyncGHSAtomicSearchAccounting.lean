import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerLevels
import DistributedAlgorithms.IOA.AsyncGHSCountedSearchPhase
import DistributedAlgorithms.IOA.AsyncGHSOwnedQueue

namespace DistributedAlgorithms.GHS.Protocol

open IOA
open scoped BigOperators

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

abbrev AtomicHandlerPath (Node Port : Type) :=
  Path (AtomicHandlerState Node Port) (Action Node Port)

noncomputable abbrev projectAtomic (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) : AtomicHandlerPath Node Port :=
  r.project (atomicHandlerNetwork G) (atomicHandlerView G)

/-- Local output that the atomic handler produces at this event, in
dispatch order. Delivery, wake and stop are not report/search handlers. -/
def atomicHandlerBatch (G : Links Node Port)
    (q : AtomicHandlerPath Node Port) (i : Node) (j : Nat) : List (Port × Packet) :=
  match q.events.get? j with
  | some (.internal node _,_) =>
    if node = i then (handle (G.incident i) G.weight ((q.stateAt j).localState i)).outbox else []
  | _ => []

private theorem actual_handler_input_has_no_queued_output
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i t}
    (event : r.events.get? j = some (.internal i (),t)) :
    atomicHandlerLocal (r.stateAt j) i = (r.stateAt j (.inl i)) := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 j _ t event).2 (.inl i)
  have legal : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
  unfold atomicHandlerLocal
  rw [← legal.2.2.2.2.1]
  cases (r.stateAt j (.inl i) : State Port)
  rfl

/-- The output batch at the retained index is the exact queue created
by the concrete handler, regardless of when its outputs physically send. -/
theorem atomic_batch_matches_handler_outbox
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i t}
    (event : r.events.get? j = some (.internal i (),t)) :
    atomicHandlerBatch G (projectAtomic G r) i (r.localCount (atomicHandlerNetwork G) j) =
      (t (.inl i)).outbox := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 j _ t event).2 (.inl i)
  have legal : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
  have out := (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).2
    ⟨j,t,event,rfl,rfl,rfl⟩
  unfold atomicHandlerBatch
  rw [out]
  simp only [(atomic_handler_execution run).2 j, atomicHandlerView]
  rw [actual_handler_input_has_no_queued_output run event]
  exact congrArg State.outbox legal.2.2.2.2.2.symm

private theorem not_handler_preserves_reportsDue
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i j a t}
    (event : r.events.get? j = some (a,t)) (other : a ≠ .internal i ()) :
    (t (.inl i)).reportsDue = (r.stateAt j (.inl i)).reportsDue := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
  · have localStep' : localStep G i (r.stateAt j (.inl i)) a (t (.inl i)) := part
    cases a with
    | respond _ impossible => exact impossible.elim
    | internal j x =>
      cases x
      exact (other (congrArg (fun k => PointToPoint.Action.internal k ()) localStep'.1)).elim
    | invoke node x =>
      cases x
      rw [localStep'.2]
      have zero := sleeping_reports_due_zero run j i
      let before : State Port := r.stateAt j (.inl i)
      change (wakeInput G i before).reportsDue = before.reportsDue
      by_cases stopped : before.stopped = true
      · simp [wakeInput,stopped]
      · by_cases asleep : before.phase = .asleep
        · cases edge : least G.weight (G.incident i)
          · simp [wakeInput,wake,stopped,asleep,edge]
          · simp [wakeInput,wake,stopped,asleep,edge,emit,select]
            exact (zero asleep).symm
        · simp [wakeInput,wake,stopped,asleep]
    | stop | receive => rw [localStep'.2]
    | send =>
      obtain ⟨_,_,_,_,sent⟩ := localStep'
      rw [sent]

/-- Credits produced by a local response, counted at the actual
poststate level. Successor announcements do not ask for a child Report. -/
def atomicSearchCredits (G : Links Node Port)
    (q : AtomicHandlerPath Node Port) (i : Node) (j : Nat) : Nat :=
  (atomicHandlerBatch G q i j).countP (childSearchAt ((q.stateAt (j+1)).localState i).level)

/-- Child Report debits at the actual handler and input port. -/
def atomicReportDebit (q : AtomicHandlerPath Node Port) (i : Node) (j : Nat) : Nat :=
  match q.events.get? j with
  | some (.internal node _,_) =>
    if node = i then
      let s := (q.stateAt j).localState i
      match s.inbox with
      | (p,m) :: _ => reportDebit s p m
      | [] => 0
    else 0
  | _ => 0

/-- The atomic response counter is debited with saturation and then
credited by exactly the same-level searching Initiates it posts. -/
theorem atomic_report_counter_step
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (i : Node) (j : Nat) :
    let q := projectAtomic G r
    ((q.stateAt (j+1)).localState i).reportsDue =
      ((q.stateAt j).localState i).reportsDue - atomicReportDebit q i j +
        atomicSearchCredits G q i j := by
  let q := projectAtomic G r
  change ((q.stateAt (j+1)).localState i).reportsDue =
    ((q.stateAt j).localState i).reportsDue - atomicReportDebit q i j + atomicSearchCredits G q i j
  cases event : q.events.get? j with
  | none =>
    simp [Path.stateAt,event,atomicReportDebit,atomicSearchCredits,atomicHandlerBatch]
  | some pair =>
    obtain ⟨a,u⟩ := pair
    obtain ⟨n,t,actual,retained,count,post⟩ :=
      (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
    have state : q.stateAt j = atomicHandlerView G (r.stateAt n) := by
      rw [← count]
      exact (atomic_handler_execution run).2 n
    by_cases own : a = .internal i ()
    · subst a
      have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
        (run.2 n _ t actual).2 (.inl i)
      have moving : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
      cases input : (r.stateAt n (.inl i)).inbox with
      | nil => exact (moving.2.2.2.1 input).elim
      | cons entry tail =>
        obtain ⟨p,m⟩ := entry
        have batch := atomic_batch_matches_handler_outbox run actual
        rw [count] at batch
        have accounting := service_report_counter_balance run actual input
        have inbox : ((q.stateAt j).localState i).inbox = (p,m) :: tail := by
          rw [state]
          exact input
        have actualDebit : atomicReportDebit q i j = reportDebit ((q.stateAt j).localState i) p m := by
          simp [atomicReportDebit,event,inbox]
        rw [actualDebit,atomicSearchCredits,batch]
        rw [show q.stateAt (j+1) = u by simp only [Path.stateAt,event],← post,state]
        exact accounting
    · have noBatch : atomicHandlerBatch G q i j = [] := by
        cases a with
        | internal node x =>
          cases x
          have different : node ≠ i := fun same => own (same ▸ rfl)
          simp [atomicHandlerBatch,event,different]
        | invoke | respond | stop | send | receive => simp [atomicHandlerBatch,event]
      have noDebit : atomicReportDebit q i j = 0 := by
        cases a with
        | internal node x =>
          cases x
          have different : node ≠ i := fun same => own (same ▸ rfl)
          simp [atomicReportDebit,event,different]
        | invoke | respond | stop | send | receive => simp [atomicReportDebit,event]
      simp only [show q.stateAt (j+1) = u by simp only [Path.stateAt,event],
        ← post,state,noDebit,atomicSearchCredits,noBatch,List.countP_nil,Nat.sub_zero,Nat.add_zero]
      exact not_handler_preserves_reportsDue run actual own

private theorem atomic_report_debit_le_one (q : AtomicHandlerPath Node Port) (i : Node) (j : Nat) :
    atomicReportDebit q i j ≤ 1 := by
  have ordinary (s : State Port) (p : Port) (m : Packet) : reportDebit s p m ≤ 1 := by
    cases m <;> simp [reportDebit]
    split <;> omega
  unfold atomicReportDebit
  split
  · split
    · dsimp only
      split
      · exact ordinary _ _ _
      · omega
    · omega
  · omega

/-- A debit attempted with a zero counter cannot remove a credit. -/
def atomicUnmatchedDebit (q : AtomicHandlerPath Node Port) (i : Node) (j : Nat) : Nat :=
  if ((q.stateAt j).localState i).reportsDue = 0 then atomicReportDebit q i j else 0

/-- The prefix accounts for every requested child Report and every
consumed nonparent Report. A zero-counter debit is recorded explicitly
rather than erased by natural-number subtraction. -/
theorem atomic_report_counter_prefix_balance
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (i : Node) (n : Nat) :
    let q := projectAtomic G r
    ((q.stateAt n).localState i).reportsDue +
      (∑ j ∈ Finset.range n, atomicReportDebit q i j) =
      (∑ j ∈ Finset.range n, atomicSearchCredits G q i j) +
      (∑ j ∈ Finset.range n, atomicUnmatchedDebit q i j) := by
  induction n with
  | zero =>
    have initialized : (atomicHandlerNetwork G).initial ((projectAtomic G r).start) :=
      (atomic_handler_execution run).1.1
    change (projectAtomic G r).start = ⟨fun _ => initial,fun _ => []⟩ at initialized
    simp [Path.stateAt,initialized,initial]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have step := atomic_report_counter_step run i n
    have small := atomic_report_debit_le_one (projectAtomic G r) i n
    rw [show atomicUnmatchedDebit (projectAtomic G r) i n =
      (if (((projectAtomic G r).stateAt n).localState i).reportsDue = 0
        then atomicReportDebit (projectAtomic G r) i n else 0) from rfl]
    split <;> omega


end DistributedAlgorithms.GHS.Protocol

