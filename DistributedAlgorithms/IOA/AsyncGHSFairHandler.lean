import DistributedAlgorithms.IOA.AsyncGHSOutboxFlush
import DistributedAlgorithms.IOA.AsyncGHSReportMinimum

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem before_handler_local {i : Node} {s t : State Port} {a : Action Node Port}
    (move : localStep G i s a t) (awake : s.phase ≠ .asleep)
    (other : a ≠ .internal i ()) :
    t.phase = s.phase ∧ s.inbox <+: t.inbox ∧ (s.outbox = [] → t.outbox = []) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    have same : wakeInput G i s = s := by
      unfold wakeInput
      split
      · rfl
      · simp [wake,awake]
    rw [same]
    exact ⟨rfl,by rfl,id⟩
  | internal j x =>
    cases x
    exact (other (move.1 ▸ rfl)).elim
  | receive p m =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨rfl,⟨[(G.reverse p,m)],rfl⟩,id⟩
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨rfl,by rfl,id⟩
  | send p m =>
    obtain ⟨_,_,tail,head,rfl⟩ := move
    refine ⟨rfl,by rfl,?_⟩
    intro empty
    simp [empty] at head

/-- A physical local handler event at this process. -/
def HandlerAt (r : Path (Config Node Port) (Action Node Port)) (i : Node) (j : Nat) : Prop :=
  ∃ t, r.events.get? j = some (.internal i (),t)

/-- The zero-based order of the actual handler after the indicated
start state, without counting transport or missing events. -/
inductive HandlerTurn (r : Path (Config Node Port) (Action Node Port)) (i : Node) :
    Nat → Nat → Nat → Prop
  | first {start j} (after : start ≤ j)
      (quiet : ∀ h, start ≤ h → h < j → ¬ HandlerAt r i h)
      (occurs : HandlerAt r i j) : HandlerTurn r i start 0 j
  | next {start first j rank} (head : HandlerTurn r i start 0 first)
      (tail : HandlerTurn r i (first+1) rank j) : HandlerTurn r i start (rank+1) j

private theorem before_handler_history (run : r.IsExecution (network G)) {i : Node} {n j : Nat}
    (later : n ≤ j) (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (quiet : ∀ h, n ≤ h → h < j → ¬ HandlerAt r i h) :
    (r.stateAt j (.inl i)).phase = (r.stateAt n (.inl i)).phase ∧
      (r.stateAt n (.inl i)).inbox <+: (r.stateAt j (.inl i)).inbox ∧
      ((r.stateAt n (.inl i)).outbox = [] → (r.stateAt j (.inl i)).outbox = []) := by
  induction later with
  | refl => exact ⟨rfl,by rfl,id⟩
  | @step k before ih =>
    obtain ⟨phase,inbox,empty⟩ := ih (fun h after earlier => quiet h after (Nat.lt_succ_of_lt earlier))
    cases hit : r.events.get? k with
    | none => simpa only [Path.stateAt,hit] using And.intro phase ⟨inbox,empty⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t hit).2 (.inl i)
      simp only [Path.stateAt,hit]
      unfold Participates at part
      split at part
      · simpa only [part] using (And.intro phase ⟨inbox,empty⟩)
      · have other : a ≠ .internal i () := fun same =>
          quiet k before (Nat.lt_succ_self _) ⟨t,same ▸ hit⟩
        have oldAwake : (r.stateAt k (.inl i)).phase ≠ .asleep := fun asleep => awake (phase.symm.trans asleep)
        obtain ⟨keepPhase,keepInbox,keepEmpty⟩ := before_handler_local part oldAwake other
        exact ⟨keepPhase.trans phase,inbox.trans keepInbox,keepEmpty ∘ empty⟩

section Fair

variable [Countable Node] [Countable Port]

private def handleTask (G : Links Node Port) (i : Node) : (tasks G).Task :=
  ⟨.inl i,.inl ()⟩

private theorem handle_enabled {s : Config Node Port} {i : Node}
    (live : (s (.inl i)).stopped = false)
    (active : (s (.inl i)).phase ≠ .halted)
    (waiting : (s (.inl i)).inbox ≠ []) (empty : (s (.inl i)).outbox = []) :
    (tasks G).Enabled (handleTask G i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G))
    (PointToPoint.localTasks (endpoints G) (processTasks G)) s (.inl i) (.inl ())).2
  exact ⟨.internal i (), handle (G.incident i) G.weight (s (.inl i)),
    ⟨rfl,rfl⟩,rfl,live,active,waiting,empty,rfl⟩

/-- A waiting inbox at an awake, nonhalted and live process leads
to an actual local service even when its outbox starts nonempty. -/
theorem fair_awake_waiting_eventually_handles (fair : r.IsFairExecution (tasks G))
    {i : Node} {n : Nat}
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : (r.stateAt n (.inl i)).phase ≠ .halted)
    (waiting : (r.stateAt n (.inl i)).inbox ≠ [])
    (live : ∀ j, n ≤ j → (r.stateAt j (.inl i)).stopped = false) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.internal i (),t) := by
  by_contra! absent
  have quiet {m j : Nat} (after : n ≤ m) :
      ∀ h, m ≤ h → h < j → ¬ HandlerAt r i h := by
    intro h lower _ ⟨t,event⟩
    exact absent h (after.trans lower) t event
  obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair live
  obtain ⟨fromStart,empty⟩ := flush.empty_at_end
  have atFinish := before_handler_history fair.1 fromStart awake (quiet (m := n) le_rfl)
  rcases fair.2 (handleTask G i) with acts | off
  · obtain ⟨j,later,a,t,event,member⟩ := acts n
    change (processTasks G i).member (.inl ()) a at member
    cases a with
    | internal l x =>
      cases x
      have same : l = i := member.2
      exact absent j later t (same ▸ event)
    | send p m =>
      obtain ⟨port,impossible,_⟩ := member
      cases impossible
    | invoke | respond | stop | receive => exact member.elim
  · obtain ⟨j,later,disabled⟩ := off finish
    have fromFinish := before_handler_history fair.1 later
      (fun asleep => awake (atFinish.1.symm.trans asleep)) (quiet fromStart)
    have nonempty : (r.stateAt j (.inl i)).inbox ≠ [] := by
      intro cleared
      obtain ⟨extra,joined⟩ := atFinish.2.1.trans fromFinish.2.1
      rw [cleared,List.append_eq_nil_iff] at joined
      exact waiting joined.1
    have notHalted : (r.stateAt j (.inl i)).phase ≠ .halted :=
      fun halted => active (atFinish.1.symm.trans (fromFinish.1.symm.trans halted))
    exact disabled (handle_enabled (live j (fromStart.trans later)) notHalted nonempty
      (fromFinish.2.2 empty))

private theorem fair_first_handler_preserves_inbox_prefix (fair : r.IsFairExecution (tasks G))
    {i : Node} {n : Nat}
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : (r.stateAt n (.inl i)).phase ≠ .halted)
    (waiting : (r.stateAt n (.inl i)).inbox ≠ [])
    (live : ∀ j, n ≤ j → (r.stateAt j (.inl i)).stopped = false) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt n (.inl i)).inbox <+: (r.stateAt j (.inl i)).inbox ∧ HandlerTurn r i n 0 j := by
  classical
  let occurs (j : Nat) := n ≤ j ∧ HandlerAt r i j
  have someHandler : ∃ j, occurs j :=
    fair_awake_waiting_eventually_handles fair awake active waiting live
  let j := Nat.find someHandler
  obtain ⟨later,t,event⟩ : occurs j := Nat.find_spec someHandler
  have quiet (h : Nat) (after : n ≤ h) (earlier : h < j) (service : HandlerAt r i h) : False :=
    Nat.find_min someHandler earlier ⟨after,service⟩
  have before := before_handler_history fair.1 later awake quiet
  exact ⟨j,later,t,event,before.2.1,.first later quiet ⟨t,event⟩⟩

/-- An original buffered occurrence eventually reaches the head
and is serviced if the process remains live, awake and nonhalted.
A deferral puts a copy of the serviced packet behind the tail. -/
theorem fair_buffered_occurrence_eventually_serviced (fair : r.IsFairExecution (tasks G))
    {i : Node} {first index : Nat} {p : Port} {m : Packet}
    (queued : (r.stateAt first (.inl i)).inbox[index]? = some (p,m))
    (live : ∀ j, first ≤ j → (r.stateAt j (.inl i)).stopped = false)
    (awake : ∀ j, first ≤ j → (r.stateAt j (.inl i)).phase ≠ .asleep)
    (active : ∀ j, first ≤ j → (r.stateAt j (.inl i)).phase ≠ .halted) :
    ∃ j ≥ first, ∃ t rest,
      r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,m) :: rest ∧ HandlerTurn r i first index j := by
  suffices general : ∀ k n, first ≤ n → (r.stateAt n (.inl i)).inbox[k]? = some (p,m) →
      ∃ j ≥ n, ∃ t rest, r.events.get? j = some (.internal i (),t) ∧
        (r.stateAt j (.inl i)).inbox = (p,m) :: rest ∧ HandlerTurn r i n k j from
    general index first le_rfl queued
  intro k
  induction k with
  | zero =>
    intro n after waiting
    have nonempty : (r.stateAt n (.inl i)).inbox ≠ [] := by
      intro cleared
      simp [cleared] at waiting
    obtain ⟨j,later,t,event,retained,turn⟩ :=
      fair_first_handler_preserves_inbox_prefix fair (awake n after) (active n after) nonempty
        (fun h lower => live h (after.trans lower))
    obtain ⟨extra,eq⟩ := retained
    have atHead : (r.stateAt j (.inl i)).inbox[0]? = some (p,m) := by
      rw [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting]
    cases pre : (r.stateAt j (.inl i)).inbox with
    | nil => simp [pre] at atHead
    | cons entry rest =>
      have pair : entry = (p,m) := by simpa [pre] using atHead
      exact ⟨j,later,t,rest,event,pair ▸ pre,turn⟩
  | succ k ih =>
    intro n after waiting
    have nonempty : (r.stateAt n (.inl i)).inbox ≠ [] := by
      intro cleared
      simp [cleared] at waiting
    obtain ⟨j,later,t,event,retained,turn⟩ :=
      fair_first_handler_preserves_inbox_prefix fair (awake n after) (active n after) nonempty
        (fun h lower => live h (after.trans lower))
    obtain ⟨extra,eq⟩ := retained
    have atPosition : (r.stateAt j (.inl i)).inbox[k+1]? = some (p,m) := by
      rw [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting]
    cases pre : (r.stateAt j (.inl i)).inbox with
    | nil => simp [pre] at atPosition
    | cons entry rest =>
      obtain ⟨q,msg⟩ := entry
      have onTail : rest[k]? = some (p,m) := by simpa [pre] using atPosition
      have effect := service_head_effect fair.1.2 event pre
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      obtain ⟨suffix,appended⟩ := dispatch_inbox_prefix (G.incident i) G.weight
        {r.stateAt j (.inl i) with inbox := rest} q msg
      have stays : (r.stateAt (j+1) (.inl i)).inbox[k]? = some (p,m) := by
        rw [post,effect,←appended,List.getElem?_append_left (List.getElem?_eq_some_iff.mp onTail).1,onTail]
      obtain ⟨h,afterSend,v,tail,serviced,front,rank⟩ :=
        ih (j+1) (after.trans (later.trans (Nat.le_succ j))) stays
      exact ⟨h,later.trans ((Nat.le_succ j).trans afterSend),v,tail,serviced,front,.next turn rank⟩



end Fair

end DistributedAlgorithms.GHS.Protocol

