import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerExecution
import DistributedAlgorithms.IOA.AsyncGHSFairHandler

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable [Countable Node] [Countable Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem eventual_wire_receive (fair : r.IsFairExecution (tasks G))
    {n p} (loaded : wirePackets (r.stateAt n) p ≠ []) :
    ∃ j ≥ n, ∃ m u, r.events.get? j = some (.receive p m,u) := by
  by_contra! absent
  have stays (j : Nat) (after : n ≤ j) : wirePackets (r.stateAt j) p ≠ [] := by
    induction after with
    | refl => exact loaded
    | @step k after ih =>
      cases event : r.events.get? k with
      | none => simpa only [Path.stateAt,event] using ih
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
            (r.stateAt k (.inr p)) a (t (.inr p)) := (fair.1.2 k a t event).2 (.inr p)
        simp only [Path.stateAt,event]
        cases a with
        | send q m =>
          by_cases same : q = p
          · subst q
            have appended : wirePackets t p = wirePackets (r.stateAt k) p ++ [m] := by
              simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
                SerialFIFO.channel] using part
            rw [appended]
            simp
          · have sameQueue : wirePackets t p = wirePackets (r.stateAt k) p := by
              simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
            exact sameQueue.symm ▸ ih
        | receive q m =>
          by_cases same : q = p
          · exact (absent k after m t (same ▸ event)).elim
          · have sameQueue : wirePackets t p = wirePackets (r.stateAt k) p := by
              simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
            exact sameQueue.symm ▸ ih
        | respond _ impossible => exact impossible.elim
        | invoke | stop | internal =>
          have sameQueue : wirePackets t p = wirePackets (r.stateAt k) p := by
            simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
          exact sameQueue.symm ▸ ih
  let task : (tasks G).Task := ⟨.inr p,()⟩
  rcases fair.2 task with acts | off
  · obtain ⟨j,jn,a,t,event,member⟩ := acts n
    change ∃ packet, PointToPoint.port p a = some (.receive,packet) at member
    obtain ⟨packet,decoded⟩ := member
    cases a <;> simp [PointToPoint.port] at decoded
    rename_i q m
    by_cases eq : q = p
    · exact absent j jn m t (eq ▸ event)
    · simp [eq] at decoded
  · obtain ⟨j,jn,disabled⟩ := off n
    apply disabled
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G))
      (PointToPoint.localTasks (endpoints G) (processTasks G)) _ (.inr p) ()).2
    exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port p) (.receive p)
      (fun m => by simp [PointToPoint.port]) _).2 (stays j jn)

private theorem eventually_atomic_task_occurs_or_is_disabled
    (fair : r.IsFairExecution (tasks G))
    (running : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (c : (atomicHandlerTasks G).Task) (n : Nat) :
    ∃ j ≥ n, (∃ a t, r.events.get? j = some (a,t) ∧ (atomicHandlerTasks G).member c a) ∨
      ¬ (atomicHandlerTasks G).Enabled c (atomicHandlerView G (r.stateAt j)) := by
  classical
  by_contra absent
  have stays (j : Nat) (jn : n ≤ j) :
      (atomicHandlerTasks G).Enabled c (atomicHandlerView G (r.stateAt j)) :=
    Classical.byContradiction (fun off => absent ⟨j,jn,Or.inr off⟩)
  have noOccurrence {j a t} (jn : n ≤ j) (ev : r.events.get? j = some (a,t))
      (member : (atomicHandlerTasks G).member c a) : False :=
    absent ⟨j,jn,Or.inl ⟨a,t,ev,member⟩⟩
  rcases c with i | p
  · by_cases laterAwake : ∃ k ≥ n, (r.stateAt k (.inl i)).phase ≠ .asleep
    · obtain ⟨k,kn,awake⟩ := laterAwake
      have active := (atomic_handler_enabled_iff (G := G) _ i).1 (stays k kn)
      obtain ⟨j,jk,t,handled⟩ := fair_awake_waiting_eventually_handles fair awake active.2.1
        active.2.2 (fun j _ => running j i)
      exact noOccurrence (kn.trans jk) handled (atomic_handle_member (G := G) i)
    · have asleep (j : Nat) (jn : n ≤ j) : (r.stateAt j (.inl i)).phase = .asleep :=
        Classical.byContradiction (fun awake => laterAwake ⟨j,jn,awake⟩)
      let task : (tasks G).Task := ⟨.inl i,.inl ()⟩
      rcases fair.2 task with acts | off
      · obtain ⟨j,jn,a,t,event,member⟩ := acts n
        change (processTasks G i).member (.inl ()) a at member
        cases a with
        | internal l x =>
          cases x
          have same : l = i := member.2
          subst l
          exact noOccurrence jn event (atomic_handle_member (G := G) i)
        | send q msg => obtain ⟨_,bad,_⟩ := member; cases bad
        | invoke | respond | stop | receive => exact member.elim
      · obtain ⟨j,jn,disabled⟩ := off n
        have empty := (sleeping_quiet_at fair.1 j i (asleep j jn)).1
        have active := (atomic_handler_enabled_iff (G := G) _ i).1 (stays j jn)
        apply disabled
        apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G))
          (PointToPoint.localTasks (endpoints G) (processTasks G)) _ (.inl i) (.inl ())).2
        exact ⟨.internal i (),handle (G.incident i) G.weight (r.stateAt j (.inl i)),
          ⟨rfl,rfl⟩,rfl,running j i,active.2.1,active.2.2,empty,rfl⟩
  · obtain ⟨finish,flush⟩ := fair_live_outbox_flush (G := G) fair
      (i := G.source p) (first := n) (fun j _ => running j _)
    obtain ⟨fn,empty⟩ := flush.empty_at_end
    have waiting := (atomic_delivery_enabled_iff (G := G) _ p).1 (stays finish fn)
    have loaded : wirePackets (r.stateAt finish) p ≠ [] := by
      simpa [atomicHandlerView,atomicHandlerWire,empty,portPayloads] using waiting
    obtain ⟨j,jf,m,t,received⟩ := eventual_wire_receive fair loaded
    exact noOccurrence (fn.trans jf) received (atomic_receive_member (G := G) p m)

/-- Full execution projection, including weak fairness, for a run in
which the concrete sender never stops while its outputs await draining. -/
theorem atomic_handler_fair_execution
    (fair : r.IsFairExecution (tasks G))
    (running : ∀ n i, (r.stateAt n (.inl i)).stopped = false) :
    (r.project (atomicHandlerNetwork G) (atomicHandlerView G)).IsFairExecution (atomicHandlerTasks G) := by
  classical
  obtain ⟨exec,states⟩ := atomic_handler_execution fair.1
  refine ⟨exec,?_⟩
  let A := atomicHandlerNetwork G
  let count := r.localCount A
  let projected := r.project A (atomicHandlerView G)
  intro c
  by_cases recurring : UnboundedlyOften (projected.TaskOccurs (atomicHandlerTasks G) c)
  · exact Or.inl recurring
  · right
    unfold UnboundedlyOften at recurring
    push Not at recurring
    obtain ⟨quietFrom,quiet⟩ := recurring
    intro k
    by_cases found : ∃ n, max k quietFrom ≤ count n
    · obtain ⟨n,start⟩ := found
      obtain ⟨j,jn,occurs | off⟩ := eventually_atomic_task_occurs_or_is_disabled fair running c n
      · obtain ⟨a,t,event,member⟩ := occurs
        have sig := (atomicHandlerTasks G).signature_of_member member
        have reflected := (r.project_event_iff A (atomicHandlerView G) (count j) a _).2
          ⟨j,t,event,sig,rfl,rfl⟩
        exact (quiet (count j) ((Nat.le_max_right ..).trans (start.trans (Word.rank_mono _ jn)))
          ⟨a,_,reflected,member⟩).elim
      · exact ⟨count j,(Nat.le_max_left ..).trans (start.trans (Word.rank_mono _ jn)),
          fun enabled => off (states j ▸ enabled)⟩
    · push Not at found
      let Reaches := fun a => ∃ n, count n = a
      have bounded (n : Nat) : count n ≤ max k quietFrom := (found n).le
      obtain ⟨n,hn⟩ := Nat.findGreatest_spec (P := Reaches) (bounded 0) ⟨0,rfl⟩
      have maxCount (j : Nat) : count j ≤ count n := by
        rw [hn]
        exact Nat.le_findGreatest (P := Reaches) (bounded j) ⟨j,rfl⟩
      have erased (j : Nat) (jn : n ≤ j) (a : Action Node Port) (t : Config Node Port)
          (event : r.events.get? j = some (a,t)) : signature A a = false := by
        cases sig : signature A a with
        | false => rfl
        | true =>
          have increase : count (j+1) = count j + 1 := by
            simp [count,Path.localCount,Word.rank,event,sig]
          have monotone : count n ≤ count j := Word.rank_mono _ jn
          have bound := maxCount (j+1)
          omega
      obtain ⟨xs,_,finite,terminal⟩ := Path.project_terminal fair.1.2
        physical_step_in_atomic_handler_view n erased
      obtain ⟨j,jn,occurs | off⟩ := eventually_atomic_task_occurs_or_is_disabled fair running c n
      · obtain ⟨a,t,event,member⟩ := occurs
        have sig := (atomicHandlerTasks G).signature_of_member member
        rw [erased j jn a t event] at sig
        cases sig
      · have atEnd : ¬ (atomicHandlerTasks G).Enabled c (projected.stateAt xs.length) :=
          fun enabled => off ((terminal j jn).symm ▸ enabled)
        change projected.events = Word.ofList xs at finite
        have stop : projected.events.get? xs.length = none := by
          rw [finite]
          simp [Word.ofList]
        have same (m : Nat) (bound : xs.length ≤ m) :
            projected.stateAt m = projected.stateAt xs.length := by
          induction bound with
          | refl => rfl
          | @step j prev ih =>
            rw [Path.stateAt,projected.events.none_of_le stop prev]
            exact ih
        refine ⟨max k xs.length,Nat.le_max_left ..,?_⟩
        change ¬ (atomicHandlerTasks G).Enabled c (projected.stateAt (max k xs.length))
        rw [same _ (Nat.le_max_right ..)]
        exact atEnd


end DistributedAlgorithms.GHS.Protocol

