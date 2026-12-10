import DistributedAlgorithms.IOA.AsyncBellmanFordDiamondFair
import DistributedAlgorithms.IOA.AsyncBellmanFordQuiescence
import DistributedAlgorithms.IOA.FinitePrioritySchedule
import DistributedAlgorithms.IOA.FinitePriorityClock
import DistributedAlgorithms.IOA.ExecutionBlocks

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

open IOA
open scoped NNReal

noncomputable section

private abbrev model (depth : Nat) := network (wiring depth) (root depth) (weights depth)
private abbrev partition (depth : Nat) := tasks (wiring depth) (root depth) (weights depth)

private def delivery (depth : Nat) : (partition depth).Task :=
  ⟨.inr (finalPort depth),()⟩

private theorem member_delivery {depth : Nat} {a : Act (Vertex depth) (Edge depth)} :
    (partition depth).member (delivery depth) a ↔ ∃ m, a = .receive (finalPort depth) m := by
  change (∃ m, PointToPoint.port (finalPort depth) a = some (.receive,m)) ↔ _
  cases a <;> simp [PointToPoint.port]

private theorem member_stop_false {depth : Nat} (job : (partition depth).Task) (i : Vertex depth) :
    ¬ (partition depth).member job (.stop i) := by
  obtain ⟨component,localJob⟩ := job
  cases component with
  | inl _ => exact id
  | inr e =>
    change ¬ ∃ m : ℝ≥0, PointToPoint.port e (.stop i : Act (Vertex depth) (Edge depth)) = some (.receive,m)
    simp [PointToPoint.port]

private theorem controlled_labels {depth : Nat} {labels : List (Act (Vertex depth) (Edge depth))}
    (noStops : ∀ i, .stop i ∉ labels) :
    ∀ a ∈ labels, LocallyControlled (model depth) a := by
  intro a occurs
  cases a with
  | stop i => exact (noStops i occurs).elim
  | invoke _ x | respond _ x | internal _ x => exact x.elim
  | send e m =>
    exact (partition depth).controlled (c := ⟨.inl ((wiring depth).source e),⟨e,rfl⟩⟩)
      (show e = e from rfl)
  | receive e m =>
    apply (partition depth).controlled (c := ⟨.inr e,()⟩)
    change ∃ msg, PointToPoint.port e (.receive e m : Act (Vertex depth) (Edge depth)) = some (.receive,msg)
    exact ⟨m,by simp [PointToPoint.port]⟩

private theorem quiescent_final_empty {depth : Nat} {s : Config (Vertex depth) (Edge depth)}
    (disabled : ¬ (partition depth).Enabled (delivery depth) s) :
    inTransit s (finalPort depth) = [] := by
  let e := finalPort depth
  cases queue : inTransit s e with
  | nil => rfl
  | cons m tail =>
    exfalso
    apply disabled
    refine ⟨.receive e m,afterReceive (wiring depth) (weights depth) s e m tail,?_,real_receive_step s e queue⟩
    exact member_delivery.mpr ⟨m,rfl⟩

private theorem delivery_count {depth : Nat} {s t : Config (Vertex depth) (Edge depth)}
    {events : List (Act (Vertex depth) (Edge depth) × Config (Vertex depth) (Edge depth))}
    (run : PreferredSuffix (partition depth) (delivery depth) s events t) :
    (inTransit s (finalPort depth)).length ≤
      events.countP (fun pair => @decide ((partition depth).member (delivery depth) pair.1)
        (Classical.propDecidable _)) + (inTransit t (finalPort depth)).length := by
  classical
  induction run with
  | done _ => simp
  | @step s u t a events selected move _ ih =>
    rw [List.countP_cons]
    by_cases low : (partition depth).member (delivery depth) a
    · obtain ⟨m,rfl⟩ := member_delivery.mp low
      have queue := received_removes move
      rw [queue,List.length_cons]
      simp only [low,decide_true,ite_true]
      omega
    · cases a with
      | stop i =>
        obtain ⟨job,member⟩ := selected.1
        exact (member_stop_false job i member).elim
      | invoke _ x | respond _ x | internal _ x => exact x.elim
      | send e m =>
        by_cases same : e = finalPort depth
        · subst e
          rw [sent_appends move,List.length_append,List.length_singleton] at ih
          simp [low]
          omega
        · have sameQueue : inTransit u (finalPort depth) = inTransit s (finalPort depth) :=
            channel_unchanged move (by simp [trafficPort,same])
          rw [sameQueue] at ih
          simpa [low] using ih
      | receive e m =>
        have other : e ≠ finalPort depth := fun same => low (member_delivery.mpr ⟨m,by rw [same]⟩)
        have sameQueue : inTransit u (finalPort depth) = inTransit s (finalPort depth) :=
          channel_unchanged move (by simp [trafficPort,other])
        rw [sameQueue] at ih
        simpa [low] using ih

def deadlines (depth : Nat) (localCap deliveryCap : Duration) (job : (partition depth).Task) :
    Option Duration :=
  some (match job.1 with
    | .inl _ => localCap
    | .inr _ => deliveryCap)

/-- A fair stop-free execution on the diamond chain admits a task clock
whose final time is at least one whole delivery cap per original sink packet.
The finite prefix and all other service can take zero elapsed time. -/
theorem exponential_elapsed_lower_bound (depth : Nat) (localCap duration : Duration) :
    ∃ r : Path (Config (Vertex depth) (Edge depth)) (Act (Vertex depth) (Edge depth)),
      ∃ finish, r.IsFairExecution (partition depth) ∧ NoStops r ∧
        (∀ j ≥ finish, r.events.get? j = none) ∧
        (∀ c, ¬ (partition depth).Enabled c (r.stateAt finish)) ∧
        ∃ time : Nat → ℝ≥0, r.Admissible (partition depth) (deadlines depth localCap duration) time ∧
          (2^depth : Nat) * duration.val ≤ time finish := by
  classical
  obtain ⟨s,t,labels,initial,physical,stopFree,queueLength,_⟩ := exponential_fifo_prefix depth
  obtain ⟨cap,bounded⟩ := finite_stop_free_event_bound (wiring depth) (root depth) (weights depth)
  have localBound {u v actions} (init : (model depth).initial u)
      (run : Execution (model depth) u actions v)
      (clean : ∀ a ∈ actions, LocallyControlled (model depth) a) : actions.length ≤ cap := by
    refine bounded _ _ _ init run ?_
    intro i hit
    obtain ⟨job,belongs⟩ := ((partition depth).covers _).mp (clean _ hit)
    exact member_stop_false job i belongs
  obtain ⟨rest,terminal,suffix⟩ := preferred_continuation (partition depth) (delivery depth) cap
    localBound initial physical (controlled_labels stopFree)
  obtain ⟨warmup,labelEq,legal,last⟩ := physical.exists_path
  let before := Path.ofList s warmup
  let after := Path.ofList t rest
  let r := Path.ofList s (warmup++rest)
  let finish := warmup.length+rest.length
  have joined : before.join warmup after = r :=
    congrArg (Path.mk s) (Word.prepend_ofList warmup rest)
  have lasts : after.start = before.stateAt warmup.length := last.symm
  have endState : r.stateAt finish = terminal := by
    rw [← joined]
    exact (Path.join_state_add before after rfl lasts rest.length).trans suffix.terminal.1
  have ended (j : Nat) (later : finish ≤ j) : r.events.get? j = none := by
    change (warmup++rest)[j]? = none
    apply List.getElem?_eq_none
    simpa only [List.length_append] using later
  have terminalDisabled (c : (partition depth).Task) : ¬ (partition depth).Enabled c (r.stateAt finish) := by
    rw [endState]
    exact suffix.terminal.2 c
  have run : r.IsExecution (model depth) := by
    rw [← joined]
    exact ⟨initial,Path.join_legal legal rfl lasts suffix.legal⟩
  have stay (j : Nat) (later : finish ≤ j) : r.stateAt j = r.stateAt finish := by
    induction later with
    | refl => rfl
    | @step k earlier ih => simp [Path.stateAt,ended k earlier,ih]
  have fair : r.IsFairExecution (partition depth) := by
    refine ⟨run,fun c => Or.inr ?_⟩
    intro j
    refine ⟨max j finish,le_max_left _ _,?_⟩
    change ¬ (partition depth).Enabled c (r.stateAt (max j finish))
    rw [stay _ (le_max_right _ _)]
    exact terminalDisabled c
  have suffixEvent {j : Nat} {a : Act (Vertex depth) (Edge depth)} {u}
      (later : warmup.length ≤ j) (hit : r.events.get? j = some (a,u)) :
      after.events.get? (j-warmup.length) = some (a,u) := by
    rw [← joined] at hit
    change (Word.prepend warmup after.events).get? j = some (a,u) at hit
    rw [show j = warmup.length+(j-warmup.length) by omega,Word.prepend_get?_add] at hit
    exact hit
  have stopFreeRun : NoStops r := by
    intro k i u hit
    by_cases early : k < warmup.length
    · rw [← joined] at hit
      change (Word.prepend warmup after.events).get? k = _ at hit
      rw [Word.prepend_get?_lt _ _ early] at hit
      exact stopFree i (labelEq ▸ List.mem_map.mpr
        ⟨(.stop i,u),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
    · have preferred := suffix.transit_members _ _ _ (suffixEvent (by omega) hit)
      obtain ⟨job,member⟩ := preferred.1
      exact member_stop_false job i member
  have priority (j : Nat) (a : Act (Vertex depth) (Edge depth)) (u : Config (Vertex depth) (Edge depth))
      (later : warmup.length ≤ j) (hit : r.events.get? j = some (a,u))
      (low : (partition depth).member (delivery depth) a) :
      ∀ job, job ≠ delivery depth → ¬ (partition depth).Enabled job (r.stateAt j) := by
    have suffixStep := suffix.transit_members _ _ _ (suffixEvent later hit)
    have align : r.stateAt j = after.stateAt (j-warmup.length) := by
      rw [← joined]
      calc
        _ = (before.join warmup after).stateAt (warmup.length+(j-warmup.length)) := by congr 1; omega
        _ = _ := Path.join_state_add before after rfl lasts _
    rw [align]
    exact suffixStep.2 low
  exact ⟨r,finish,fair,stopFreeRun,ended,terminalDisabled,
    Path.delayedClock r (partition depth) (delivery depth) warmup.length duration.val,
    Path.delayed_clock_admissible (delivery depth) warmup.length finish duration.val
      (deadlines depth localCap duration) (by
        intro d eq
        change some duration = some d at eq
        cases eq
        exact le_rfl) ended terminalDisabled priority,
    by
      rw [Path.delayed_clock_finite (partition depth) (delivery depth) duration.val s warmup rest]
      have count := delivery_count suffix
      rw [queueLength,quiescent_final_empty (suffix.terminal.2 (delivery depth)),List.length_nil,Nat.add_zero] at count
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) zero_le⟩

end
end DistributedAlgorithms.AsyncBellmanFord.Diamond
