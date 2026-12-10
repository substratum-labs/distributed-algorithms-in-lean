import DistributedAlgorithms.IOA.AsyncLayeredBFSTerminationClock

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

/-- After the root finishes, the notification reaches a node of
minimum-hop depth d within d pending-delivery intervals. -/
theorem terminal_notification_by_depth
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {b h : Nat} (finish : RootFinishesAt r root b h)
    {i : Node} {d : Nat} (shortest : i ∈ frontier G root d) :
    ∃ j ≥ b, node (r.stateAt (j+1)) i = finishNotify G i (node (r.stateAt j) i) ∧
      time (j+1) ≤ time (b+1)+(d : ℝ≥0)*delta := by
  have frozen := finish
  obtain ⟨active,t,hit,_⟩ := frozen
  let closure : CompletedAt r root h b := ⟨active,t,hit⟩
  obtain ⟨a,earlier,ready⟩ := root_active_has_advance run active
  obtain ⟨exactStart,reciprocal⟩ := every_root_advance_invariant run live ready
  obtain ⟨g,within,eqLayer⟩ := reachable_in_terminal_old_ball run live finish shortest.1
  have same : g = d := le_antisymm
    (Nat.le_of_not_gt (fun lt => eqLayer.2 d lt shortest.1))
    (Nat.le_of_not_gt (fun lt => shortest.2 g lt eqLayer.1))
  subst g
  have known := (exactStart i d).mpr ⟨within,shortest⟩
  have tree := recorded_in_known_tree run reciprocal known within
  have before := root_entry_has_no_later_phase run ready
  clear shortest eqLayer within
  induction tree generalizing d with
  | refl =>
    have original : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    have zero : (node (r.stateAt a) root).depth = some 0 :=
      depth_persists run (Nat.zero_le a) (by simp [original,start])
    have equal := Option.some.inj (known.symm.trans zero)
    subst d
    exact ⟨b,le_rfl,finished_root_entry run finish,by simp⟩
  | @tail p c prior link ih =>
    obtain ⟨e,record,source,target,flag,atDepth,range⟩ := link
    obtain ⟨_,installed⟩ := registered_child_has_parent run live a p e flag
    obtain ⟨_,n,parentDepth,childDepth⟩ := actual_parent_depth run a installed
    rw [source] at parentDepth
    rw [target,known] at childDepth
    have oneMore : d = n+1 := Option.some.inj childDepth
    obtain ⟨q,after,entry,due⟩ := ih parentDepth
    have reg := child_registration_persists run (earlier.le.trans after) flag
    have queued : Frame.finished ∈ (node (r.stateAt (q+1)) (G.source e)).pending e := by
      rw [source,entry]
      exact finished_entry_queues_children ⟨source,reg⟩
    obtain ⟨j,late,u,event,wire⟩ := delivery e (q+1) _ queued
    have byDepth : time (j+1) ≤ time (b+1)+(d : ℝ≥0)*delta := by
      rw [oneMore,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact wire.trans (add_le_add due le_rfl)
    have nonroot : c ≠ root := by
      intro equal
      have original : node (r.stateAt 0) root = start root root := run.1 (.inl root)
      have zero : (node (r.stateAt a) root).depth = some 0 :=
        depth_persists run (Nat.zero_le a) (by simp [original,start])
      rw [equal,zero] at known
      have eq := Option.some.inj known
      omega
    by_cases already : (node (r.stateAt j) c).mode = .done
    · obtain ⟨k,old,opened,_⟩ := nonroot_done_has_finish_entry run nonroot already
      have kAfter : b ≤ k := by
        by_contra! early
        have became : (node (r.stateAt (k+1)) c).mode = .done := by rw [opened]; rfl
        have rootDone := terminal_node_implies_root_terminal run became
        have impossible := done_persists run early rootDone
        rw [active] at impossible
        cases impossible
      exact ⟨k,kAfter,opened,(clock.mono (Nat.succ_le_succ old.le)).trans byDepth⟩
    · have linked : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root c :=
        .tail prior ⟨e,record,source,target,flag,atDepth,range⟩
      obtain ⟨k,old,childDone⟩ := root_completion_covers_known_tree run live before closure linked
      have idle := (child_idle_or_done_after_root_finish run finish nonroot childDone old
        ((Nat.succ_le_succ after).trans late)).resolve_right already
      have still := parent_persists run ((earlier.le.trans after).trans ((Nat.le_succ q).trans late)) installed
      have entered := idle_child_enters_finish run live event (target.symm ▸ idle) still
      rw [target] at entered
      exact ⟨j,after.trans ((Nat.le_succ q).trans late),entered,byDepth⟩

def clockOutputTask (G : Wiring Node Edge) (root i : Node) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inr ())⟩

private theorem clock_output_member (i : Node) (act : Act Node Edge) :
    (tasks G root).member (clockOutputTask G root i) act ↔ ∃ p, act = .respond i p := by
  change taskOf G i act = some (.inr (.inr ())) ↔ _
  cases act with
  | invoke _ x => exact x.elim
  | send e m => by_cases here : G.source e = i <;> simp [taskOf,here]
  | respond j p => by_cases here : j = i <;> simp [taskOf,here]
  | internal j cmd => by_cases here : j = i <;> simp [taskOf,here]
  | stop | receive => simp [taskOf]

/-- An already notified process produces its actual parent report within
one output-task deadline, or already reported before the anchor boundary. -/
theorem notified_reports_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {a : Nat} {i : Node} {ell : Duration}
    (cap : bound (clockOutputTask G root i) = some ell)
    (marked : (node (r.stateAt a) i).notified = true) :
    ∃ j p t, r.events.get? j = some (.respond i p,t) ∧ time (j+1) ≤ time a+ell.val := by
  by_cases reported : (node (r.stateAt a) i).reported = true
  · obtain ⟨j,earlier,p,t,hit⟩ := (node_reported_iff_occurrence run i a).mp reported
    exact ⟨j,p,t,hit,(clock.mono earlier).trans (le_self_add ..)⟩
  · have enabled := notified_output_enabled run live marked (Bool.eq_false_of_not_eq_true reported)
    obtain ⟨j,after,⟨label,t,hit,closed⟩,due⟩ := clock.wait
      (clockOutputTask G root i) a ell cap enabled
    rcases closed with actual | disabled
    · obtain ⟨p,rfl⟩ := (clock_output_member i label).mp actual
      exact ⟨j,p,t,hit,due⟩
    · have markedAfter := notification_stays run (after.trans (Nat.le_succ j)) marked
      have latch : (node (r.stateAt (j+1)) i).reported = true := by
        by_contra fresh
        have enabledAfter := notified_output_enabled run live markedAfter (Bool.eq_false_of_not_eq_true fresh)
        rw [Path.poststate hit] at enabledAfter
        exact disabled enabledAfter
      obtain ⟨k,earlier,p,u,report⟩ := (node_reported_iff_occurrence run i (j+1)).mp latch
      exact ⟨k,p,u,report,(clock.mono earlier).trans due⟩

variable [Fintype Edge] [Finite Node]

/-- The same actual terminal phase certifies all depths and provides
absolute deadlines for every reachable node's parent report. -/
theorem layered_bfs_reports_within_time
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    (outputCap : ∀ i, bound (clockOutputTask G root i) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val ∧
      ∀ i depth, i ∈ frontier G root depth →
        ∃ j p t, r.events.get? j = some (.respond i p,t) ∧
          time (j+1) ≤ phaseSeriesBudget (H+1) delta ell.val+(depth : ℝ≥0)*delta+ell.val := by
  obtain ⟨b,H,finish,eccentricity,rootDue⟩ :=
    layered_bfs_root_finish_time fair live clock delivery beginCap completeCap
  refine ⟨b,H,finish,eccentricity,rootDue,?_⟩
  intro i depth shortest
  obtain ⟨a,_,entry,notificationDue⟩ :=
    terminal_notification_by_depth fair.1 live clock delivery finish shortest
  have marked : (node (r.stateAt (a+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit,reportDue⟩ := notified_reports_by fair.1 live clock (outputCap i) marked
  exact ⟨j,p,t,hit,reportDue.trans (add_le_add (notificationDue.trans (add_le_add rootDue le_rfl)) le_rfl)⟩

end DistributedAlgorithms.LayeredBFS
