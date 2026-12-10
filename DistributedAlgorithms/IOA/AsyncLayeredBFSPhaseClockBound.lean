import DistributedAlgorithms.IOA.AsyncLayeredBFSInteriorClock
import DistributedAlgorithms.IOA.AsyncLayeredBFSFairPhase

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

def roundDuration (levels : Nat) (delta ell : ℝ≥0) : ℝ≥0 :=
  (↑(levels+1) : ℝ≥0) * (delta+delta+ell)

theorem roundDuration_succ (levels : Nat) (delta ell : ℝ≥0) :
    roundDuration (levels+1) delta ell =
      delta + roundDuration levels delta ell + delta + ell := by
  simp only [roundDuration,Nat.cast_add,Nat.cast_one]
  ring

/-- A begun root phase finishes within one search/reply or broadcast/return
budget per level. The proof times actual FIFO events and commands. -/
theorem begun_root_phase_completes_by
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {a h : Nat} {t : Config Node Edge}
    (begin : r.events.get? a = some (.internal root .begin,t))
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b > a, CompletedAt r root h b ∧
      time (b+1) ≤ time (a+1)+roundDuration h delta ell.val := by
  obtain ⟨_,_,_,g,tag,post⟩ := actor_step (run.2 _ _ _ begin)
  change (node (r.stateAt a) root).mode = .advance g at tag
  change node t root = startLayer G root g (node (r.stateAt a) root) at post
  rw [ready] at tag
  cases tag
  have rootEntry : node (r.stateAt (a+1)) root = startLayer G root h (node (r.stateAt a) root) :=
    (congrArg (fun s => node s root) (Path.poststate begin)).trans post
  have first : (node (r.stateAt (a+1)) root).mode = .active h := by
    rw [rootEntry]
    unfold startLayer
    split <;> rfl
  let deadline := time (a+1)+roundDuration h delta ell.val
  by_contra! absent
  have rootActive {j : Nat} (later : a+1 ≤ j) (due : time j ≤ deadline) :
      (node (r.stateAt j) root).mode = .active h := by
    apply (active_stays_until_completion run later first ?_).1
    intro b lo hi completed
    exact (not_lt_of_ge ((clock.mono hi).trans due)) (absent b lo completed)
  have snapshot := (every_root_advance_invariant run live ready).1
  have visit (rank : Nat) :
      ∀ {q d : Nat} {i : Node} {s : Local Edge},
        h-d = rank → a+1 ≤ q → d ≤ h → s.depth = some d →
        node (r.stateAt q) i = startLayer G i h s →
        time q + roundDuration rank delta ell.val ≤ deadline →
        ∃ b ≥ q, CompletedAt r i h b ∧ time (b+1) ≤ time q+roundDuration rank delta ell.val := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro q d i s exactly after within depth entry boundNode
      by_cases frontier : d = h
      · subst d
        have zero : rank = 0 := by simpa using exactly.symm
        subst rank
        obtain ⟨b,later,complete,due⟩ :=
          frontier_completes_by_of_pending_cap run live clock delivery (completeCap i) entry depth
        exact ⟨b,later,complete,by simpa [roundDuration,add_assoc] using due⟩
      · have interior : s.depth ≠ some h := by simp [depth,frontier]
        let limit := time q + delta + roundDuration (h-(d+1)) delta ell.val
        have descend : h-(d+1)+1 = rank := by omega
        have parentsBudget : limit+delta+ell.val = time q+roundDuration rank delta ell.val := by
          rw [← descend,roundDuration_succ]
          simp [limit,add_assoc]
        have onTime : time q ≤ limit := by
          unfold limit
          exact (le_self_add ..).trans (le_self_add ..)
        have childDue : ∀ e, childPort G i s e →
            ∃ b ≥ q, CompletedAt r (G.target e) h b ∧
              (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root ∧
              time (b+1) ≤ limit := by
          intro e child
          have reg : (node (r.stateAt q) i).children e = true := by
            rw [entry]; simp [startLayer,interior,child.2]
          obtain ⟨source,parent⟩ := registered_child_has_parent run live q i e reg
          obtain ⟨_,g,sourceD,childD⟩ := actual_parent_depth run q parent
          have current : (node (r.stateAt q) i).depth = some d := by
            rw [entry]; simp [startLayer,depth,frontier]
          rw [source,current] at sourceD
          have same : d = g := Option.some.inj sourceD
          subst g
          have childWithin : d+1 ≤ h := by omega
          have nonroot : G.target e ≠ root := by
            intro atRoot
            rw [atRoot,root_depth_zero run q] at childD
            cases childD
          have initial : a ≤ q := (Nat.le_succ a).trans after
          have oldDepth := exact_snapshot_already_contains run initial snapshot childD childWithin
          have oldParent := (known_parent_constant run initial oldDepth).symm.trans parent
          have queued : Frame.phase h ∈ (node (r.stateAt q) (G.source e)).pending e := by
            rw [source,entry]; simp [startLayer,interior,child]
          obtain ⟨j,ordered,u,delivered,deliveryDue⟩ := delivery e q _ queued
          have childBudget : time (j+1)+roundDuration (h-(d+1)) delta ell.val ≤ limit :=
            add_le_add deliveryDue le_rfl
          have limitBound : limit ≤ deadline := by
            exact (le_self_add ..).trans ((le_self_add ..).trans (parentsBudget ▸ boundNode))
          have atDelivery : time j ≤ deadline :=
            (clock.mono (Nat.le_succ j)).trans (deliveryDue.trans ((le_self_add ..).trans limitBound))
          have childEntry := started_root_phase_admits_child run live (initial.trans ordered)
            ready (rootActive (after.trans ordered) atDelivery) nonroot oldDepth childWithin oldParent delivered
          have depthAtDelivery := depth_persists run ordered childD
          have decreasing : h-(d+1) < rank := by omega
          obtain ⟨b,afterEntry,completed,byChild⟩ := ih (h-(d+1)) decreasing rfl
            (after.trans (ordered.trans (Nat.le_succ j))) childWithin depthAtDelivery childEntry
            (childBudget.trans limitBound)
          have late : q ≤ b := ordered.trans ((Nat.le_succ j).trans afterEntry)
          exact ⟨b,late,completed,parent_persists run late parent,nonroot,byChild.trans childBudget⟩
        obtain ⟨b,later,complete,due⟩ := interior_completes_by_of_child_completions
          run live clock delivery (completeCap i) entry interior onTime childDue
        exact ⟨b,later,complete,by rwa [parentsBudget] at due⟩
  obtain ⟨b,later,completed,due⟩ :=
    visit h (by simp) le_rfl (Nat.zero_le h) (root_depth_zero run a) rootEntry le_rfl
  exact (not_lt_of_ge due) (absent b later completed)

/-- The elapsed time from an advance boundary includes one begin-task
deadline and the corresponding round duration. -/
theorem root_advance_completes_by
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, CompletedAt r root h b ∧ time (b+1) ≤ time a+ell.val+roundDuration h delta ell.val := by
  obtain ⟨j,after,t,began,pre,due⟩ := root_begins_by run live clock beginCap ready
  obtain ⟨b,late,completed,byPhase⟩ :=
    begun_root_phase_completes_by run live clock delivery completeCap began pre
  exact ⟨b,after.trans late.le,completed,byPhase.trans (add_le_add due le_rfl)⟩

end DistributedAlgorithms.LayeredBFS
