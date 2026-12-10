import DistributedAlgorithms.IOA.AsyncLayeredBFSAdmission

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem root_depth_zero (run : r.IsExecution (network G root)) (k : Nat) :
    (node (r.stateAt k) root).depth = some 0 := by
  have initial : node (r.stateAt 0) root = start root root := run.1 (.inl root)
  exact depth_persists run (Nat.zero_le k) (by simp [initial,start])

theorem exact_snapshot_already_contains (run : r.IsExecution (network G root))
    {a b h d : Nat} {i : Node} (earlier : a ≤ b)
    (exactAtA : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (stored : (node (r.stateAt b) i).depth = some d) (within : d ≤ h) :
    (node (r.stateAt a) i).depth = some d := by
  classical
  have walk := recorded_depth_has_walk run b i d stored
  let hops (n : Nat) := HopWalk G root i n
  have connected : ∃ n, hops n := ⟨d,walk⟩
  let least := Nat.find connected
  have bounded : least ≤ h := (Nat.find_min' connected walk).trans within
  have layer : i ∈ frontier G root least :=
    ⟨Nat.find_spec connected,fun n earlier => Nat.find_min connected earlier⟩
  have prior := (exactAtA i least).mpr ⟨bounded,layer⟩
  have same : least = d := Option.some.inj ((depth_persists run earlier prior).symm.trans stored)
  exact same ▸ prior

variable [Countable Node] [Countable Edge] [Fintype Edge]

/-- Every phase that the root begins in a stop-free weakly fair run has an
actual completion. Interior obligations are discharged by induction on
remaining tree height; frontier obligations follow from reliable delivery. -/
theorem begun_root_phase_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {t : Config Node Edge}
    (begin : r.events.get? a = some (.internal root .begin,t))
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b > a, CompletedAt r root h b := by
  obtain ⟨_,_,_,g,tag,post⟩ := actor_step (fair.1.2 _ _ _ begin)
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
  by_contra! absent
  have stays {b : Nat} (later : a+1 ≤ b) : (node (r.stateAt b) root).mode = .active h :=
    (active_stays_until_completion fair.1 later first (fun k lo _ => absent k lo)).1
  have snapshot := (every_root_advance_invariant fair.1 live ready).1
  have visit (measure : Nat) :
      ∀ {q d : Nat} {i : Node} {s : Local Edge},
        h-d = measure → a+1 ≤ q → d ≤ h → s.depth = some d →
        node (r.stateAt q) i = startLayer G i h s →
        ∃ b ≥ q, CompletedAt r i h b := by
    induction measure using Nat.strong_induction_on with
    | ind measure ih =>
      intro q d i s exactly after within depth entry
      by_cases frontier : d = h
      · subst d
        exact frontier_eventually_completes fair live entry depth
      · have interior : s.depth ≠ some h := by simp [depth,frontier]
        apply interior_eventually_completes_of_children fair live entry interior
        intro e child
        have registered : (node (r.stateAt q) i).children e = true := by
          rw [entry]
          simp [startLayer,interior,child.2]
        obtain ⟨source,parent⟩ := registered_child_has_parent fair.1 live q i e registered
        obtain ⟨_,p,sourceD,childD⟩ := actual_parent_depth fair.1 q parent
        have current : (node (r.stateAt q) i).depth = some d := by
          rw [entry]
          simp [startLayer,depth,frontier]
        rw [source,current] at sourceD
        have same : d = p := Option.some.inj sourceD
        subst p
        have childWithin : d+1 ≤ h := by omega
        have nonroot : G.target e ≠ root := by
          intro atRoot
          rw [atRoot,root_depth_zero fair.1 q] at childD
          cases childD
        have initial : a ≤ q := (Nat.le_succ a).trans after
        have oldDepth := exact_snapshot_already_contains fair.1 initial snapshot childD childWithin
        have oldParent := (known_parent_constant fair.1 initial oldDepth).symm.trans parent
        have queued : Frame.phase h ∈ (node (r.stateAt q) (G.source e)).pending e := by
          rw [source,entry]
          simp [startLayer,interior,child]
        obtain ⟨j,ordered,u,delivered⟩ := pending_eventually_delivered fair live queued
        have childEntry := started_root_phase_admits_child fair.1 live (initial.trans ordered)
          ready (stays (after.trans ordered)) nonroot oldDepth childWithin oldParent delivered
        have atDelivery := depth_persists fair.1 ordered childD
        have decreases : h-(d+1) < measure := by omega
        obtain ⟨b,afterEntry,completed⟩ := ih (h-(d+1)) decreases rfl
          (after.trans (ordered.trans (Nat.le_succ j))) childWithin atDelivery childEntry
        have late : q ≤ b := ordered.trans ((Nat.le_succ j).trans afterEntry)
        exact ⟨b,late,completed,parent_persists fair.1 late parent,nonroot⟩
  obtain ⟨b,later,closed⟩ :=
    visit (h-0) rfl le_rfl (Nat.zero_le h) (root_depth_zero fair.1 a) rootEntry
  exact absent b later closed

/-- Every root-ready boundary progresses through a real completion. -/
theorem root_advance_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, CompletedAt r root h b := by
  obtain ⟨begin,after,t,event,pre⟩ := root_advance_eventually_begins fair live ready
  obtain ⟨b,later,closed⟩ := begun_root_phase_eventually_completes fair live event pre
  exact ⟨b,after.trans later.le,closed⟩

end DistributedAlgorithms.LayeredBFS
