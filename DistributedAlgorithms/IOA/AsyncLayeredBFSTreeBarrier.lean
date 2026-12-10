import DistributedAlgorithms.IOA.AsyncLayeredBFSActivation

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def KnownChild (s : Config Node Edge) (h : Nat) (p c : Node) : Prop :=
  ∃ e depth, G.source e = p ∧ G.target e = c ∧
    (node s p).children e = true ∧ (node s c).depth = some depth ∧ depth ≤ h

def CompletedAt (r : Path (Config Node Edge) (Act Node Edge)) (i : Node) (h b : Nat) : Prop :=
  (node (r.stateAt b) i).mode = .active h ∧
    ∃ t, r.events.get? b = some (.internal i .complete,t)

private theorem activation_after_boundary (run : r.IsExecution (network G root))
    {i : Node} {h a j : Nat} (before : stamp (node (r.stateAt a) i) ≤ h)
    (entry : node (r.stateAt (j+1)) i = startLayer G i h (node (r.stateAt j) i)) : a ≤ j := by
  have entered : stamp (node (r.stateAt (j+1)) i) = h+1 := by
    rw [entry]
    unfold startLayer
    split <;> rfl
  by_contra! earlier
  have mono : stamp (node (r.stateAt (j+1)) i) ≤ stamp (node (r.stateAt a) i) :=
    actual_stamp_mono run i earlier
  rw [entered] at mono
  omega

/-- From a phase boundary preceding every activation, completion of a parent
certifies an earlier completion at each previously registered child within
the phase's depth. -/
theorem a_known_child_completed (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {p c : Node}
    (before : stamp (node (r.stateAt a) p) ≤ h)
    (closed : CompletedAt r p h b)
    (child : KnownChild (G := G) (r.stateAt a) h p c) :
    ∃ k < b, CompletedAt r c h k := by
  obtain ⟨e,depth,source,target,registered,childDepth,inRange⟩ := child
  obtain ⟨_,parentPort⟩ := registered_child_has_parent run live a p e registered
  obtain ⟨_,parentDepth,parentValue,childValue⟩ := actual_parent_depth run a parentPort
  have below : parentDepth < h := by
    rw [target,childDepth] at childValue
    have eq := Option.some.inj childValue
    omega
  obtain ⟨active,finish,closure⟩ := closed
  obtain ⟨j,early,_,_,_,entry,_⟩ := active_has_activation run active
  have after : a ≤ j := activation_after_boundary run before entry
  rw [source] at parentValue
  have now : (node (r.stateAt j) p).depth = some parentDepth :=
    depth_persists run after parentValue
  have interior : (node (r.stateAt j) p).depth ≠ some h := by
    rw [now]
    exact fun equal => below.ne (Option.some.inj equal)
  have childStill := child_registration_persists run after registered
  obtain ⟨k,returned,u,completion,phase,_⟩ := interior_children_completed run early
    entry interior closure active ⟨source,childStill⟩
  rw [target] at completion phase
  exact ⟨k,returned,phase,u,completion⟩

/-- Root completion reduces over the full previously registered subtree
within the phase's depth, without assuming a global simultaneous response. -/
theorem root_completion_covers_known_tree
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {i : Node}
    (before : ∀ v, stamp (node (r.stateAt a) v) ≤ h)
    (closed : CompletedAt r root h b)
    (tree : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root i) :
    ∃ k ≤ b, CompletedAt r i h k := by
  induction tree with
  | refl => exact ⟨b,Nat.le_refl _,closed⟩
  | @tail p c _ link ih =>
    obtain ⟨j,beforeRoot,done⟩ := ih
    obtain ⟨k,earlier,childDone⟩ := a_known_child_completed run live (before p) done link
    exact ⟨k,earlier.le.trans beforeRoot,childDone⟩

/-- The only way to install a positive depth is to install its parent
in the same actual search reception. -/
theorem positive_depth_has_parent (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} {d : Nat}
    (depth : (node (r.stateAt k) i).depth = some (d+1)) :
    ∃ e, (node (r.stateAt k) i).parent = some e := by
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [initial] at depth
    by_cases here : i = root <;> simp [start,here] at depth
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => exact ih (by simpa [Path.stateAt,hit] using depth) |>.elim fun e eq =>
        ⟨e,by simpa [Path.stateAt,hit] using eq⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at depth ⊢
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step move) with unchanged | ⟨e,_,_,_,_,_,installed⟩
        · obtain ⟨e,parent⟩ := ih ((congrArg Prod.fst unchanged).symm.trans depth)
          exact ⟨e,(congrArg Prod.snd unchanged).trans parent⟩
        · exact ⟨e,installed⟩
      · rw [other_endpoint move here] at depth ⊢
        exact ih depth

/-- At a snapshot where all installed parents have been registered, every
discovered node within the phase radius belongs to the known root tree. -/
theorem recorded_in_known_tree (run : r.IsExecution (network G root))
    {a h : Nat} {i : Node} {d : Nat}
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (recorded : (node (r.stateAt a) i).depth = some d) (within : d ≤ h) :
    Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root i := by
  induction d generalizing i with
  | zero =>
    have witness := recorded_depth_has_walk run a i 0 recorded
    cases witness
    exact .refl
  | succ d ih =>
    obtain ⟨e,parent⟩ := positive_depth_has_parent run recorded
    obtain ⟨target,parentDepth,sourceDepth,childDepth⟩ := actual_parent_depth run a parent
    have same : parentDepth = d := Nat.succ.inj (Option.some.inj (childDepth.symm.trans recorded))
    subst parentDepth
    refine .tail (ih sourceDepth (Nat.le_of_succ_le within)) ?_
    exact ⟨e,d+1,rfl,target,reciprocal e (target ▸ parent),recorded,within⟩

/-- Starting with a registered snapshot that represents the current hop ball
and precedes activations, a root completion discovers the next hop ball.
The result is a one-phase step, parameterized by the boundary invariant. -/
theorem root_completion_discovers_next_ball (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (before : ∀ v, stamp (node (r.stateAt a) v) ≤ h)
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (known : ∀ i, i ∈ ball G root h → ∃ d, (node (r.stateAt a) i).depth = some d)
    (atFrontier : ∀ i, i ∈ frontier G root h → (node (r.stateAt a) i).depth = some h)
    (closed : CompletedAt r root h b)
    {i : Node} (reachable : i ∈ ball G root (h+1)) :
    ∃ g, (node (r.stateAt b) i).depth = some g := by
  rw [← advance_eq_ball] at reachable
  rcases reachable with old | ⟨e,front,eq⟩
  · obtain ⟨d,atStart⟩ := known i old
    exact ⟨d,depth_persists run span atStart⟩
  · subst i
    have record := atFrontier (G.source e) front
    have inTree := recorded_in_known_tree run reciprocal record (Nat.le_refl h)
    obtain ⟨k,earlier,active,t,completion⟩ :=
      root_completion_covers_known_tree run live before closed inTree
    obtain ⟨j,prior,_,_,_,entry,_⟩ := active_has_activation run active
    have after : a ≤ j := activation_after_boundary run (before (G.source e)) entry
    have still := depth_persists run after record
    obtain ⟨g,discovered⟩ := frontier_all_neighbors_discovered run live prior entry still completion active rfl
    exact ⟨g,depth_persists run earlier discovered⟩

/-- The installed initial state discharges all snapshot conditions for
phase zero. Its actual completion discovers every immediate neighbor. -/
theorem root_phase_zero_discovers_neighbors (run : r.IsExecution (network G root)) (live : NoStops r)
    {b : Nat} (closed : CompletedAt r root 0 b) {i : Node} (reachable : i ∈ ball G root 1) :
    ∃ g, (node (r.stateAt b) i).depth = some g := by
  have initial (v : Node) : node (r.stateAt 0) v = start root v := run.1 (.inl v)
  have rootDepth : (node (r.stateAt 0) root).depth = some 0 := by simp [initial,start]
  apply root_completion_discovers_next_ball run live (a := 0) (Nat.zero_le b) _ _ _ _ closed reachable
  · intro v
    simp [initial,start,stamp]
  · intro e parent
    simp [initial,start] at parent
  · intro v member
    rw [ball_zero] at member
    have eq : v = root := member
    subst v
    exact ⟨0,rootDepth⟩
  · intro v boundary
    have member : v ∈ ball G root 0 := ⟨0,Nat.le_refl _,boundary.1⟩
    rw [ball_zero] at member
    have eq : v = root := member
    subst v
    exact rootDepth

end DistributedAlgorithms.LayeredBFS
