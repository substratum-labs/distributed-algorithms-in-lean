import DistributedAlgorithms.IOA.AsyncLayeredBFSRegistration

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def Reciprocal (G : Wiring Node Edge) (s : Config Node Edge) : Prop :=
  ∀ e, (node s (G.target e)).parent = some e → (node s (G.source e)).children e = true

theorem phase_entry_after (run : r.IsExecution (network G root))
    {i : Node} {h a j : Nat} (before : stamp (node (r.stateAt a) i) ≤ h)
    (entry : node (r.stateAt (j+1)) i = startLayer G i h (node (r.stateAt j) i)) : a ≤ j := by
  have entered : stamp (node (r.stateAt (j+1)) i) = h+1 := by
    rw [entry]
    unfold startLayer
    split <;> rfl
  by_contra! early
  have mono : stamp (node (r.stateAt (j+1)) i) ≤ stamp (node (r.stateAt a) i) :=
    actual_stamp_mono run i early
  rw [entered] at mono
  omega

/-- The actual same-phase reply at the discovering endpoint records every
new parent edge. Thus the root's global completion preserves reciprocal tree
registration, in addition to closing the next exact minimum-hop layer. -/
theorem root_completion_registers_parents (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (reciprocal : Reciprocal G (r.stateAt a))
    (oldExact : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (closed : CompletedAt r root h b) :
    Reciprocal G (r.stateAt b) := by
  intro e parent
  cases known : (node (r.stateAt a) (G.target e)).depth with
  | some d =>
    have oldParent := (known_parent_constant run span known).symm.trans parent
    exact child_registration_persists run span (reciprocal e oldParent)
  | none =>
    obtain ⟨j,_,tag,u,discovered,unseen,depth⟩ := parent_installation_event run parent
    have exactAtClose := root_completion_exact_next_layer run live span ready reciprocal oldExact closed
    obtain ⟨bound,correct⟩ := (exactAtClose (G.target e) (tag+1)).mp depth
    have next : tag = h := by
      by_contra notSame
      have earlier : tag+1 ≤ h := by omega
      have was := (oldExact (G.target e) (tag+1)).mpr ⟨earlier,correct⟩
      rw [known] at was
      contradiction
    subst tag
    obtain ⟨_,d,sourceDepth,targetDepth⟩ := actual_parent_depth run b parent
    have same : d = h := Nat.succ.inj (Option.some.inj (targetDepth.symm.trans depth))
    subst d
    obtain ⟨_,exactSource⟩ := (exactAtClose (G.source e) h).mp sourceDepth
    have oldSource := (oldExact (G.source e) h).mpr ⟨le_rfl,exactSource⟩
    have inTree := recorded_in_known_tree run reciprocal oldSource (Nat.le_refl h)
    have before := root_entry_has_no_later_phase run ready
    obtain ⟨k,beforeRoot,active,t,completion⟩ :=
      root_completion_covers_known_tree run live before closed inTree
    obtain ⟨p,entered,_,_,_,entry,_⟩ := active_has_activation run active
    have after : a ≤ p := phase_entry_after run (before (G.source e)) entry
    have frontier := depth_persists run after oldSource
    have eligible : searchEligible G (G.source e) (node (r.stateAt p) (G.source e)) e := by
      refine ⟨rfl,?_⟩
      intro omitted
      rw [← G.target_reverse e] at omitted
      obtain ⟨_,g,shallower,sourceValue⟩ := actual_parent_depth run p omitted
      rw [G.source_reverse] at shallower
      rw [G.target_reverse,frontier] at sourceValue
      have atEnd := depth_persists run (entered.le.trans beforeRoot) shallower
      have smaller : h = g+1 := Option.some.inj sourceValue
      have same := Option.some.inj (atEnd.symm.trans depth)
      omega
    have registered := frontier_registers_discovery run live entered entry frontier completion
      active eligible discovered unseen
    exact child_registration_persists run beforeRoot registered

/-- Exactness and reciprocal registration hold together at a phase boundary. -/
theorem root_completion_preserves_layer_invariant
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (older : ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a))
    (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) ∧ Reciprocal G (r.stateAt b) :=
  ⟨root_completion_exact_next_layer run live span ready older.2 older.1 closed,
    root_completion_registers_parents run live span ready older.2 older.1 closed⟩

/-- An interval before the next phase activation preserves registration
when the exact depth set is already valid at its start. -/
theorem layer_invariant_carries_to_advance (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b)
    (older : ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a))
    (ready : (node (r.stateAt b) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt b) h ∧ Reciprocal G (r.stateAt b) := by
  have exactAtEnd := exact_layer_carries_to_advance run span older.1 ready
  refine ⟨exactAtEnd,?_⟩
  intro e parent
  obtain ⟨_,g,_,depth⟩ := actual_parent_depth run b parent
  have known := (older.1 (G.target e) (g+1)).mpr ((exactAtEnd (G.target e) (g+1)).mp depth)
  have oldParent := (known_parent_constant run span known).symm.trans parent
  exact child_registration_persists run span (older.2 e oldParent)

theorem initial_layer_invariant (run : r.IsExecution (network G root)) :
    ExactThrough (G := G) (root := root) (r.stateAt 0) 0 ∧ Reciprocal G (r.stateAt 0) := by
  refine ⟨initial_exact_zero run,?_⟩
  intro e parent
  have init : node (r.stateAt 0) (G.target e) = start root (G.target e) := run.1 (.inl (G.target e))
  simp [init,start] at parent

end DistributedAlgorithms.LayeredBFS
