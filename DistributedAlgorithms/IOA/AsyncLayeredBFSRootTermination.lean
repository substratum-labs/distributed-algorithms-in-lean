import DistributedAlgorithms.IOA.AsyncLayeredBFSFairPhase

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def RootFinishesAt (r : Path (Config Node Edge) (Act Node Edge)) (root : Node) (b h : Nat) : Prop :=
  (node (r.stateAt b) root).mode = .active h ∧
    ∃ t, r.events.get? b = some (.internal root .complete,t) ∧
      (node t root).mode = .done

theorem root_completion_outcome (run : r.IsExecution (network G root)) {b h : Nat}
    (completed : CompletedAt r root h b) :
    RootFinishesAt r root b h ∨
      ((node (r.stateAt b) root).found = true ∧ (node (r.stateAt (b+1)) root).mode = .advance (h+1)) := by
  obtain ⟨active,t,hit⟩ := completed
  obtain ⟨_,_,_,j,tag,closed⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt b) root).mode = .active j at tag
  change closeLayer G root root j (node (r.stateAt b) root) (node t root) at closed
  have same : h = j := Mode.active.inj (active.symm.trans tag)
  subst j
  simp only [closeLayer,ite_true] at closed
  by_cases found : (node (r.stateAt b) root).found = true
  · right
    rw [ite_eq_left found] at closed
    rw [Path.poststate hit,closed]
    exact ⟨found,rfl⟩
  · left
    rw [ite_eq_right found] at closed
    exact ⟨active,t,hit,by rw [closed]; rfl⟩

variable [Countable Node] [Countable Edge] [Fintype Edge] [Finite Node]

/-- On a finite graph the root must actually finish. Otherwise each
successive phase completes with a positive flag and witnesses a different
nonempty minimum-hop layer, injecting the natural numbers into the nodes. -/
theorem root_eventually_finishes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h := by
  classical
  by_contra! never
  have every (h : Nat) : ∃ b, CompletedAt r root h b := by
    induction h with
    | zero =>
      obtain ⟨b,completed,_⟩ := first_phase_completes_with_exact_layer fair live
      exact ⟨b,completed⟩
    | succ h ih =>
      obtain ⟨b,completed⟩ := ih
      rcases root_completion_outcome fair.1 completed with finish | next
      · exact (never b h finish).elim
      · obtain ⟨j,_,completed⟩ := root_advance_eventually_completes fair live next.2
        exact ⟨j,completed⟩
  have each (h : Nat) : ∃ i, i ∈ frontier G root (h+1) := by
    obtain ⟨b,completed⟩ := every h
    rcases root_completion_outcome fair.1 completed with finish | next
    · exact (never b h finish).elim
    · exact (root_discovery_flag_exact fair.1 live completed).mp next.1
  choose vertex inLayer using each
  have injective : Function.Injective vertex := by
    intro a b eq
    have atA := inLayer a
    have atB := inLayer b
    rw [eq] at atA
    rcases lt_trichotomy a b with less | same | greater
    · exact (atB.2 (a+1) (Nat.succ_lt_succ less) atA.1).elim
    · exact same
    · exact (atA.2 (b+1) (Nat.succ_lt_succ greater) atB.1).elim
  exact (Finite.of_injective vertex injective).false

/-- A finite, stop-free weakly fair run reaches an actual certified root
finish, and its stored distances characterize all minimum-hop layers. -/
theorem fair_run_reaches_exact_root_finish
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h ∧
      ∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d := by
  obtain ⟨b,h,finish⟩ := root_eventually_finishes fair live
  refine ⟨b,h,finish,?_⟩
  obtain ⟨active,t,hit,done⟩ := finish
  exact root_finish_certifies_shortest_hops fair.1 live hit active done

end DistributedAlgorithms.LayeredBFS
