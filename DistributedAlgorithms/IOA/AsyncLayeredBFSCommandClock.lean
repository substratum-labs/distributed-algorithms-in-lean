import DistributedAlgorithms.IOA.AsyncLayeredBFSLocalClock
import DistributedAlgorithms.IOA.AsyncLayeredBFSWaitProgress

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

def clockCommandTask (G : Wiring Node Edge) (root i : Node) (cmd : Command) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inl cmd)⟩

private theorem clock_command_member (i : Node) (cmd : Command) (a : Act Node Edge) :
    (tasks G root).member (clockCommandTask G root i cmd) a ↔ a = .internal i cmd := by
  change taskOf G i a = some (.inr (.inl cmd)) ↔ _
  cases a with
  | invoke _ x => exact x.elim
  | send e m => by_cases here : G.source e = i <;> simp [taskOf,here]
  | respond j x => by_cases here : j = i <;> simp [taskOf,here]
  | internal j c => by_cases here : j = i <;> simp [taskOf,here]
  | stop | receive => simp [taskOf]

/-- A ready root starts its next phase within the local begin-task deadline. -/
theorem root_begins_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {a h : Nat} {ell : Duration} (cap : bound (clockCommandTask G root root .begin) = some ell)
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.internal root .begin,t) ∧
      (node (r.stateAt j) root).mode = .advance h ∧ time (j+1) ≤ time a+ell.val := by
  obtain ⟨j,later,⟨label,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (root_begin_enabled ready (actual_running run live a root))
  have noBegin {k : Nat} (lo : a ≤ k) (hi : k < j) (u : Config Node Edge) :
      r.events.get? k ≠ some (.internal root .begin,u) := by
    intro event
    exact first k lo hi ⟨_,u,event,Or.inl ((clock_command_member root .begin _).mpr rfl)⟩
  have still := advance_persists_until_begin run later ready (fun k lo hi u => noBegin lo hi u)
  have actual : label = .internal root .begin := by
    rcases closed with occurred | disabled
    · exact (clock_command_member root .begin label).mp occurred
    · by_contra other
      have atPost : (node (r.stateAt (j+1)) root).mode = .advance h := by
        apply advance_persists_until_begin run (later.trans (Nat.le_succ j)) ready
        intro k lo hi u occurrence
        by_cases eq : k = j
        · subst k
          exact other (congrArg Prod.fst (Option.some.inj (hit.symm.trans occurrence)))
        · exact noBegin lo (by omega) u occurrence
      have enabled := root_begin_enabled (G := G) atPost (actual_running run live (j+1) root)
      rw [Path.poststate hit] at enabled
      exact disabled enabled
  exact ⟨j,later,t,actual ▸ hit,still,due⟩

/-- After all local waits clear, the actual completion occurs within its
local command-task deadline. The proof preserves the matching active tag. -/
theorem active_completes_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (i : Node)
    {a h : Nat} {ell : Duration} (cap : bound (clockCommandTask G root i .complete) = some ell)
    (active : (node (r.stateAt a) i).mode = .active h) (ready : localDone G i (node (r.stateAt a) i)) :
    ∃ j ≥ a, CompletedAt r i h j ∧ time (j+1) ≤ time a+ell.val := by
  obtain ⟨j,later,⟨label,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (complete_enabled run live active ready)
  have noClose {k : Nat} (lo : a ≤ k) (hi : k < j) : ¬ CompletedAt r i h k := by
    rintro ⟨_,u,event⟩
    exact first k lo hi ⟨_,u,event,Or.inl ((clock_command_member i .complete _).mpr rfl)⟩
  have still := active_stays_until_completion run later active (fun k lo hi => noClose lo hi)
  have actual : label = .internal i .complete := by
    rcases closed with occurred | disabled
    · exact (clock_command_member i .complete label).mp occurred
    · by_contra other
      have preserved := active_stays_until_completion run (later.trans (Nat.le_succ j)) active (by
        intro k lo hi completed
        by_cases eq : k = j
        · subst k
          obtain ⟨_,u,occurs⟩ := completed
          exact other (congrArg Prod.fst (Option.some.inj (hit.symm.trans occurs)))
        · exact noClose lo (by omega) completed)
      have readyPost : localDone G i (node (r.stateAt (j+1)) i) := fun e owns =>
        ⟨preserved.2 .search e (ready e owns).1,preserved.2 .child e (ready e owns).2⟩
      have enabled := complete_enabled run live preserved.1 readyPost
      rw [Path.poststate hit] at enabled
      exact disabled enabled
  exact ⟨j,later,⟨still.1,t,actual ▸ hit⟩,due⟩

end DistributedAlgorithms.LayeredBFS
