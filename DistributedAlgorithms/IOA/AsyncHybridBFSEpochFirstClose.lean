import DistributedAlgorithms.IOA.AsyncHybridBFSEpochCloseSafety

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def initialDepths (root : Node) (i : Node) : Option Nat :=
  if i = root then some 0 else none

theorem initial_phase_boundary (run : r.IsExecution (network G root width)) :
    InBlock G root 0 (initialDepths root) (fun _ => none) r.start ∧
      (Integrated.network G root (blockAt width 0) (initialDepths root) (fun _ => none)).initial
        (blockConfig 0 r.start) := by
  have localInit (i : Node) : node r.start i = initial G root i := run.1 (.inl i)
  have linkInit (e : Edge) : transit r.start e = [] := run.1 (.inr e)
  have viewed (i : Node) : phaseView 0 (node r.start i) = initial G root i := by
    rw [localInit]
    rfl
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [localInit]; rfl
    · intro i; rw [localInit]; rfl
    · intro i; rw [localInit]; rfl
    · intro i; rw [localInit]; exact le_rfl
    · intro i older; rw [localInit] at older; exact (Nat.not_lt_zero _ older).elim
    · intro i; rw [viewed]; rfl
    · intro i; rw [viewed]; rfl
    · intro e p member; rw [linkInit] at member; exact (List.not_mem_nil member).elim
  · intro component
    cases component with
    | inl i =>
      change (phaseView 0 (node r.start i)).core =
        Integrated.makeInitial G (initialDepths root) (fun _ => none) i
      rw [viewed]
      rfl
    | inr e =>
      change (transit r.start e).filterMap _ = []
      rw [linkInit]
      rfl

private theorem root_initial_epoch_before_close (run : r.IsExecution (network G root width))
    {n : Nat} (noClose : ∀ k < n, ∀ t, r.events.get? k ≠ some (.internal root .close,t)) :
    (node (r.stateAt n) root).epoch = 0 := by
  induction n with
  | zero => exact (initial_phase_boundary run).1.rootEpoch
  | succ n ih =>
    have earlier := ih (fun k h => noClose k (h.trans (Nat.lt_succ_self n)))
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using earlier
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      by_cases same : (node t root).epoch = (node (r.stateAt n) root).epoch
      · exact same.trans earlier
      · have reported := (actual_root_epoch_change run hit same).2.2.1
        obtain ⟨k,before,s,closed,_⟩ := root_reported_has_close run n reported
        exact (noClose k (before.trans (Nat.lt_succ_self n)) s closed).elim

private theorem root_unfinished_before_close (run : r.IsExecution (network G root width))
    {n : Nat} (noClose : ∀ k < n, ∀ t, r.events.get? k ≠ some (.internal root .close,t)) :
    (node (r.stateAt n) root).finished = false := by
  cases done : (node (r.stateAt n) root).finished
  · rfl
  · obtain ⟨k,before,t,hit⟩ := finish_flag_has_root_event run n root done
    have rootStep : localStep G root width root (node (r.stateAt k) root) (.internal root .finish)
        (node t root) := actor_step (run.2 _ _ _ hit)
    obtain ⟨j,earlier,s,closed,_⟩ := root_reported_has_close run k rootStep.2.2.2.2.1
    exact (noClose j (earlier.trans before) s closed).elim

private theorem first_close_window (run : r.IsExecution (network G root width))
    {n : Nat} {t : Config Node Edge} (close : r.events.get? n = some (.internal root .close,t))
    (first : ∀ k < n, ∀ s, r.events.get? k ≠ some (.internal root .close,s)) :
    PhaseWindow r root 0 0 (n+1) := by
  have seen : (r.events.get? n).isSome := by simp [close]
  have atClose (k : Nat) (before : k ≤ n) :
      (node (r.stateAt k) root).epoch = 0 ∧ (node (r.stateAt k) root).finished = false := by
    have none : ∀ j < k, ∀ s, r.events.get? j ≠ some (.internal root .close,s) :=
      fun j h => first j (lt_of_lt_of_le h before)
    exact ⟨root_initial_epoch_before_close run none,root_unfinished_before_close run none⟩
  refine ⟨?_,?_⟩
  · intro k inside
    rw [Nat.zero_add]
    have before : k ≤ n := by omega
    rcases eq_or_lt_of_le before with rfl | earlier
    · exact seen
    · exact r.events.noHoles earlier seen
  · intro k before
    rw [Nat.zero_add]
    by_cases inside : k ≤ n
    · exact atClose k inside
    · have next : k = n+1 := by omega
      subst k
      rw [Path.poststate close]
      have rootStep : localStep G root width root (node (r.stateAt n) root) (.internal root .close)
          (node t root) := actor_step (run.2 _ _ _ close)
      obtain ⟨_,_,_,_,post⟩ := rootStep
      rw [post]
      exact atClose n le_rfl

omit [DecidableEq Edge] in
theorem initial_depths_exact :
    ∀ i d, initialDepths root i = some d ↔ d ≤ (blockAt width 0).base ∧ i ∈ frontier G root d := by
  intro i d
  have atZero : d ≤ (blockAt width 0).base ↔ d = 0 := by simp [blockAt]
  rw [atZero]
  constructor
  · intro stored
    by_cases here : i = root
    · subst i
      have zero : d = 0 := by simpa [initialDepths] using stored.symm
      subst d
      exact ⟨rfl,⟨HopWalk.zero,fun k before => (Nat.not_lt_zero k before).elim⟩⟩
    · simp [initialDepths,here] at stored
  · rintro ⟨rfl,walk,_⟩
    cases walk
    simp [initialDepths]

/-- The first real close already certifies physical labels, registered
parents and drained channels. It needs no external phase alignment
assumption beyond identifying the first close of the real execution. -/
theorem first_actual_close_snapshot (run : r.IsExecution (network G root width))
    (noStops : NoStops r) {n : Nat} {t : Config Node Edge}
    (close : r.events.get? n = some (.internal root .close,t))
    (first : ∀ k < n, ∀ s, r.events.get? k ≠ some (.internal root .close,s)) :
    let s := r.stateAt n
    (∀ i d, (node s i).core.search.work.distance = some d ↔ d ≤ width ∧ i ∈ frontier G root d) ∧
    Integrated.OldParentsCorrect G (fun i => (node s i).core.search.work.distance)
      (fun i => (node s i).core.search.work.parent) ∧
    (∀ e, (node s (G.source e)).core.children e = true ↔
      (node s (G.target e)).core.search.work.parent = some e) ∧
    (∀ e, transit s e = []) ∧ ∀ i, localDrained G i (node s i) := by
  have start := initial_phase_boundary run
  have window := first_close_window run close first
  have parents : Integrated.OldParentsCorrect G (initialDepths root) (fun _ => none) := by
    intro i d known
    by_cases here : i = root
    · simp [initialDepths,here] at known
    · simp [initialDepths,here] at known
  have result := actual_close_snapshot run noStops start.1 window start.2
    (initial_depths_exact (G := G) (root := root) (width := width)) parents (by simpa using close)
  simpa [blockAt,Block.limit] using result


end DistributedAlgorithms.HybridBFS.Epochs

