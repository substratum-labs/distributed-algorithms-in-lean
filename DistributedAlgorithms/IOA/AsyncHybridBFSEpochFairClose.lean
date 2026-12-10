import DistributedAlgorithms.IOA.AsyncHybridBFSEpochEnabled

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def RootOpen (root : Node) (epoch : Nat) (s : Config Node Edge) : Prop :=
  (node s root).epoch = epoch ∧ (node s root).finished = false ∧ (node s root).core.reported = false

theorem root_open_before_close {first k : Nat}
    (run : r.IsExecution (network G root width))
    (fresh : RootOpen root epoch (r.stateAt first))
    (noClose : ∀ j < k, ∀ t, r.events.get? (first+j) ≠ some (.internal root .close,t)) :
    RootOpen root epoch (r.stateAt (first+k)) := by
  induction k with
  | zero => exact fresh
  | succ k ih =>
    have prior := ih (fun j earlier => noClose j (earlier.trans (Nat.lt_succ_self k)))
    cases hit : r.events.get? (first+k) with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      have post : r.stateAt (first+(k+1)) = t := Path.poststate hit
      rw [post]
      have step := run.2 _ _ _ hit
      by_cases here : actor G a = root
      · have localStep := actor_step step
        rw [here] at localStep
        have epochSame : (node t root).epoch = epoch := by
          rcases local_epoch_change localStep with stays | ⟨_,_,_,closed,_⟩ | ⟨_,_,_,_,notRoot,_⟩
          · exact stays.trans prior.1
          · rw [prior.2.2] at closed
            contradiction
          · exact (notRoot rfl).elim
        have unfinished : (node t root).finished = false := by
          rcases local_finish_change localStep with stays | ⟨_,rootFinish | ⟨_,_,_,_,notRoot,_,_⟩⟩
          · exact stays.trans prior.2.1
          · have closed := rootFinish.2.2.1
            rw [prior.2.2] at closed
            contradiction
          · exact (notRoot rfl).elim
        have unreported : (node t root).core.reported = false := by
          cases latch : (node t root).core.reported
          · rfl
          · have cause := (root_close_origin localStep latch).2
            rcases cause with reportedEarlier | closed
            · rw [prior.2.2] at reportedEarlier
              contradiction
            · exact (noClose k (Nat.lt_succ_self k) t (closed ▸ hit)).elim
        exact ⟨epochSame,unfinished,unreported⟩
      · unfold RootOpen
        rw [other_endpoint step here]
        exact prior

omit [DecidableEq Node] [DecidableEq Edge] in
private def unclosedPath (r : Path (Config Node Edge) (Act Node Edge)) (epoch first : Nat)
    (maps : ∀ k a t, r.events.get? (first+k) = some (a,t) → ∃ label, blockAction a = some label) :
    Path (Integrated.Config Node Edge) (Integrated.Act Node Edge) where
  start := blockConfig epoch (r.stateAt first)
  events :=
    { get? := fun k => (r.events.get? (first+k)).bind (phaseEvent epoch)
      noHoles := by
        intro i j earlier present
        have physical : (r.events.get? (first+j)).isSome := by
          cases q : r.events.get? (first+j) <;> simp_all
        have existsEarlier := r.events.noHoles (Nat.add_lt_add_left earlier first) physical
        obtain ⟨⟨a,t⟩,hit⟩ := Option.isSome_iff_exists.mp existsEarlier
        obtain ⟨label,mapped⟩ := maps i a t hit
        simp [hit,phaseEvent,mapped] }

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem unclosed_path_states {first : Nat}
    (maps : ∀ k a t, r.events.get? (first+k) = some (a,t) → ∃ label, blockAction a = some label)
    (k : Nat) :
    (unclosedPath r epoch first maps).stateAt k = blockConfig epoch (r.stateAt (first+k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hit : r.events.get? (first+k) with
    | none =>
      have absent : (unclosedPath r epoch first maps).events.get? k = none := by
        simp [unclosedPath,hit]
      simpa [Path.stateAt,absent,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      obtain ⟨label,mapped⟩ := maps k a t hit
      have projected : (unclosedPath r epoch first maps).events.get? k = some (label,blockConfig epoch t) := by
        simp [unclosedPath,hit,phaseEvent,mapped]
      have post : r.stateAt (first+(k+1)) = t := Path.poststate hit
      rw [post,Path.poststate projected]

variable [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge]

/-- A fresh physically initialized epoch in a stop-free weakly fair
execution must eventually close. A hypothetical never-closed suffix
projects to a complete block execution whose finite activity forces a
stationary configuration. Fairness and the enabledness reflection then
force the report latch, which contradicts the hypothesis. -/
theorem fair_actual_epoch_closes {first : Nat}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base) :
    ∃ n ≥ first, ∃ t, r.events.get? n = some (.internal root .close,t) := by
  classical
  by_contra! never
  have firstLocal : Integrated.node (blockConfig epoch (r.stateAt first)) root =
      Integrated.makeInitial G old parents root := init (.inl root)
  have fresh : RootOpen root epoch (r.stateAt first) := by
    refine ⟨start.rootEpoch,start.unfinished root,?_⟩
    change (phaseView epoch (node (r.stateAt first) root)).core = _ at firstLocal
    rw [phase_view_current start.rootEpoch] at firstLocal
    rw [firstLocal]
    rfl
  have stays (k : Nat) := root_open_before_close fair.1 fresh
    (k := k) (fun j _ t => never (first+j) (Nat.le_add_right _ _) t)
  have window {k : Nat} (present : (r.events.get? (first+k)).isSome) :
      PhaseWindow r root epoch first (k+1) := by
    refine ⟨?_,fun j _ => ⟨(stays j).1,(stays j).2.1⟩⟩
    intro j bound
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ bound) with rfl | strict
    · exact present
    · exact r.events.noHoles (Nat.add_lt_add_left strict first) present
  have maps (k : Nat) (a : Act Node Edge) (t : Config Node Edge)
      (hit : r.events.get? (first+k) = some (a,t)) :
      ∃ label, blockAction a = some label := by
    have present : (r.events.get? (first+k)).isSome := by simp [hit]
    exact actual_phase_action_maps fair.1 noStops start (window present) (Nat.lt_succ_self _) hit
  have validAt (k : Nat) : InBlock G root epoch old parents (r.stateAt (first+k)) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      cases hit : r.events.get? (first+k) with
      | none => simpa [Path.stateAt,hit] using ih
      | some event =>
        have present : (r.events.get? (first+k)).isSome := by simp [hit]
        exact actual_phase_interval fair.1 noStops start (window present) (k+1) le_rfl
  let path := unclosedPath r epoch first maps
  have matching (k : Nat) {label : Integrated.Act Node Edge} {s : Integrated.Config Node Edge}
      (hit : path.events.get? k = some (label,s)) :
      ∃ a t, r.events.get? (first+k) = some (a,t) ∧
        blockAction a = some label ∧ blockConfig epoch t = s := by
    change (r.events.get? (first+k)).bind (phaseEvent epoch) = _ at hit
    cases actual : r.events.get? (first+k) with
    | none => simp [actual] at hit
    | some event =>
      obtain ⟨a,t⟩ := event
      obtain ⟨l,mapped⟩ := maps k a t actual
      simp [actual,phaseEvent,mapped] at hit
      exact ⟨a,t,rfl,mapped.trans (congrArg some hit.1),hit.2⟩
  have legal : path.IsExecution (Integrated.network G root (blockAt width epoch) old parents) := by
    refine ⟨init,?_⟩
    intro k label s hit
    obtain ⟨a,t,actual,mapped,post⟩ := matching k hit
    rw [← post,unclosed_path_states maps k]
    exact phase_network_projects (validAt k) (fair.1.2 _ _ _ actual) mapped
  have nonstop : Integrated.NoStops path := by
    intro k j s hit
    obtain ⟨a,_,_,mapped,_⟩ := matching k hit
    cases a with
    | invoke _ x => exact x.elim
    | stop | respond => contradiction
    | internal _ cmd => cases cmd <;> simp [blockAction] at mapped
    | send e p | receive e p =>
      obtain ⟨tag,payload⟩ := p
      cases payload <;> simp [blockAction,blockFrame] at mapped
  obtain ⟨cut,cutEmpty⟩ := Integrated.actual_controller_exhausts legal nonstop oldWithin
  have emptyActual : r.events.get? (first+cut) = none := by
    cases physical : r.events.get? (first+cut) with
    | none => rfl
    | some event =>
      obtain ⟨a,t⟩ := event
      obtain ⟨label,mapped⟩ := maps cut a t physical
      have empty := cutEmpty cut le_rfl
      change (r.events.get? (first+cut)).bind (phaseEvent epoch) = none at empty
      simp [physical,phaseEvent,mapped] at empty
  have stationary (n : Nat) (after : first+cut ≤ n) : r.stateAt n = r.stateAt (first+cut) := by
    induction n, after using Nat.le_induction with
    | base => rfl
    | succ n after ih =>
      simpa [Path.stateAt,r.events.none_of_le emptyActual after] using ih
  have disabled : ∀ c, ¬ (tasks G root width).Enabled c (r.stateAt (first+cut)) := by
    intro c ready
    rcases fair.2 c with occurs | off
    · obtain ⟨n,after,a,t,hit,_⟩ := occurs (first+cut)
      rw [r.events.none_of_le emptyActual after] at hit
      contradiction
    · obtain ⟨n,after,notEnabled⟩ := off (first+cut)
      exact notEnabled ((stationary n after).symm ▸ ready)
  have none := physical_disabled_projects (validAt cut) disabled
  have report := Integrated.report_latched_at_disabled legal nonstop cut
    (by rw [unclosed_path_states maps cut]; exact none)
  rw [unclosed_path_states maps cut] at report
  change (phaseView epoch (node (r.stateAt (first+cut)) root)).core.reported = true at report
  rw [phase_view_current (stays cut).1,(stays cut).2.2] at report
  contradiction


end DistributedAlgorithms.HybridBFS.Epochs

