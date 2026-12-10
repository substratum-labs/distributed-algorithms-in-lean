import DistributedAlgorithms.IOA.AsyncHybridBFSEpochNetworkInvariant

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

private theorem within_phase_mapped {s t : Config Node Edge} {a : Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (step : (network G root width).step s a t)
    (notStop : ∀ j, a ≠ .stop j)
    (rootStays : (node t root).epoch = epoch) (rootUnfinished : (node t root).finished = false) :
    ∃ label, blockAction a = some label := by
  have move := actor_step step
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop j => exact (notStop j rfl).elim
  | respond j result =>
    have finished : (node s j).finished = true := move.2.2.1
    rw [valid.unfinished] at finished
    contradiction
  | internal j c =>
    cases c with
    | block c => exact ⟨.internal j c,rfl⟩
    | close => exact ⟨.respond j (),rfl⟩
    | advance =>
      change localStep G root width j (node s j) (.internal j .advance) (node t j) at move
      obtain ⟨_,rfl,_,_,_,_,_,post⟩ := move
      rw [post] at rootStays
      change (node s j).epoch+1 = epoch at rootStays
      rw [valid.rootEpoch] at rootStays
      omega
    | finish =>
      change localStep G root width j (node s j) (.internal j .finish) (node t j) at move
      obtain ⟨_,rfl,_,_,_,_,_,post⟩ := move
      rw [post] at rootUnfinished
      contradiction
  | send e p =>
    obtain ⟨tag,body⟩ := p
    cases body with
    | work job => exact ⟨.send e (.work job),rfl⟩
    | ack bit => exact ⟨.send e .acknowledgment,rfl⟩
    | finish =>
      have done : (node s (G.source e)).finished = true := move.2.2.2.1
      rw [valid.unfinished] at done
      contradiction
  | receive e p =>
    have ordinary := (block_receive_current valid step).2
    obtain ⟨tag,body⟩ := p
    cases body with
    | work job => exact ⟨.receive e (.work job),rfl⟩
    | ack bit => exact ⟨.receive e .acknowledgment,rfl⟩
    | finish => exact (ordinary rfl).elim

/-- An actual finite window during which the root stays in the same round
and does not begin finishing. Offsets count physical events. -/
structure PhaseWindow (r : Path (Config Node Edge) (Act Node Edge))
    (root : Node) (epoch first length : Nat) : Prop where
  present : ∀ k < length, (r.events.get? (first+k)).isSome
  active : ∀ k ≤ length, (node (r.stateAt (first+k)) root).epoch = epoch ∧
    (node (r.stateAt (first+k)) root).finished = false

theorem actual_phase_interval {first length : Nat} (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length) :
    ∀ k ≤ length, InBlock G root epoch old parents (r.stateAt (first+k)) := by
  intro k inside
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have before := ih (Nat.le_of_succ_le inside)
    cases event : r.events.get? (first+k) with
    | none => have existsEvent := window.present k inside; simp [event] at existsEvent
    | some a =>
      obtain ⟨a,t⟩ := a
      have post : r.stateAt (first+(k+1)) = t := Path.poststate event
      have step := run.2 _ _ _ event
      have current := window.active (k+1) inside
      rw [post] at current ⊢
      obtain ⟨label,mapped⟩ := within_phase_mapped before step
        (fun j same => noStops _ j _ (same ▸ event)) current.1 current.2
      exact in_block_preserved before step mapped

theorem actual_phase_action_maps {first length : Nat} (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    {k : Nat} (before : k < length) {a : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? (first+k) = some (a,t)) :
    ∃ label, blockAction a = some label := by
  have valid := actual_phase_interval run noStops start window k before.le
  have post : r.stateAt (first+(k+1)) = t := Path.poststate hit
  have current := window.active (k+1) (Nat.succ_le_of_lt before)
  rw [post] at current
  exact within_phase_mapped valid (run.2 _ _ _ hit) (fun j same => noStops _ j _ (same ▸ hit))
    current.1 current.2

omit [DecidableEq Node] [DecidableEq Edge] in
def phaseEvent (epoch : Nat) (event : Act Node Edge × Config Node Edge) :
    Option (Integrated.Act Node Edge × Integrated.Config Node Edge) :=
  (blockAction event.1).map (fun label => (label,blockConfig epoch event.2))

omit [DecidableEq Node] [DecidableEq Edge] in
def phasePath (r : Path (Config Node Edge) (Act Node Edge)) (epoch first length : Nat)
    (present : ∀ k < length, ∃ event label, r.events.get? (first+k) = some event ∧
      blockAction event.1 = some label) :
    Path (Integrated.Config Node Edge) (Integrated.Act Node Edge) where
  start := blockConfig epoch (r.stateAt first)
  events :=
    { get? := fun k => if k < length then (r.events.get? (first+k)).bind (phaseEvent epoch) else none
      noHoles := by
        intro i j before found
        have jBound : j < length := by
          by_contra outside
          simp [outside] at found
        have iBound := before.trans jBound
        obtain ⟨event,label,actual,mapped⟩ := present i iBound
        simp [iBound,actual,phaseEvent,mapped] }

omit [DecidableEq Node] [DecidableEq Edge] in
theorem phase_path_state {first length : Nat}
    (present : ∀ k < length, ∃ event label, r.events.get? (first+k) = some event ∧
      blockAction event.1 = some label) (k : Nat) (inside : k ≤ length) :
    (phasePath r epoch first length present).stateAt k = blockConfig epoch (r.stateAt (first+k)) := by
  cases k with
  | zero => rfl
  | succ k =>
    have active : k < length := inside
    obtain ⟨⟨a,t⟩,label,hit,mapped⟩ := present k active
    have physical : r.stateAt (first+(k+1)) = t := Path.poststate hit
    rw [physical]
    have projected : (phasePath r epoch first length present).events.get? k =
        some (label,blockConfig epoch t) := by simp [phasePath,active,hit,phaseEvent,mapped]
    exact Path.poststate projected

/-- The path preserves actual event indices relative to the phase boundary;
every event has precisely the erased label and projected poststate. -/
theorem actual_phase_execution {first length : Nat} (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first))) :
    ∃ path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge),
      path.IsExecution (Integrated.network G root (blockAt width epoch) old parents) ∧
      Integrated.NoStops path ∧
      (∀ k ≤ length, path.stateAt k = blockConfig epoch (r.stateAt (first+k))) ∧
      (∀ k, path.events.get? k = if k < length then
        (r.events.get? (first+k)).bind (phaseEvent epoch) else none) := by
  have present (k : Nat) (before : k < length) :
      ∃ event label, r.events.get? (first+k) = some event ∧ blockAction event.1 = some label := by
    obtain ⟨event,hit⟩ := Option.isSome_iff_exists.mp (window.present k before)
    obtain ⟨a,t⟩ := event
    obtain ⟨label,mapped⟩ := actual_phase_action_maps run noStops start window before hit
    exact ⟨(a,t),label,hit,mapped⟩
  let path := phasePath r epoch first length present
  have matching (k : Nat) {label : Integrated.Act Node Edge} {s : Integrated.Config Node Edge}
      (hit : path.events.get? k = some (label,s)) :
      k < length ∧ ∃ a t, r.events.get? (first+k) = some (a,t) ∧
        blockAction a = some label ∧ blockConfig epoch t = s := by
    change (if k < length then (r.events.get? (first+k)).bind (phaseEvent epoch) else none) =
      some (label,s) at hit
    by_cases before : k < length
    · obtain ⟨⟨a,t⟩,actualLabel,physical,mapped⟩ := present k before
      simp [before,physical,phaseEvent,mapped] at hit
      exact ⟨before,a,t,physical,mapped.trans (congrArg some hit.1),hit.2⟩
    · simp [before] at hit
  refine ⟨path,⟨init,?_⟩,?_,phase_path_state present,fun _ => rfl⟩
  · intro k label s hit
    obtain ⟨before,a,t,actual,mapped,post⟩ := matching k hit
    rw [← post,phase_path_state present k before.le]
    exact phase_network_projects (actual_phase_interval run noStops start window k before.le)
      (run.2 _ _ _ actual) mapped
  · intro k j s hit
    obtain ⟨_,a,_,_,mapped,_⟩ := matching k hit
    cases a with
    | invoke _ x => exact x.elim
    | stop | respond => contradiction
    | internal _ cmd => cases cmd <;> simp [blockAction] at mapped
    | send e p | receive e p =>
      obtain ⟨tag,payload⟩ := p
      cases payload <;> simp [blockAction,blockFrame] at mapped


end DistributedAlgorithms.HybridBFS.Epochs

