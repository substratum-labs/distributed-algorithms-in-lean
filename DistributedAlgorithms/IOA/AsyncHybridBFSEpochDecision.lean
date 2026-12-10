import DistributedAlgorithms.IOA.AsyncHybridBFSEpochDiscovery

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (ball frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem initial_discovery_empty (run : r.IsExecution (network G root width)) :
    blockDiscovery 0 r.start = Integrated.Discovery.empty := by
  apply discovery_ext
  · funext i
    have initialAt : node r.start i = initial G root i := run.1 (.inl i)
    change (phaseView 0 (node r.start i)).found = false
    rw [initialAt]
    rfl
  · funext e
    have empty : transit r.start e = [] := run.1 (.inr e)
    change (transit r.start e).filterMap acknowledgmentBit = []
    rw [empty]
    rfl

theorem actual_advance_discovery_empty (run : r.IsExecution (network G root width))
    {n : Nat} {t : Config Node Edge}
    (advance : r.events.get? n = some (.internal root .advance,t))
    (empty : ∀ e, transit (r.stateAt n) e = []) :
    blockDiscovery ((node (r.stateAt n) root).epoch+1) t = Integrated.Discovery.empty := by
  let s := r.stateAt n
  let epoch := (node s root).epoch+1
  have step := run.2 _ _ _ advance
  have localRoot : localStep G root width root (node s root) (.internal root .advance) (node t root) :=
    actor_step step
  apply discovery_ext
  · funext i
    change (phaseView epoch (node t i)).found = false
    by_cases here : root = i
    · subst i
      have post : node t root = reset epoch (node s root) := localRoot.2.2.2.2.2.2.2
      have same : (reset epoch (node s root)).epoch = epoch := rfl
      rw [post,phase_view_current same]
      rfl
    · change actor G (.internal root .advance : Act Node Edge) ≠ i at here
      rw [other_endpoint step here]
      have older : (node s i).epoch < epoch := Nat.lt_succ_of_le (epoch_bounded_by_root run n i)
      change (phaseView epoch (node s i)).found = false
      simp [phaseView,older,reset]
  · funext e
    have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
        (transit s e) (.internal root .advance) (transit t e) := step.2 (.inr e)
    have stays : transit t e = transit s e := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
    change (transit t e).filterMap acknowledgmentBit = []
    rw [stays,empty]
    rfl

theorem actual_phase_discovery {first length : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (initialBits : blockDiscovery epoch (r.stateAt first) = Integrated.Discovery.empty) :
    ∃ path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge),
      path.IsExecution (Integrated.network G root (blockAt width epoch) old parents) ∧
      Integrated.NoStops path ∧
      (∀ k ≤ length, path.stateAt k = blockConfig epoch (r.stateAt (first+k))) ∧
      (∀ k, path.events.get? k = if k < length then
        (r.events.get? (first+k)).bind (phaseEvent epoch) else none) ∧
      (∀ k ≤ length, Integrated.discoveryAt G path k =
        blockDiscovery epoch (r.stateAt (first+k))) := by
  obtain ⟨path,legal,nonstop,states,events⟩ := actual_phase_execution run noStops start window init
  refine ⟨path,legal,nonstop,states,events,?_⟩
  intro k inside
  induction k with
  | zero => simpa [Integrated.discoveryAt] using initialBits.symm
  | succ k ih =>
    obtain ⟨⟨a,t⟩,actual⟩ := Option.isSome_iff_exists.mp (window.present k inside)
    obtain ⟨label,mapped⟩ := actual_phase_action_maps run noStops start window inside actual
    have event : path.events.get? k = some (label,blockConfig epoch t) := by
      rw [events]
      simp [show k < length from inside,actual,phaseEvent,mapped]
    have post : r.stateAt (first+(k+1)) = t := Path.poststate actual
    have credit := Integrated.actual_credits legal nonstop k
    rw [states k (Nat.le_of_succ_le inside)] at credit
    have effect := phase_discovery_step (actual_phase_interval run noStops start window k (Nat.le_of_succ_le inside))
      credit (run.2 _ _ _ actual) mapped
    rw [post,Integrated.discoveryAt,event]
    change (Integrated.discoveryAt G path k).advance G (path.stateAt k) (blockConfig epoch t) label =
      blockDiscovery epoch t
    rw [ih (Nat.le_of_succ_le inside),states k (Nat.le_of_succ_le inside)]
    exact effect.symm

/-- The real root's decision bit at close has the exact new-layer
semantics of the single-block discovery annotation. -/
theorem actual_close_flag_iff_growth {first k : Nat} {t : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (initialBits : blockDiscovery epoch (r.stateAt first) = Integrated.Discovery.empty)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (close : r.events.get? (first+k) = some (.internal root .close,t)) :
    (node t root).found = true ↔ ∃ i d,
      (blockAt width epoch).base < d ∧ d ≤ (blockAt width epoch).limit ∧ i ∈ frontier G root d := by
  obtain ⟨path,legal,nonstop,_,events,discovery⟩ :=
    actual_phase_discovery run noStops start window init initialBits
  have report : path.events.get? k = some (.respond root (),blockConfig epoch t) := by
    rw [events]
    simp [close,phaseEvent,blockAction]
  have sound := Integrated.root_flag_iff_next_layer legal nonstop oldExact oldParents report
  rw [discovery k (Nat.le_succ _)] at sound
  have sameEpoch := (window.active k (Nat.le_succ _)).1
  have post := (close_local_update (run.2 _ _ _ close)).2
  rw [post]
  simpa [blockDiscovery,phase_view_current sameEpoch] using sound

/-- A physical close followed by the root's actual finish certifies
coverage of the entire reachable component when the width is positive. -/
theorem actual_close_then_finish_covers {first k : Nat} {closed finished : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (initialBits : blockDiscovery epoch (r.stateAt first) = Integrated.Discovery.empty)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents) (positive : 0 < width)
    (close : r.events.get? (first+k) = some (.internal root .close,closed))
    (finish : r.events.get? (first+(k+1)) = some (.internal root .finish,finished)) :
    ∀ i d, HopWalk G root i d → i ∈ ball G root (blockAt width epoch).base := by
  have physical : localStep G root width root (node (r.stateAt (first+(k+1))) root)
      (.internal root .finish) (node finished root) := actor_step (run.2 _ _ _ finish)
  have after : r.stateAt (first+(k+1)) = closed := Path.poststate close
  have noGrowth : (node closed root).found = false := after ▸ physical.2.2.2.2.2.1
  have iff := actual_close_flag_iff_growth run noStops start window init initialBits oldExact oldParents close
  apply HybridBFS.no_growth_covers_component (b := blockAt width epoch) positive
  intro i d beyond inside layer
  have yes := iff.mpr ⟨i,d,beyond,inside,layer⟩
  rw [noGrowth] at yes
  contradiction


end DistributedAlgorithms.HybridBFS.Epochs

