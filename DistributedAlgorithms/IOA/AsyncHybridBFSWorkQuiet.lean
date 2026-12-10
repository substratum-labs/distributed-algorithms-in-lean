import DistributedAlgorithms.IOA.AsyncHybridBFSWorkBudget

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {b : Block} {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def WorkDrained (G : Wiring Node Edge) (s : Config Node Edge) : Prop :=
  ∀ e, (node s (G.source e)).search.pending e = [] ∧ transit s e = []

private theorem send_enabled {s : Config Node Edge} (e : Edge)
    (ready : (node s (G.source e)).stopped = false)
    (pending : (node s (G.source e)).search.pending e ≠ []) :
    (tasks G b old parents).Enabled ⟨.inl (G.source e), ⟨e,rfl⟩⟩ s := by
  cases head : (node s (G.source e)).search.pending e with
  | nil => exact (pending head).elim
  | cons m tail =>
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G b old parents))
      (PointToPoint.localTasks (endpoints G b old parents) (processTasks G b old parents))
      s (.inl (G.source e)) ⟨e,rfl⟩).2
    let before := node s (G.source e)
    let nextSearch : Local Edge :=
      {before.search with pending := Function.update before.search.pending e tail}
    let next : WorkState Edge := {before with search := nextSearch}
    exact ⟨.send e m,next,rfl,rfl,ready,tail,head,rfl⟩

private theorem link_enabled {s : Config Node Edge} (e : Edge) (waiting : transit s e ≠ []) :
    (tasks G b old parents).Enabled ⟨.inr e,()⟩ s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G b old parents))
    (PointToPoint.localTasks (endpoints G b old parents) (processTasks G b old parents))
    s (.inr e) ()).2
  exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
    (PointToPoint.Action.receive e) (fun m => by simp [PointToPoint.port]) (transit s e)).2 waiting

variable [Fintype Edge]

/-- A fair stop-free block has a finite settled boundary with no work
at either end of a port or in transit on any physical channel. -/
theorem fair_work_drains (fair : r.IsFairExecution (tasks G b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, WorkDrained G (r.stateAt cut) ∧ ∀ k ≥ cut, r.events.get? k = none := by
  obtain ⟨cut,done⟩ := work_eventually_stops_moving fair.1 live oldWithin
  have constant (k : Nat) (later : cut ≤ k) : r.stateAt k = r.stateAt cut := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  have disabled (c : (tasks G b old parents).Task) :
      ¬ (tasks G b old parents).Enabled c (r.stateAt cut) := by
    intro enabled
    rcases fair.2 c with progress | off
    · obtain ⟨j,later,a,t,hit,_⟩ := progress cut
      rw [done j later] at hit
      contradiction
    · obtain ⟨j,later,disabled⟩ := off cut
      exact disabled ((constant j later).symm ▸ enabled)
  refine ⟨cut,?_ ,done⟩
  intro e
  exact ⟨Classical.byContradiction (fun pending =>
    disabled _ (send_enabled e (nodes_running fair.1 live cut _) pending)),
    Classical.byContradiction (fun wire => disabled _ (link_enabled e wire))⟩

end DistributedAlgorithms.HybridBFS
