import DistributedAlgorithms.IOA.AsyncHybridBFSEpochFirstClose

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

structure ClosedCut (G : Wiring Node Edge) (root : Node) (s : Config Node Edge) : Prop where
  started : (node s root).core.search.started = true
  reported : (node s root).core.reported = true
  unfinished : ∀ i, (node s i).finished = false
  drained : ∀ i, localDrained G i (node s i)
  empty : ∀ e, transit s e = []

theorem close_local_update {s t : Config Node Edge}
    (move : (network G root width).step s (.internal root .close) t) :
    (node s root).core.search.started = true ∧
      node t root = {node s root with core := {(node s root).core with reported := true}} := by
  have action : localStep G root width root (node s root) (.internal root .close) (node t root) :=
    actor_step move
  obtain ⟨_,_,next,inside,post⟩ := action
  obtain ⟨_,_,_,started,_,_,rfl⟩ := inside
  exact ⟨started,post⟩

theorem close_other_wire {s t : Config Node Edge}
    (move : (network G root width).step s (.internal root .close) t) (e : Edge) :
    transit t e = transit s e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.internal root .close) (transit t e) := move.2 (.inr e)
  simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part

/-- The physical poststate of a close remains drained. The only local
change is setting the root's report latch. -/
theorem close_enters_barrier {s t : Config Node Edge}
    (move : (network G root width).step s (.internal root .close) t)
    (unfinished : ∀ i, (node s i).finished = false)
    (drained : ∀ i, localDrained G i (node s i)) (empty : ∀ e, transit s e = []) :
    ClosedCut G root t := by
  obtain ⟨started,post⟩ := close_local_update move
  refine ⟨by rw [post]; exact started,by rw [post],?_,?_,fun e => (close_other_wire move e).trans (empty e)⟩
  · intro i
    by_cases atRoot : root = i
    · subst i
      rw [post]
      exact unfinished root
    · change actor G (.internal root .close : Act Node Edge) ≠ i at atRoot
      rw [other_endpoint move atRoot]
      exact unfinished i
  · intro i
    by_cases atRoot : root = i
    · subst i
      rw [post]
      exact drained root
    · change actor G (.internal root .close : Act Node Edge) ≠ i at atRoot
      rw [other_endpoint move atRoot]
      exact drained i

/-- No work, delivery, or additional block command can intervene between
a drained close and the root's choice of advance or finish. -/
theorem closed_barrier_next_event {s t : Config Node Edge} {a : Act Node Edge}
    (cut : ClosedCut G root s) (move : (network G root width).step s a t)
    (notStop : ∀ j, a ≠ .stop j) :
    a = .internal root .advance ∨ a = .internal root .finish := by
  have localMove := actor_step move
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop j => exact (notStop j rfl).elim
  | respond j result =>
    have done : (node s j).finished = true := localMove.2.2.1
    rw [cut.unfinished] at done
    contradiction
  | receive e p =>
    have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
        (transit s e) (.receive e p) (transit t e) := move.2 (.inr e)
    have removes : transit s e = p :: transit t e := by
      simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
    rw [cut.empty] at removes
    contradiction
  | send e p =>
    obtain ⟨tag,body⟩ := p
    have drained := cut.drained (G.source e)
    obtain ⟨_,_,guard⟩ := localMove
    cases body with
    | finish =>
      have done : (node s (G.source e)).finished = true := guard.2.1
      rw [cut.unfinished] at done
      contradiction
    | ack bit =>
      obtain ⟨_,_,next,inside,_⟩ := guard
      have positive : 0 < (node s (G.source e)).core.acks e := inside.2.2.1
      rw [drained.2.2 e rfl] at positive
      omega
    | work job =>
      obtain ⟨_,next,inside,_⟩ := guard
      have empty := drained.2.1 e rfl
      cases job with
      | wake tag =>
        have pending : (node s (G.source e)).core.wakePending e = true := inside.2.2.2.1
        rw [empty.1] at pending
        contradiction
      | search frame =>
        obtain ⟨tail,pending,_⟩ := inside.2.2.2
        change (node s (G.source e)).core.search.work.pending e = frame :: tail at pending
        rw [empty.2.1] at pending
        contradiction
      | register flag =>
        obtain ⟨tail,pending,_⟩ := inside.2.2.2
        change (node s (G.source e)).core.registrationPending e = flag :: tail at pending
        rw [empty.2.2.1] at pending
        contradiction
  | internal j c =>
    change localStep G root width j (node s j) (.internal j c) (node t j) at localMove
    cases c with
    | advance => exact Or.inl (by rw [localMove.2.1])
    | finish => exact Or.inr (by rw [localMove.2.1])
    | close =>
      obtain ⟨_,_,_,inside,_⟩ := localMove
      have atRoot : j = root := inside.2.1
      have notReported : (node s j).core.reported = false := inside.2.2.2.2.2.1
      rw [atRoot,cut.reported] at notReported
      contradiction
    | block c =>
      obtain ⟨_,_,_,inside,_⟩ := localMove
      cases c with
      | begin =>
        have atRoot : j = root := inside.2.1
        have waits : (node s j).core.search.started = false := inside.2.2.2.1
        rw [atRoot,cut.started] at waits
        contradiction
      | release =>
        obtain ⟨e,held,_⟩ := inside.2.2.2.2
        change (node s j).core.engagedVia = some e at held
        rw [(cut.drained j).1] at held
        contradiction

theorem actual_close_barrier {first k : Nat} {t : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔
      d ≤ (blockAt width epoch).base ∧ i ∈ LayeredBFS.frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (close : r.events.get? (first+k) = some (.internal root .close,t)) :
    ClosedCut G root t := by
  have snapshot := actual_close_snapshot run noStops start window init oldExact oldParents close
  have valid := actual_phase_interval run noStops start window k (Nat.le_succ _)
  exact close_enters_barrier (run.2 _ _ _ close) valid.unfinished snapshot.2.2.2.2 snapshot.2.2.2.1


end DistributedAlgorithms.HybridBFS.Epochs

