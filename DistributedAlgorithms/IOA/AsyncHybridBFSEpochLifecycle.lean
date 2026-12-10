import DistributedAlgorithms.IOA.AsyncHybridBFSEpochFairDecision
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochPhaseTime

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (ball frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

structure PhaseSeed (G : Wiring Node Edge) (root : Node) (width : Nat)
    (r : Path (Config Node Edge) (Act Node Edge)) (first epoch : Nat)
    (old : Node → Option Nat) (parents : Node → Option Edge) : Prop where
  valid : InBlock G root epoch old parents (r.stateAt first)
  init : (Integrated.network G root (blockAt width epoch) old parents).initial
    (blockConfig epoch (r.stateAt first))
  initialBits : blockDiscovery epoch (r.stateAt first) = Integrated.Discovery.empty
  exactDepths : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d
  correctParents : Integrated.OldParentsCorrect G old parents

private theorem seed_root_open {first epoch : Nat} {old : Node → Option Nat} {parents : Node → Option Edge}
    (seed : PhaseSeed G root width r first epoch old parents) :
    RootOpen root epoch (r.stateAt first) := by
  refine ⟨seed.valid.rootEpoch,seed.valid.unfinished root,?_⟩
  have atRoot : (phaseView epoch (node (r.stateAt first) root)).core =
      Integrated.makeInitial G old parents root := seed.init (.inl root)
  rw [phase_view_current seed.valid.rootEpoch] at atRoot
  rw [atRoot]
  rfl

theorem window_to_first_close {first epoch k : Nat} {t : Config Node Edge}
    {old : Node → Option Nat} {parents : Node → Option Edge}
    (run : r.IsExecution (network G root width))
    (seed : PhaseSeed G root width r first epoch old parents)
    (close : r.events.get? (first+k) = some (.internal root .close,t))
    (firstClose : ∀ j < k, ∀ s, r.events.get? (first+j) ≠ some (.internal root .close,s)) :
    PhaseWindow r root epoch first (k+1) := by
  have present : (r.events.get? (first+k)).isSome := by simp [close]
  have openAt (j : Nat) (before : j ≤ k) : RootOpen root epoch (r.stateAt (first+j)) :=
    root_open_before_close run (seed_root_open seed)
      (fun i earlier => firstClose i (earlier.trans_le before))
  refine ⟨?_,?_⟩
  · intro j inside
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ inside) with rfl | before
    · exact present
    · exact r.events.noHoles (Nat.add_lt_add_left before first) present
  · intro j before
    by_cases inside : j ≤ k
    · exact ⟨(openAt j inside).1,(openAt j inside).2.1⟩
    · have atEnd : j = k+1 := by omega
      subst j
      have post : r.stateAt (first+(k+1)) = t := Path.poststate close
      rw [post,(close_local_update (run.2 _ _ _ close)).2]
      exact ⟨(openAt k le_rfl).1,(openAt k le_rfl).2.1⟩

/-- A root finish is preceded by exact distances and registered shortest
parents for the whole reachable component. This is the physical state
just before the root sends the first finish notification. -/
def CorrectFinish (G : Wiring Node Edge) (root : Node) (s : Config Node Edge) : Prop :=
  (∀ i d, (node s i).core.search.work.distance = some d ↔ i ∈ frontier G root d) ∧
  Integrated.OldParentsCorrect G (fun i => (node s i).core.search.work.distance)
    (fun i => (node s i).core.search.work.parent) ∧
  (∀ e, (node s (G.source e)).core.children e = true ↔
    (node s (G.target e)).core.search.work.parent = some e)

def finishedAt (r : Path (Config Node Edge) (Act Node Edge)) (G : Wiring Node Edge)
    (root : Node) (n : Nat) : Prop :=
  (∃ t, r.events.get? n = some (.internal root .finish,t)) ∧
    CorrectFinish G root (r.stateAt n) ∧ ClosedCut G root (r.stateAt n) ∧
    (∀ i, (node (r.stateAt n) i).core.stopped = false) ∧
    ∀ i d, (node (r.stateAt n) i).core.search.work.distance = some d →
      (node (r.stateAt n) i).epoch = (node (r.stateAt n) root).epoch

variable [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge]

/-- The next completed round either ends with a correct finish decision or
advances to a correctly initialized phase that contains a new vertex. -/
theorem fair_phase_outcome_cost {first epoch : Nat} {old : Node → Option Nat} {parents : Node → Option Edge}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r) (positive : 0 < width)
    (seed : PhaseSeed G root width r first epoch old parents) :
    (∃ n ≥ first, finishedAt r G root n ∧
      windowSends r first (n+1-first) ≤ roundSendBudget (Fintype.card Edge) width ∧
      n+1-first ≤ roundEventBudget (Fintype.card Node) (Fintype.card Edge) width) ∨
      (∃ next > first, ∃ nextDepths nextParents, PhaseSeed G root width r next (epoch+1) nextDepths nextParents ∧
        (∀ i, (old i).isSome = true → (nextDepths i).isSome = true) ∧
        (∃ i, old i = none ∧ (nextDepths i).isSome = true) ∧
        (∃ i d, (blockAt width epoch).base < d ∧ i ∈ frontier G root d) ∧
        windowSends r first (next-first) ≤ roundSendBudget (Fintype.card Edge) width ∧
        next-first ≤ roundEventBudget (Fintype.card Node) (Fintype.card Edge) width) := by
  classical
  obtain ⟨n,after,t,hit⟩ := fair_actual_epoch_closes fair noStops seed.valid seed.init
    (fun i d exactDepth => ((seed.exactDepths i d).mp exactDepth).1)
  let hasClose (k : Nat) := ∃ t, r.events.get? (first+k) = some (.internal root .close,t)
  have existsClose : ∃ k, hasClose k := by
    refine ⟨n-first,t,?_⟩
    rwa [Nat.add_sub_of_le after]
  let k := Nat.find existsClose
  obtain ⟨closed,close⟩ := Nat.find_spec existsClose
  have firstClose (j : Nat) (earlier : j < k) (s : Config Node Edge) :
      r.events.get? (first+j) ≠ some (.internal root .close,s) :=
    fun seen => Nat.find_min existsClose earlier ⟨s,seen⟩
  have window := window_to_first_close fair.1 seed close firstClose
  have budget : windowSends r first (k+1) ≤ roundSendBudget (Fintype.card Edge) width :=
    actual_phase_sends_bound fair.1 noStops seed.valid window seed.init
      (fun i d known => ((seed.exactDepths i d).mp known).1)
  have events : k+1 ≤ 2 * Fintype.card Node + 3 * roundSendBudget (Fintype.card Edge) width :=
    actual_phase_event_count_bound fair.1 noStops seed.valid window seed.init
      (fun i d known => ((seed.exactDepths i d).mp known).1)
  have eventsWithDecision : k+2 ≤ roundEventBudget (Fintype.card Node) (Fintype.card Edge) width :=
    Nat.succ_le_succ events
  have reached : r.stateAt (first+(k+1)) = closed := Path.poststate close
  have now := actual_phase_interval fair.1 noStops seed.valid window (k+1) le_rfl
  have barrier := actual_close_barrier fair.1 noStops seed.valid window seed.init
    seed.exactDepths seed.correctParents close
  have physicalBarrier : ClosedCut G root (r.stateAt (first+(k+1))) := reached ▸ barrier
  rcases fair_barrier_decides fair noStops (first+(k+1)) physicalBarrier (now.running root) with
    ⟨next,advance⟩ | ⟨final,finish⟩
  · have handoff := actual_close_then_advance fair.1 noStops seed.valid window seed.init
      seed.exactDepths seed.correctParents close advance
    let nextDepths := fun i => (node (r.stateAt (first+k)) i).core.search.work.distance
    let nextParents := fun i => (node (r.stateAt (first+k)) i).core.search.work.parent
    let nextStart := first+(k+2)
    have entered : r.stateAt nextStart = next := Path.poststate advance
    have initialBits := actual_advance_discovery_empty fair.1 advance physicalBarrier.empty
    rw [now.rootEpoch] at initialBits
    refine Or.inr ⟨nextStart,by dsimp [nextStart]; omega,nextDepths,nextParents,?_,?_,?_⟩
    · exact ⟨entered.symm ▸ handoff.1,entered.symm ▸ handoff.2.1,entered.symm ▸ initialBits,
        handoff.2.2.1,handoff.2.2.2⟩
    · intro i known
      obtain ⟨d,before⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨oldBound,layer⟩ := (seed.exactDepths i d).mp before
      have wider : (blockAt width epoch).base ≤ (blockAt width (epoch+1)).base := by
        simp [blockAt,Nat.add_mul]
      have found := (handoff.2.2.1 i d).mpr ⟨oldBound.trans wider,layer⟩
      exact Option.isSome_iff_exists.mpr ⟨d,found⟩
    · have rootStep : localStep G root width root (node (r.stateAt (first+(k+1))) root)
          (.internal root .advance) (node next root) := actor_step (fair.1.2 _ _ _ advance)
      have bit : (node closed root).found = true := reached ▸ rootStep.2.2.2.2.2.1
      obtain ⟨i,d,beyond,inside,layer⟩ := (actual_close_flag_iff_growth fair.1 noStops seed.valid window
        seed.init seed.initialBits seed.exactDepths seed.correctParents close).mp bit
      refine ⟨⟨i,?_,?_⟩,⟨i,d,beyond,layer⟩,?_⟩
      · cases label : old i with
        | none => rfl
        | some j =>
          obtain ⟨bound,earlier⟩ := (seed.exactDepths i j).mp label
          exact (layer.2 j (bound.trans_lt beyond) earlier.1).elim
      · have nextBound : d ≤ (blockAt width (epoch+1)).base := by
          simpa [blockAt,Block.limit,Nat.add_mul] using inside
        exact Option.isSome_iff_exists.mpr ⟨d,(handoff.2.2.1 i d).mpr ⟨nextBound,layer⟩⟩
      · have length : nextStart-first = k+2 := by dsimp [nextStart]; omega
        rw [length,windowSends_snoc_internal r first (k+1) advance]
        exact ⟨budget,eventsWithDecision⟩
  · have covered := actual_close_then_finish_covers fair.1 noStops seed.valid window
      seed.init seed.initialBits seed.exactDepths seed.correctParents positive close finish
    have snapshot := actual_close_snapshot fair.1 noStops seed.valid window seed.init
      seed.exactDepths seed.correctParents close
    have closeMove := fair.1.2 _ _ _ close
    have changed := (close_local_update closeMove).2
    have copied (i : Node) :
        (node closed i).core.search.work.distance = (node (r.stateAt (first+k)) i).core.search.work.distance ∧
        (node closed i).core.search.work.parent = (node (r.stateAt (first+k)) i).core.search.work.parent ∧
        (node closed i).core.children = (node (r.stateAt (first+k)) i).core.children ∧
        (node closed i).epoch = (node (r.stateAt (first+k)) i).epoch := by
      by_cases here : root = i
      · subst i
        rw [changed]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · change actor G (.internal root .close : Act Node Edge) ≠ i at here
        rw [other_endpoint closeMove here]
        exact ⟨rfl,rfl,rfl,rfl⟩
    have physicalChoice : localStep G root width root (node (r.stateAt (first+(k+1))) root)
        (.internal root .finish) (node final root) := actor_step (fair.1.2 _ _ _ finish)
    have bit : (node closed root).found = false := reached ▸ physicalChoice.2.2.2.2.2.1
    have growth := actual_close_flag_iff_growth fair.1 noStops seed.valid window
      seed.init seed.initialBits seed.exactDepths seed.correctParents close
    have beforeClose := actual_phase_interval fair.1 noStops seed.valid window k (Nat.le_succ _)
    obtain ⟨path,legal,nonstop,matching,report⟩ :=
      actual_close_projects_to_report fair.1 noStops seed.valid window seed.init close
    have budgetThroughFinish : windowSends r first ((first+(k+1))+1-first) ≤
        roundSendBudget (Fintype.card Edge) width := by
      rw [show (first+(k+1))+1-first = k+2 by omega,
        windowSends_snoc_internal r first (k+1) finish]
      exact budget
    refine Or.inl ⟨first+(k+1),Nat.le_add_right _ _,⟨⟨final,finish⟩,?_,
      physicalBarrier,now.running,?_⟩,budgetThroughFinish,?_⟩
    · rw [reached]
      refine ⟨?_,?_,?_⟩
      · intro i d
        rw [(copied i).1]
        constructor
        · intro found
          exact ((snapshot.1 i d).mp found).2
        · intro layer
          obtain ⟨walkLength,inside,walk⟩ := covered i d layer.1
          have least : d ≤ walkLength := Nat.le_of_not_gt (fun earlier => layer.2 _ earlier walk)
          exact (snapshot.1 i d).mpr ⟨least.trans (inside.trans (Nat.le_add_right _ _)),layer⟩
      · intro i d known
        have knownBefore : (node (r.stateAt (first+k)) i).core.search.work.distance = some (d+1) :=
          (copied i).1.symm.trans known
        obtain ⟨e,selected,target,source⟩ := snapshot.2.1 i d knownBefore
        exact ⟨e,(copied i).2.1.trans selected,target,(copied (G.source e)).1.trans source⟩
      · intro e
        rw [(copied (G.source e)).2.2.1,(copied (G.target e)).2.1]
        exact snapshot.2.2.1 e

    · intro i d known
      rw [now.rootEpoch,reached,(copied i).2.2.2]
      have previous : (node (r.stateAt (first+k)) i).core.search.work.distance = some d := by
        rw [reached,(copied i).1] at known
        exact known
      obtain ⟨inside,layer⟩ := (snapshot.1 i d).mp previous
      have oldBound : d ≤ (blockAt width epoch).base := by
        by_contra! beyond
        have yes := growth.mpr ⟨i,d,beyond,inside,layer⟩
        rw [bit] at yes
        contradiction
      have knownOld := (seed.exactDepths i d).mpr ⟨oldBound,layer⟩
      have reachable := Integrated.recorded_old_vertex_in_tree
        (fun j d has => ((seed.exactDepths j d).mp has).2) seed.correctParents knownOld
      have started := Integrated.report_old_tree_started legal nonstop report reachable
      rw [matching] at started
      change (phaseView epoch (node (r.stateAt (first+k)) i)).core.search.started = true at started
      by_contra different
      have upper := beforeClose.epochBound i
      have older : (node (r.stateAt (first+k)) i).epoch < epoch := by omega
      simp [phaseView,older,reset] at started
    · rw [show (first+(k+1))+1-first = k+2 by omega]
      exact eventsWithDecision

/-- The next completed round either ends with a correct finish decision or
advances to a correctly initialized phase that contains a new vertex. -/
theorem fair_phase_outcome {first epoch : Nat} {old : Node → Option Nat} {parents : Node → Option Edge}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r) (positive : 0 < width)
    (seed : PhaseSeed G root width r first epoch old parents) :
    (∃ n ≥ first, finishedAt r G root n) ∨
      (∃ next > first, ∃ nextDepths nextParents, PhaseSeed G root width r next (epoch+1) nextDepths nextParents ∧
        (∀ i, (old i).isSome = true → (nextDepths i).isSome = true) ∧
        (∃ i, old i = none ∧ (nextDepths i).isSome = true)) := by
  rcases fair_phase_outcome_cost fair noStops positive seed with
    ⟨n,later,finish,_⟩ | ⟨next,later,depths,choices,valid,kept,growth,_,_⟩
  · exact Or.inl ⟨n,later,finish⟩
  · exact Or.inr ⟨next,later,depths,choices,valid,kept,growth⟩



end DistributedAlgorithms.HybridBFS.Epochs

