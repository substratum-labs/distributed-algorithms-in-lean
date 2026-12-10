import DistributedAlgorithms.IOA.AsyncHybridBFSEpochWindow

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] [DecidableEq Edge] in
theorem phase_view_snapshot (epoch : Nat) (s : Local Edge) :
    (phaseView epoch s).core.search.work.distance = s.core.search.work.distance ∧
    (phaseView epoch s).core.search.work.parent = s.core.search.work.parent ∧
    (phaseView epoch s).core.children = s.core.children := by
  unfold phaseView
  split <;> exact ⟨rfl,rfl,rfl⟩

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem no_hidden_packet {s : Config Node Edge} {e : Edge}
    (onlyOrdinary : ∀ p, p ∈ transit s e → p.payload ≠ .finish)
    (empty : Integrated.transit (blockConfig epoch s) e = []) : transit s e = [] := by
  cases wire : transit s e with
  | nil => rfl
  | cons packet tail =>
    have ordinary := onlyOrdinary packet (wire ▸ List.mem_cons_self)
    obtain ⟨tag,payload⟩ := packet
    change (transit s e).filterMap (fun p => blockFrame p.payload) = [] at empty
    rw [wire] at empty
    cases payload with
    | work | ack => simp [blockFrame] at empty
    | finish => exact (ordinary rfl).elim

/-- A physical close event gives a real report at the same offset in the
projected execution. This theorem does not assume fairness. -/
theorem actual_close_projects_to_report {first k : Nat} {t : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (close : r.events.get? (first+k) = some (.internal root .close,t)) :
    ∃ path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge),
      path.IsExecution (Integrated.network G root (blockAt width epoch) old parents) ∧
      Integrated.NoStops path ∧
      path.stateAt k = blockConfig epoch (r.stateAt (first+k)) ∧
      path.events.get? k = some (.respond root (),blockConfig epoch t) := by
  obtain ⟨path,legal,nonstop,states,events⟩ := actual_phase_execution run noStops start window init
  refine ⟨path,legal,nonstop,states k (Nat.le_succ _),?_⟩
  rw [events k]
  simp [close,phaseEvent,blockAction]

/-- The physical close certifies exact new-radius labels, correct next
parents, reciprocal child flags, and empty physical FIFOs. -/
theorem actual_close_snapshot {first k : Nat} {t : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (close : r.events.get? (first+k) = some (.internal root .close,t)) :
    let s := r.stateAt (first+k)
    (∀ i d, (node s i).core.search.work.distance = some d ↔
      d ≤ (blockAt width epoch).limit ∧ i ∈ frontier G root d) ∧
    Integrated.OldParentsCorrect G (fun i => (node s i).core.search.work.distance)
      (fun i => (node s i).core.search.work.parent) ∧
    (∀ e, (node s (G.source e)).core.children e = true ↔
      (node s (G.target e)).core.search.work.parent = some e) ∧
    (∀ e, transit s e = []) ∧ ∀ i, localDrained G i (node s i) := by
  obtain ⟨path,legal,nonstop,atCut,report⟩ :=
    actual_close_projects_to_report run noStops start window init close
  let s := r.stateAt (first+k)
  have valid := actual_phase_interval run noStops start window k (Nat.le_succ _)
  have depthAt (i : Node) : (Integrated.node (path.stateAt k) i).search.work.distance =
      (node s i).core.search.work.distance := by
    rw [atCut]
    exact (phase_view_snapshot epoch (node s i)).1
  have parentAt (i : Node) : (Integrated.node (path.stateAt k) i).search.work.parent =
      (node s i).core.search.work.parent := by
    rw [atCut]
    exact (phase_view_snapshot epoch (node s i)).2.1
  have flagsAt (i : Node) : (Integrated.node (path.stateAt k) i).children =
      (node s i).core.children := by
    rw [atCut]
    exact (phase_view_snapshot epoch (node s i)).2.2
  have facts := Integrated.actual_report_exact_registered_snapshot legal nonstop oldExact oldParents report
  have parents : Integrated.OldParentsCorrect G
      (fun i => (Integrated.node (path.stateAt k) i).search.work.distance)
      (fun i => (Integrated.node (path.stateAt k) i).search.work.parent) :=
    Integrated.actual_report_next_parents legal nonstop oldExact oldParents report
  have links := Integrated.actual_report_physically_drained legal nonstop report
  have work := (Integrated.actual_report_no_work legal nonstop report).2.2
  change _ ∧ _ ∧ _ ∧ _ ∧ ∀ i, localDrained G i (node s i)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i d
    rw [← depthAt]
    exact facts.2.1 i d
  · intro i d known
    have knownInside := (depthAt i).trans known
    obtain ⟨e,choice,target,atParent⟩ := parents i d knownInside
    exact ⟨e,by simpa [parentAt] using choice,target,by simpa [depthAt] using atParent⟩
  · intro e
    simpa [flagsAt,parentAt] using facts.2.2.2.2 e
  · intro e
    apply no_hidden_packet (epoch := epoch) (valid.tagged e · · |>.2)
    rw [← atCut]
    exact (links e).1
  · intro i
    by_cases atEpoch : (node s i).epoch = epoch
    · have state : Integrated.node (path.stateAt k) i = (node s i).core := by
        rw [atCut]
        change (phaseView epoch (node s i)).core = _
        rw [phase_view_current atEpoch]
      have credit := Integrated.actual_credits legal nonstop k
      refine ⟨?_,?_,?_⟩
      · cases held : (node s i).core.engagedVia with
        | none => rfl
        | some e =>
          have heldIn : (Integrated.node (path.stateAt k) i).engagedVia = some e := by rwa [state]
          have target := credit.incoming i e heldIn
          have balanced := credit.balanced e
          rw [(links e).2.2] at balanced
          unfold Integrated.credit at balanced
          rw [target,heldIn,ite_eq_left rfl] at balanced
          omega
      · intro e source
        have ready := work e
        have zero := (links e).2.2
        rw [source,state] at ready zero
        exact ⟨ready.1,ready.2.1,ready.2.2.1,zero⟩
      · intro e source
        have zero := (links e).2.1
        rwa [source,state] at zero
    · have bounded : (node s i).epoch ≤ epoch := valid.epochBound i
      exact valid.dormant i (Nat.lt_of_le_of_ne bounded atEpoch)


end DistributedAlgorithms.HybridBFS.Epochs

