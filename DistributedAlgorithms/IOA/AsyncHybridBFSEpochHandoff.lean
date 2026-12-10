import DistributedAlgorithms.IOA.AsyncHybridBFSEpochAdvance

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- A real close followed by an actual advance initializes the next epoch
with exact depths and depth-decreasing parents. Nonroot copies are virtual
until those processes receive work for the new epoch. -/
theorem actual_close_then_advance {first k : Nat} {closed next : Config Node Edge}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first (k+1))
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (close : r.events.get? (first+k) = some (.internal root .close,closed))
    (advance : r.events.get? (first+(k+1)) = some (.internal root .advance,next)) :
    let previous := r.stateAt (first+k)
    let nextDepths := fun i => (node previous i).core.search.work.distance
    let nextParents := fun i => (node previous i).core.search.work.parent
    InBlock G root (epoch+1) nextDepths nextParents next ∧
      (Integrated.network G root (blockAt width (epoch+1)) nextDepths nextParents).initial
        (blockConfig (epoch+1) next) ∧
      (∀ i d, nextDepths i = some d ↔ d ≤ (blockAt width (epoch+1)).base ∧ i ∈ frontier G root d) ∧
      Integrated.OldParentsCorrect G nextDepths nextParents := by
  let previous := r.stateAt (first+k)
  have reached : r.stateAt (first+(k+1)) = closed := Path.poststate close
  have stable := actual_phase_interval run noStops start window (k+1) le_rfl
  rw [reached] at stable
  have snapshot := actual_close_snapshot run noStops start window init oldExact oldParents close
  have barrier : ClosedCut G root (r.stateAt (first+(k+1))) := reached ▸
    actual_close_barrier run noStops start window init oldExact oldParents close
  have closeMove := run.2 _ _ _ close
  have rootUpdate := (close_local_update closeMove).2
  have localSnapshot (i : Node) :
      (node closed i).core.search.work.distance = (node previous i).core.search.work.distance ∧
      (node closed i).core.search.work.parent = (node previous i).core.search.work.parent ∧
      (node closed i).core.children = (node previous i).core.children := by
    by_cases atRoot : root = i
    · subst i
      rw [rootUpdate]
      exact ⟨rfl,rfl,rfl⟩
    · change actor G (.internal root .close : Act Node Edge) ≠ i at atRoot
      rw [other_endpoint closeMove atRoot]
      exact ⟨rfl,rfl,rfl⟩
  have reciprocal (e : Edge) :
      (node (r.stateAt (first+(k+1))) (G.source e)).core.children e = true ↔
        (node (r.stateAt (first+(k+1))) (G.target e)).core.search.work.parent = some e := by
    rw [reached,(localSnapshot (G.source e)).2.2,(localSnapshot (G.target e)).2.1]
    exact snapshot.2.2.1 e
  have nextBlock := actual_advance_starts_next_phase run advance barrier reciprocal
    (fun i => reached.symm ▸ stable.running i)
  simp only [reached,stable.rootEpoch] at nextBlock
  have depthsEqual : (fun i => (node closed i).core.search.work.distance) =
      (fun i => (node previous i).core.search.work.distance) := funext (fun i => (localSnapshot i).1)
  have parentsEqual : (fun i => (node closed i).core.search.work.parent) =
      (fun i => (node previous i).core.search.work.parent) := funext (fun i => (localSnapshot i).2.1)
  rw [depthsEqual,parentsEqual] at nextBlock
  refine ⟨nextBlock.1,nextBlock.2,?_,snapshot.2.1⟩
  simpa only [blockAt,Block.limit,Nat.add_mul,Nat.one_mul] using snapshot.1


end DistributedAlgorithms.HybridBFS.Epochs

