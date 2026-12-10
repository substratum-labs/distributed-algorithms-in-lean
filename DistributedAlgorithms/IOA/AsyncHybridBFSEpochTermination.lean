import DistributedAlgorithms.IOA.AsyncHybridBFSEpochLifecycle

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem initial_phase_seed (run : r.IsExecution (network G root width)) :
    PhaseSeed G root width r 0 0 (initialDepths root) (fun _ => none) := by
  obtain ⟨aligned,initialized⟩ := initial_phase_boundary run
  refine ⟨aligned,initialized,initial_discovery_empty run,initial_depths_exact,?_⟩
  intro i d known
  by_cases here : i = root <;> simp [initialDepths,here] at known

variable [Fintype Node]

omit [DecidableEq Node] in
def unknownCount (depth : Node → Option Nat) : Nat :=
  Fintype.card Node - (Finset.univ.filter fun i => (depth i).isSome).card

omit [DecidableEq Node] in
theorem more_labels_fewer_unknown {old next : Node → Option Nat}
    (kept : ∀ i, (old i).isSome = true → (next i).isSome = true)
    (growth : ∃ i, old i = none ∧ (next i).isSome = true) :
    unknownCount next < unknownCount old := by
  let A := Finset.univ.filter (fun i : Node => (old i).isSome)
  let B := Finset.univ.filter (fun i : Node => (next i).isSome)
  have subset : A ⊆ B := by
    intro i inA
    have prior : (old i).isSome = true := (Finset.mem_filter.mp inA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,kept i prior⟩
  have different : A ≠ B := by
    obtain ⟨i,absent,known⟩ := growth
    have inB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,known⟩
    intro same
    have inA : i ∈ A := same ▸ inB
    have contradictionAt : (old i).isSome = true := (Finset.mem_filter.mp inA).2
    simp [absent] at contradictionAt
  have fewer := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,different⟩)
  have fits : B.card ≤ Fintype.card Node := Finset.card_le_univ B
  change Fintype.card Node - B.card < Fintype.card Node - A.card
  omega

variable [Fintype Edge] [Countable Node] [Countable Edge]

/-- Every stop-free weakly fair run of positive width reaches a genuine
root finish decision with the exact shortest-path snapshot. -/
theorem fair_hybrid_root_finishes (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) :
    ∃ n, finishedAt r G root n := by
  have byMeasure (measure : Nat) :
      ∀ first epoch old parents, unknownCount old = measure →
        PhaseSeed G root width r first epoch old parents → ∃ n ≥ first, finishedAt r G root n := by
    induction measure using Nat.strong_induction_on with
    | ind measure smaller =>
      intro first epoch old parents value seed
      rcases fair_phase_outcome fair noStops positive seed with done |
        ⟨next,after,labels,choices,newSeed,retained,growth⟩
      · exact done
      · have decreased := more_labels_fewer_unknown retained growth
        rw [value] at decreased
        obtain ⟨n,later,finish⟩ := smaller (unknownCount labels) decreased
          next (epoch+1) labels choices rfl newSeed
        exact ⟨n,after.le.trans later,finish⟩
  obtain ⟨n,_,finish⟩ := byMeasure (unknownCount (initialDepths root)) 0 0
    (initialDepths root) (fun _ => none) rfl (initial_phase_seed fair.1)
  exact ⟨n,finish⟩


end DistributedAlgorithms.HybridBFS.Epochs

