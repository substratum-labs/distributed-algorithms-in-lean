import DistributedAlgorithms.IOA.AsyncGHSBestHopWitness
import Mathlib.Data.Set.Finite.Lattice

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem candidate_weight_eventually_constant (run : r.IsExecution (network G))
    {i b} (noInstall : ∀ n, b ≤ n → NoInstallation r i b n) :
    ∃ h ≥ b, ∀ n ≥ h, (r.stateAt n (.inl i)).bestWeight = (r.stateAt h (.inl i)).bestWeight := by
  classical
  let attained (v : Nat) := ∃ n ≥ b, (r.stateAt n (.inl i)).bestWeight = some v
  by_cases anyFinite : ∃ v, attained v
  · obtain ⟨h,late,selected⟩ : attained (Nat.find anyFinite) := Nat.find_spec anyFinite
    refine ⟨h,late,?_⟩
    intro n later
    have preserved : NoInstallation r i h n := by
      intro j begin finish
      exact noInstall n (late.trans later) j (late.trans begin) finish
    have bound := local_minimum_persists_without_installation run.2 later preserved
    rw [selected] at bound ⊢
    cases weight : (r.stateAt n (.inl i)).bestWeight with
    | none => simp [weight,candidateWeight] at bound
    | some v =>
      have bigger : Nat.find anyFinite ≤ v :=
        Nat.find_min' anyFinite ⟨n,late.trans later,weight⟩
      have smaller : v ≤ Nat.find anyFinite := by simpa [weight,candidateWeight] using bound
      exact congrArg some (Nat.le_antisymm smaller bigger)
  · have alwaysEmpty (n : Nat) (later : b ≤ n) : (r.stateAt n (.inl i)).bestWeight = none := by
      cases observed : (r.stateAt n (.inl i)).bestWeight with
      | none => rfl
      | some v => exact (anyFinite ⟨v,n,later,observed⟩).elim
    exact ⟨b,le_rfl,fun n later => (alwaysEmpty n later).trans (alwaysEmpty b le_rfl).symm⟩

/-- Once Initiate installations cease, all candidate weights and
saved best hops stabilize on one common finite suffix. -/
theorem stable_candidate_suffix [Finite Node] (run : r.IsExecution (network G))
    {b : Nat} (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    ∃ h ≥ b, ∀ n ≥ h, ∀ i,
      (r.stateAt n (.inl i)).bestHop = (r.stateAt h (.inl i)).bestHop ∧
      (r.stateAt n (.inl i)).bestWeight = (r.stateAt h (.inl i)).bestWeight := by
  classical
  have one (i : Node) := candidate_weight_eventually_constant run (noInstall i)
  let first (i : Node) := (one i).choose
  obtain ⟨cap,upper⟩ := (Set.finite_range first).bddAbove
  let h := max b cap
  have bound : b ≤ h := le_max_left _ _
  refine ⟨h,bound,?_⟩
  intro n after i
  have chosen : first i ≤ h := (upper ⟨i,rfl⟩).trans (le_max_right b cap)
  have provenance := (one i).choose_spec.2
  have weight : (r.stateAt n (.inl i)).bestWeight = (r.stateAt h (.inl i)).bestWeight :=
    (provenance n (chosen.trans after)).trans (provenance h chosen).symm
  have noneInstalled : NoInstallation r i h n := by
    intro j lower upper
    exact noInstall i n (bound.trans after) j (bound.trans lower) upper
  exact best_pair_preserved_at_equal_weight run after noneInstalled (congrArg candidateWeight weight)


end DistributedAlgorithms.GHS.Protocol

