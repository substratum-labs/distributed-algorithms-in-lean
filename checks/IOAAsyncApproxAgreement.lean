import DistributedAlgorithms.IOA.AsyncApproxAgreement
import DistributedAlgorithms.IOA.AsyncApproxAgreementLowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open DistributedAlgorithms
open DistributedAlgorithms.IOA.AsyncApproxAgreement
open DistributedAlgorithms.IOA.AsyncApproxAgreementLowerBound

#print axioms View.rank_shift
#print axioms waitingSet_packet
#print axioms waitingSet_earliest
#print axioms Network.packet_of_good
#print axioms Network.close_progress
#print axioms initialEstimate_in_cross_view
#print axioms approximate_sub_le
#print axioms Protocol.deadline_min
#print axioms Protocol.round_progress
#print axioms Protocol.receive_provenance
#print axioms Protocol.all_correct_finish
#print axioms Protocol.earliest_width
#print axioms Protocol.exact_fault_free
#print axioms multisetApproximate_cautious
#print axioms contractionCount_eq_samples
#print axioms Protocol.solves_approximate_agreement
#print axioms IOA.AsyncApproxAgreementLowerBound.cautious_single_round_lower_bound

/-- Identical values cannot give a sender two places in the same wait. -/
example (view : View 6 5) : view.sender 0 ≠ view.sender 1 := by
  intro same
  exact (by decide : (0 : Fin 5) ≠ 1) (view.sender.injective same)

private def arrivals (sender : Fin 6) : Packet :=
  if sender = 5 then none else some (sender.val + 1, 2)

/-- Correct delivery is enough when the faulty sender stays silent. -/
example (i : Fin 5) : (arrivals ((waitingSet arrivals (m := 5) (by decide)).sender i)).isSome := by
  have quorum : 5 ≤ ((Finset.univ : Finset (Fin 6)).erase 5).card := by decide
  exact waitingSet_packet (by decide) quorum
    (fun p hp => by simp [arrivals, (Finset.mem_erase.mp hp).1]) i

/-- If too many packets are missing, the sorted prefix need not be a
usable quorum. This is why the fair-delivery cardinality premise matters. -/
example : ((fun _ : Fin 6 => (none : Packet))
    ((waitingSet (fun _ : Fin 6 => none) (m := 5) (by decide)).sender 0)).isSome = false := rfl

private noncomputable def outlier : View 6 5 where
  sender := Fin.castLEEmb (by decide)
  value i := if i = 0 then 100 else 2

private theorem outlier_consistent : outlier.Consistent {0} (fun _ => 2) := by
  intro i hi
  have hi' : i ≠ 0 := by
    intro eq
    subst i
    apply hi
    exact Finset.mem_singleton_self _
  simp [outlier, hi']

/-- The trimmed update preserves a constant correct input even in the
presence of a value far outside that hull. The raw mean does not. -/
example : approximate (f := 1) (m := 5) (by decide) outlier.value = 2 ∧
    ConvergeApproxAgreement.mean outlier.value ≠ 2 := by
  constructor
  · have bounded := approximate_bounds outlier (f := 1) (by decide)
      outlier_consistent (by decide) (lo := 2) (hi := 2) (by simp)
    exact le_antisymm bounded.2 bounded.1
  · norm_num [ConvergeApproxAgreement.mean, outlier, Fin.sum_univ_succ]

/-- At the resilience boundary this rank update has no contraction
guarantee. The first admissible population has denominator two. -/
example : samples 4 1 = 1 ∧ samples 5 1 = 2 := by decide

/-- The cautiousness premise is inhabited by the actual trimmed update,
which must encounter two allowed views with separation at least one half. -/
example :
    ∃ x y u : Multiset ℝ, x.card = 5 ∧ y.card = 5 ∧ u.card = 5 ∧
      |multisetApproximate (m := 5) (f := 1) (by decide) x -
        multisetApproximate (m := 5) (f := 1) (by decide) y| ≥ (1 / 2 : ℝ) := by
  let update := multisetApproximate (m := 5) (f := 1) (by decide)
  have cautious : Cautious 5 1 update := multisetApproximate_cautious (by decide)
  obtain ⟨x, y, u, hx, hy, hu, _, _, _, _, _, sep⟩ :=
    cautious_single_round_lower_bound (n := 6) (f := 1) (by decide) (by decide)
      update update cautious cautious
  exact ⟨x, y, u, hx, hy, hu, by simpa [contractionCount, update] using sep⟩
