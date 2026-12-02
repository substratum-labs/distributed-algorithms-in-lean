import DistributedAlgorithms.SetAgreementPaletteChains
import DistributedAlgorithms.SetAgreementPathReplay

/-! # The synchronous round lower bound for k-set agreement

Lynch, *Distributed Algorithms*, §7.1.3. The palette chains use the protocol
complex construction of Herlihy, Rajsbaum and Tuttle, *A New Synchronous Lower
Bound for Set Agreement* (DISC 2001). Their named vertices carry full histories
which any deterministic local protocol can replay. The obstruction supplies an
execution with a permanent survivor undecided through round ⌊f/k⌋. This matches
the worst-case deadline ⌊f/k⌋ + 1 of FloodMin.
-/

namespace DistributedAlgorithms.SetAgreementLowerBound

open SetAgreementRounds IteratedCrashOverlap CrashComplexFillings
open SetAgreementDecisions (CarrierChains decision_obstruction)
open GraphStopping (Execution Protocol event)
open StoppingRounds (stopped)

variable {n f k : Nat} {V X M : Type*}

/-- At positive depth the carried family is independent of the protocol.
Every cell has one execution and every input of that execution is on its face. -/
theorem carrier_chains [DecidableEq V] (labels : Fin (k+1) ↪ V)
    (hk : 0 < k) (positive : 0 < f/k) (room : f+k+1 ≤ n) :
    Nonempty (CarrierChains (Fin n × History n (List.replicate (f/k) k) V) n f k (f/k) labels) := by
  let bs := List.replicate (f/k) k
  have len : bs.length = f/k := List.length_replicate
  obtain ⟨K, support⟩ := palette_face_chains labels hk positive room
  refine ⟨{ toFaceChains := K
            vertex := fun v => (v.1, timedHistory bs len v.2)
            distinct := ?_
            realize := ?_ }⟩
  · intro A ne C hC
    obtain ⟨_, _, T, _, sub⟩ := support A ne C hC
    rintro ⟨p, a⟩ ha ⟨q, b⟩ hb (eq : p = q)
    subst q
    exact Prod.ext rfl (Option.some.inj ((mem_rows.mp (sub ha)).symm.trans (mem_rows.mp (sub hb))))
  · intro A ne C hC
    obtain ⟨x, allowed, T, path, sub⟩ := support A ne C hC
    obtain ⟨e, inputs, budget, _, endpoint⟩ := realize_path x bs len path
    have spent : bs.sum ≤ f := by
      simpa [bs, List.sum_replicate_nat] using Nat.div_mul_le_self f k
    refine ⟨e, budget.trans spent, ?_, ?_⟩
    · intro p
      obtain ⟨i, hi, value⟩ := Finset.mem_map.mp (allowed p)
      exact ⟨i, hi, inputs ▸ value.symm⟩
    · rintro ⟨p, a⟩ ha
      simp [endpoint p, mem_rows.mp (sub ha)]

/-- For any safe deterministic protocol and any k+1 distinct input labels,
some execution with at most f stops has a permanent survivor with no decision
at any boundary through ⌊f/k⌋. Safety includes decisions by later casualties.
The statement requires no termination assumption or finiteness of the input type. -/
theorem round_lower_bound (labels : Fin (k+1) ↪ V) (hk : 0 < k) (room : f+k+1 ≤ n)
    (P : Protocol n V X M) (safe : SetAgreementSafety P f k) :
    ∃ (e : Execution n V) (p : Fin n), (stopped e.stop).length ≤ f ∧ e.stop p = none ∧
      ∀ t ≤ f/k, event completeNetwork P e t p = none := by
  classical
  by_cases small : f < k
  · obtain ⟨e, p, free, budget, absent⟩ := (lower_bound_of_lt P safe small room labels).2
    exact ⟨e, p, budget, free p, absent⟩
  · have positive := Nat.div_pos (Nat.le_of_not_gt small) hk
    obtain ⟨K⟩ := carrier_chains labels hk positive room
    exact decision_obstruction labels K P safe

end DistributedAlgorithms.SetAgreementLowerBound
