import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.MutualExclusion.DijkstraTheorem
import DistributedAlgorithms.MutualExclusion.DijkstraWindow

/-! Lynch §10.3.4, Theorem 10.7. A process deadline applies to its single
class of locally controlled actions. Each register read is one such action.
The clock comes from the actual closed execution, including user steps. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
open scoped NNReal
variable {n : Nat} [NeZero n] {U : Collection (signature n)}
  {P : TaskPartition (closed (machine .literal n) U)}
  {bound : P.Task → Option Duration} {r : ClosedRun U} {time : Nat → ℝ≥0}

/-- Every process owns a whole Chapter 8 task with upper bound ℓ.
The deadline assignment to other tasks is arbitrary. -/
def ProcessDeadlines (P : TaskPartition (closed (machine .literal n) U))
    (bound : P.Task → Option Duration) (ℓ : Duration) : Prop :=
  ∀ i : Fin n, ∃ t, bound t = some ℓ ∧ ∀ a, P.member t a ↔ Owned i a

/-- Standard assignment for the partition into one process and one user task
per participant. Only the process coordinate carries a deadline. -/
def processBounds (ℓ : Duration) :
    (tasks (machine .literal n) U).Task → Option Duration :=
  fun t => if t.2 then some ℓ else none

theorem processDeadlines_standard (ℓ : Duration) :
    ProcessDeadlines (tasks (machine .literal n) U) (processBounds ℓ) ℓ :=
  fun i => ⟨(i,true),rfl,fun _ => Prod.mk.injEq .. |>.to_iff⟩

/-- The standard deadline assumption has an admissible clock on each fair
execution, including finite executions. -/
theorem processClock_nonempty {r : ClosedRun U}
    (fair : r.IsFairExecution (tasks (machine .literal n) U)) (ℓ : Duration) :
    Nonempty (Path.Clock fair (processBounds ℓ)) := by
  let _ : Fintype (tasks (machine .literal n) U).Task := inferInstanceAs (Fintype (Fin n × Bool))
  apply Path.clock_nonempty_of_finite_tasks fair (processBounds ℓ) ⟨ℓ.val / 2, half_pos ℓ.property⟩
  rintro ⟨i, _ | _⟩ d eq <;> cases eq
  exact (add_halves ℓ.val).le

private theorem active_class (peers : 2 ≤ n)
    (legal : r.IsExecution (closed (machine .literal n) U))
    {i t} (member : ∀ a, P.member t a ↔ Owned i a) {k}
    (active : Active (Now (protocolPath r) k i).region) : P.Enabled t (r.stateAt k) := by
  have en := active_enabled (protocol_legal legal) (.inl peers) active
  rw [protocol_state] at en
  obtain ⟨_,_,own,m,_⟩ := en
  obtain ⟨a,s,ha,st⟩ := (enabled_iff_local (machine .literal n) U (r.stateAt k) i).2
    (ready_from_move m own)
  exact ⟨a,s,(member a).mpr ha,st⟩

/-- Take a latest closing boundary among the finite process classes.
All their individual deadlines are measured from the same boundary. -/
theorem deadline_round (peers : 2 ≤ n) (legal : r.IsExecution (closed (machine .literal n) U))
    {ℓ : Duration} (bounds : ProcessDeadlines P bound ℓ) (clock : r.Admissible P bound time) (k) :
    ∃ z ≥ k, time z ≤ time k + ℓ.val ∧ Round (protocolPath r) k z := by
  classical
  let chance (i : Fin n) (z : Nat) :=
    (∃ l, k ≤ l ∧ l ≤ z ∧ ¬ Active (Now (protocolPath r) l i).region) ∨
    ∃ l, k ≤ l ∧ l < z ∧ ∃ e, performed (protocolPath r) l = some (i,e) ∧ e.localTask
  have each (i : Fin n) : ∃ z ≥ k, time z ≤ time k + ℓ.val ∧ chance i z := by
    obtain ⟨t,dt,member⟩ := bounds i
    by_cases on : P.Enabled t (r.stateAt k)
    · obtain ⟨j,kj,⟨⟨a,op⟩,s,he,close⟩,due⟩ := clock.wait t k ℓ dt on
      refine ⟨j+1,by omega,due,?_⟩
      rcases close with hit | off
      · obtain ⟨rfl,own⟩ := (member _).1 hit
        exact .inr ⟨j,kj,by omega,eventOf op,by simp [performed,protocolPath,he],owned_event op own⟩
      · exact .inl ⟨j+1,by omega,le_rfl,fun active =>
          off (Path.poststate he ▸ active_class peers legal member active)⟩
    · exact ⟨k,le_rfl,by simp,.inl ⟨k,le_rfl,le_rfl,fun h => on (active_class peers legal member h)⟩⟩
  choose z lower due got using each
  obtain ⟨last,_,latest⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  refine ⟨z last,lower last,due last,fun i => ?_⟩
  have le := latest i (Finset.mem_univ i)
  rcases got i with ⟨j,kj,jz,off⟩ | ⟨j,kj,jz,hit⟩
  · exact .inl ⟨j,kj,jz.trans le,off⟩
  · exact .inr ⟨j,kj,lt_of_lt_of_le jz le,hit⟩

/-- At any boundary with a trying user and no critical user, some actual
grant has a subsequent boundary timestamp at most 13 n ℓ later. Boundary
indices advance even when timestamps tie. No critical residence bound enters. -/
theorem literal_theorem_10_7 (peers : 2 ≤ n) (fair : r.IsFairExecution P)
    {ℓ : Duration} (bounds : ProcessDeadlines P bound ℓ) (clock : r.Admissible P bound time)
    (k : Nat) (trying : ∃ i, At r k i = .trying) (nc : ∀ i, At r k i ≠ .critical) :
    ∃ j ≥ k, MutualExclusion.Emits r j .grant ∧ time (j+1) - time k ≤ 13 * n * ℓ.val := by
  classical
  choose next advances due covers using deadline_round peers fair.1 bounds clock
  let cut : Nat → Nat := Nat.rec k (fun _ z => next z)
  have step (h) : cut (h+1) = next (cut h) := rfl
  let R : Rounds (protocolPath r) := ⟨cut,monotone_nat_of_le_succ (fun h => advances (cut h)),
    fun h => covers (cut h)⟩
  have elapsed (h) : time (cut h) ≤ time k + (h : ℝ≥0) * ℓ.val := by
    induction h with
    | zero => simp [cut]
    | succ h ih =>
      rw [step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (due (cut h)).trans (add_le_add_left ih _)
  obtain ⟨i,hi⟩ := trying
  obtain ⟨j,lo,lt,out⟩ := grant_in_rounds R (protocol_legal fair.1)
    ((region_protocol fair.1 k i).symm.trans hi) (fun t h => nc t ((region_protocol fair.1 k t).trans h))
  have count : grantRounds n ≤ 13*n := by rw [grantRounds_eq]; omega
  have realCount : (grantRounds n : ℝ≥0) ≤ 13*n := by exact_mod_cast count
  refine ⟨j,lo,output_reflect out,tsub_le_iff_right.mpr ?_⟩
  calc
    time (j+1) ≤ time (cut (grantRounds n)) := clock.mono lt
    _ ≤ time k + (grantRounds n : ℝ≥0) * ℓ.val := elapsed (grantRounds n)
    _ ≤ 13*n*ℓ.val + time k := by
      rw [add_comm (time k)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right realCount (zero_le : 0 ≤ ℓ.val)) _

end DistributedAlgorithms.MutualExclusion.Dijkstra
