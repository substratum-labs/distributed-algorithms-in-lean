import DistributedAlgorithms.ByzantinePopulation
import DistributedAlgorithms.WeakThree

/-! Complete-network weak Byzantine agreement for populations of at least three.
The three-block compiler preserves failure-free unanimity and each honest
representative's decision events. For two processes, `WeakByzantine.two_solves`
establishes solvability at every budget, including one. -/
namespace DistributedAlgorithms.WeakPopulation

open ByzantineLower (Protocol Run)
open ByzantinePopulation (Matrix block representative compile liftRun block_observe lift_faultCount)
open WeakByzantine (WeakCorrect WeakSolves)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Transfer the lifted run's weak correctness at the actual event times. In
an all-good unanimous block run, every original inherits both properties. -/
theorem compile_weak_correct (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (h : WeakCorrect P (liftRun r)) : WeakCorrect (compile P hn) r where
  termination b hb := by
    obtain ⟨t, v, event⟩ := h.termination (representative hn b) (by simpa [liftRun] using hb)
    exact ⟨t, v, (block_observe P hn r t b hb).symm.trans event⟩
  validity v allGood unanimous b hb t d event :=
    h.validity v (fun p => allGood (block p)) (fun p => unanimous (block p))
      (representative hn b) (by simpa [liftRun] using hb) t d
      ((block_observe P hn r t b hb).trans event)
  agreement b c hb hc t₁ t₂ v₁ v₂ first second :=
    h.agreement (representative hn b) (representative hn c)
      (by simpa [liftRun] using hb) (by simpa [liftRun] using hc) t₁ t₂ v₁ v₂
      ((block_observe P hn r t₁ b hb).trans first) ((block_observe P hn r t₂ c hc).trans second)

theorem compile_weak_solves (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f)
    (h : WeakSolves P f) : WeakSolves (compile P hn) 1 := by
  intro r budget
  exact compile_weak_correct P hn r (h (liftRun r) (lift_faultCount hf r budget))

theorem no_weak_population_protocol (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f) :
    ¬ WeakSolves P f := fun h =>
  WeakThree.no_three_process_weak_protocol (compile P hn) (compile_weak_solves P hn hf h)

theorem weak_population_necessity (P : Protocol n S M) (hn : 3 ≤ n) (h : WeakSolves P f) :
    3 * f < n :=
  Nat.lt_of_not_ge (fun hf => no_weak_population_protocol P hn hf h)

/-- With state and message carriers in `Type`, weak agreement is solvable on
the complete network precisely above the three-block threshold. -/
theorem weak_population_iff (hn : 3 ≤ n) :
    (∃ (S M : Type) (P : Protocol n S M), WeakSolves P f) ↔ 3 * f < n := by
  constructor
  · rintro ⟨S, M, P, h⟩
    exact weak_population_necessity P hn h
  · intro size
    exact ⟨_, _, _, WeakByzantine.eig_weak_solves false f size⟩

end DistributedAlgorithms.WeakPopulation
