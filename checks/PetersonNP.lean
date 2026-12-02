import DistributedAlgorithms.MutualExclusion.PetersonNP
import DistributedAlgorithms.MutualExclusion.ReturningUsers
import Mathlib.Tactic.FinCases

open DistributedAlgorithms.IOA
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.PetersonNP

-- Every population of at least two has size m + 2.
example {m : Nat} {U : Collection (signature m)} {s : Config U}
    (reach : Reachable (machine m) U s) (i j)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := lemma_10_15 reach i j hi hj

example {m} {U : Collection (PetersonNP.signature m)} {r : Path (Config U) (Label _)}
    (run : r.IsExecution (closed (machine m) U)) (k i j)
    (hi : At r k i = .critical) (hj : At r k j = .critical) : i = j :=
  lemma_10_15 (reachable_at run k) i j hi hj

example (m) (initialTurn : Level m → Fin (m+2)) :
    (∀ k, (machine m).varStart (.turn k) (initialTurn k)) ∧
    (∀ i, (machine m).varStart (.flag i) (0 : Fin (m+2))) :=
  ⟨fun _ => trivial, fun _ => rfl⟩

-- The open process accepts an input even mid-scan and changes only its PC.
example {m : Nat} (i : PetersonNP.Id m) (k : Level m) (S : Finset (PetersonNP.Id m)) :
    (machine m).port (i := i) (d := .input) .release
      ⟨.checkFlag, k, S⟩ ⟨.reset, k, S⟩ := rfl

namespace PetersonNPChecks

private abbrev users := returning (signature 1)

private def config (p q : PC 1) : Config users :=
  let loc := fun i : Fin 3 => if i = 0 then p else if i = 1 then q else .rem
  (⟨fun i => (loc i).encode, fun x => match x with
    | .turn _ => (0 : Fin 3)
    | .flag i => (loc i).flag⟩, fun i => ((loc i).region,true))

/-- Process 1 raises its flag after 0 has checked it. At the last read,
that flag is high and turn still names 0, but 0 completes its saved scan. -/
private def interleaving : Path (Config users) (Label (signature 1)) :=
  Path.ofList (config .rem .rem)
    [(⟨0,.port .input .tryEntry⟩, config (.setFlag 0) .rem),
     (⟨0,.access _ Access.setFlag⟩, config (.setTurn 0) .rem),
     (⟨0,.access _ (Access.setTurn 0)⟩, config (.checkFlag 0 {0}) .rem),
     (⟨0,.access _ (Access.checkFlag 1)⟩, config (.checkFlag 0 {1,0}) .rem),
     (⟨1,.port .input .tryEntry⟩, config (.checkFlag 0 {1,0}) (.setFlag 0)),
     (⟨1,.access _ Access.setFlag⟩, config (.checkFlag 0 {1,0}) (.setTurn 0)),
     (⟨0,.access _ (Access.checkFlag 2)⟩, config (.setFlag 1) (.setTurn 0))]

private theorem interleaving_legal : interleaving.IsExecution (closed (machine 1) users) := by
  constructor
  · exact ⟨⟨fun i => by fin_cases i <;> rfl, fun x => by
        cases x with | turn => trivial | flag i => fin_cases i <;> rfl⟩,
      fun i => by fin_cases i <;> rfl⟩
  intro k a t hit
  rcases k with _|_|_|_|_|_|_|k <;> cases hit
  all_goals
    refine ⟨⟨?_, fun j ne => ?_⟩, ?_, fun j ne => ?_⟩
    case refine_2 => fin_cases j <;> first | rfl | exact (ne rfl).elim
    case refine_3 => first | rfl | exact ⟨rfl,rfl,fun _ => rfl,by decide⟩
    case refine_4 => fin_cases j <;> first | rfl | exact (ne rfl).elim
  all_goals first
    | refine ⟨rfl,?_⟩
      funext x
      cases x with
      | turn => rfl
      | flag j => fin_cases j <;> rfl
    | refine ⟨?_,?_,?_⟩
      · first | rfl | exact ⟨0,rfl⟩ | exact ⟨0,_,rfl,by decide,by decide⟩
      · rfl
      · intro x ne
        cases x with
        | turn => rfl
        | flag j => fin_cases j <;> first | rfl | exact (ne rfl).elim

theorem split_scan : interleaving.IsExecution (closed (machine 1) users) ∧
    localPC (interleaving.stateAt 6) 0 = .checkFlag 0 {1,0} ∧
    flags (interleaving.stateAt 6) 1 = 1 ∧ turns (interleaving.stateAt 6) 0 = 0 ∧
    localPC (interleaving.stateAt 7) 0 = .setFlag 1 :=
  ⟨interleaving_legal,rfl,rfl,rfl,rfl⟩

#print axioms split_scan
end PetersonNPChecks

#check lemma_10_15
#check reachable_invariant
#check reachable_wellFormed
#check reachable_cyclic
#check reachable_competitor_flag
#check assertion_10_5_3
#check assertion_10_5_4
#check competitor_turn
#check assertion_10_5_5
#print axioms reachable_wellFormed
#print axioms reachable_cyclic
#print axioms reachable_invariant
#print axioms reachable_competitor_flag
#print axioms assertion_10_5_3
#print axioms assertion_10_5_4
#print axioms competitor_turn
#print axioms assertion_10_5_5
#print axioms lemma_10_15
