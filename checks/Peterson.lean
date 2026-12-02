import DistributedAlgorithms.MutualExclusion.PetersonTheorem
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open DistributedAlgorithms DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Peterson

example : Solves machine ∧ LockoutFree (tasks machine cyclicUsers) := theorem_10_13

example (U : Collection signature) : BoundedBypass machine U 2 := lemma_10_12 U

example (owner : Fin 2) : machine.varStart Register.turn owner ∧
    ∀ i, machine.varStart (.flag i) false := ⟨trivial, fun _ => rfl⟩

-- The peer can write turn between these two reads.
example : (Access.checkFlag (i := 0)).result true = (.checkTurn, true) ∧
    (Access.setTurn (i := 1)).result 0 = (.checkFlag, 1) ∧
    (Access.checkTurn (i := 0)).result 1 = (.leaveTry, 1) := ⟨rfl, rfl, rfl⟩

namespace PetersonChecks

private def config (p q : PC) (o : Fin 2) : Config cyclicUsers :=
  (⟨fun i => if i = 0 then p else q, fun x => match x with
    | .turn => o
    | .flag i => if i = 0 then p.flag else q.flag⟩,
   fun i => if i = 0 then p.region else q.region)

/-- Process 1 passes its first flag test before process 0 raises its flag.
On its second entry, 1 reads the raised flag. Process 0 writes turn between
1's two reads, allowing 1 to pass its separate turn test. -/
private def twoBypasses (initialTurn : Fin 2) : Run cyclicUsers :=
  Path.ofList (config .rem .rem initialTurn)
    [(⟨1,.port .input .tryEntry⟩, config .rem .setFlag initialTurn),
     (⟨1,.access _ Access.setFlag⟩, config .rem .setTurn initialTurn),
     (⟨1,.access _ Access.setTurn⟩, config .rem .checkFlag 1),
     (⟨1,.access _ Access.checkFlag⟩, config .rem .leaveTry 1),
     (⟨0,.port .input .tryEntry⟩, config .setFlag .leaveTry 1),
     (⟨0,.access _ Access.setFlag⟩, config .setTurn .leaveTry 1),
     (⟨1,.port .output .grant⟩, config .setTurn .critical 1),
     (⟨1,.port .input .release⟩, config .setTurn .reset 1),
     (⟨1,.access _ Access.reset⟩, config .setTurn .leaveExit 1),
     (⟨1,.port .output .done⟩, config .setTurn .rem 1),
     (⟨1,.port .input .tryEntry⟩, config .setTurn .setFlag 1),
     (⟨1,.access _ Access.setFlag⟩, config .setTurn .setTurn 1),
     (⟨1,.access _ Access.setTurn⟩, config .setTurn .checkFlag 1),
     (⟨1,.access _ Access.checkFlag⟩, config .setTurn .checkTurn 1),
     (⟨0,.access _ Access.setTurn⟩, config .checkFlag .checkTurn 0),
     (⟨1,.access _ Access.checkTurn⟩, config .checkFlag .leaveTry 0),
     (⟨1,.port .output .grant⟩, config .checkFlag .critical 0)]

private theorem twoBypasses_legal (o : Fin 2) :
    (twoBypasses o).IsExecution (closed machine cyclicUsers) := by
  constructor
  · exact ⟨⟨fun i => by fin_cases i <;> rfl, fun x => by
        cases x with | turn => trivial | flag i => fin_cases i <;> rfl⟩,
      fun i => by fin_cases i <;> rfl⟩
  intro k a t he
  have elsewhere {i : Fin 2} {P : Fin 2 → Prop} (h : P (peer i)) :
      ∀ j, j ≠ i → P j := fun _ ne => eq_peer ne ▸ h
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|k
  all_goals cases he
  all_goals refine ⟨⟨?_,elsewhere rfl⟩,?_,elsewhere rfl⟩
  all_goals first
    | exact rfl
    | exact ⟨rfl,rfl⟩
    | exact ⟨⟨rfl,rfl⟩,rfl⟩
    | refine ⟨rfl,rfl,?_⟩
      intro x ne
      cases x with
      | turn => first | rfl | exact (ne rfl).elim
      | flag j => fin_cases j <;> first | rfl | exact (ne rfl).elim

/-- Both grants are counted strictly after the waiter's first controlled
trying step, for either initial value of turn. -/
example (o : Fin 2) : (twoBypasses o).IsExecution (closed machine cyclicUsers) ∧
    TryingStep (twoBypasses o) 5 0 ∧
    6 ∈ bypasses (twoBypasses o) 5 0 1 ∧ 16 ∈ bypasses (twoBypasses o) 5 0 1 := by
  have waiting : ∀ m, 5 < m → m ≤ 16 → At (twoBypasses o) m 0 = .trying := by
    intro m lo hi
    interval_cases m <;> rfl
  exact ⟨twoBypasses_legal o,⟨rfl,⟨0,.access _ Access.setFlag⟩,_,rfl,rfl,rfl⟩,
    ⟨by decide,fun m lo hi => waiting m lo (by omega),_,rfl⟩,
    ⟨by decide,waiting,_,rfl⟩⟩

/-- A legal prefix reaches a peer grant with the original requester still
waiting. The peer grant does not close the original request. -/
example (o : Fin 2) : (twoBypasses o).IsExecution (closed machine cyclicUsers) ∧
    RequestAt (twoBypasses o) 4 0 .tryEntry ∧
    ReplyAt (twoBypasses o) 16 1 .grant ∧
    At (twoBypasses o) 17 0 = .trying ∧
    ¬ ReplyAt (twoBypasses o) 16 0 .grant := by
  exact ⟨twoBypasses_legal o, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, fun ⟨_, he⟩ => by cases he⟩

#print axioms twoBypasses_legal
end PetersonChecks

#print axioms reachable_cyclic
#print axioms reachable_mutex
#print axioms assertion_10_5_1
#print axioms assertion_10_5_2
#print axioms lemma_10_11
#print axioms lemma_10_12
#print axioms individual_exit
#print axioms theorem_10_13
