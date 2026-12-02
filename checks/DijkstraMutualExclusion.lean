import DistributedAlgorithms.MutualExclusion.DijkstraLiteralSingleton

open DistributedAlgorithms
open DistributedAlgorithms.IOA
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Dijkstra

namespace DijkstraChecks
variable {n : Nat} [NeZero n] {c : Convention} {U : Collection (signature n)}

/-- Every participant can be the initial turn, independently of its index. -/
example (owner : Fin n) : (machine c n).varStart Register.turn owner ∧
    ∀ i, (machine c n).varStart (.flag i) Flag.zero := ⟨trivial,fun _ => rfl⟩

/-- Even when the new turn's flag is positive, a cached zero authorizes a
write. The write goes straight to set2 and replaces the intervening turn. -/
example {i current cached : Fin n} {f : Fin n → Flag} (free : f cached = .zero)
    (busy : f current ≠ .zero) :
    cached ≠ current ∧
    Move c i current f (.testFlag cached) (.readFlag cached) .setTurn current ∧
    Move c i current f .setTurn .writeTurn .set2 i :=
  ⟨fun eq => busy (eq ▸ free),.free cached free,.claim⟩

/-- Two different fresh registers are both enabled. Reading either register
uses just its own value. A collision drops S while the flag remains 2. -/
example {i a b : Fin n} {S : Finset (Fin n)} (ha : a ∉ S) (hb : b ∉ S)
    (different : a ≠ b) :
    (Access.scan (i := i) a).ready (.check S) ∧ (Access.scan (i := i) b).ready (.check S) ∧
    (Access.scan (i := i) a).result c (.check S) .one = (.check (insert a S),.one) ∧
    (Access.scan (i := i) b).result c (.check S) .two = (.set1 true,.two) ∧
    (PC.set1 (n := n) true).seen = ∅ ∧ (PC.set1 (n := n) true).flag = .two := by
  have left : insert a S ≠ Finset.univ := by
    intro full
    have mem : b ∈ insert a S := full ▸ Finset.mem_univ b
    simp [different.symm,hb] at mem
  exact ⟨⟨S,rfl,ha⟩,⟨S,rfl,hb⟩,by simp [Access.result,PC.seen,left],rfl,rfl,rfl⟩

/-- The two closed protocols agree on every individual step when peers exist,
including steps with arbitrary users and unreachable prestates. -/
example (peers : 2 ≤ n) (s t : Config U) (a) :
    (closed (machine .literal n) U).step s a t ↔ (closed (machine .vacuous n) U).step s a t := by
  rw [machine_eq_with_peers peers]

/-- At one participant, the register write itself has different poststates. -/
example : (Access.set2 (i := (0 : Fin 1))).result .literal .set2 .one = (.check {0},.two) ∧
    (Access.set2 (i := (0 : Fin 1))).result .vacuous .set2 .one = (.leaveTry,.two) := ⟨rfl,rfl⟩

/-- Safety accepts an arbitrary reachable prefix, including a literal singleton. -/
example {s : Config U} (reach : Reachable (machine c n) U s) {i j} (ne : i ≠ j)
    (holder : regionAt U s i = .critical) : regionAt U s j ≠ .critical :=
  fun h => ne (reachable_mutex reach holder h)

/-- Neither progress conclusion demands a grant to the actor that witnesses
trying, or an exit input from an actor that holds the resource. -/
example (peers : 2 ≤ n) {P : TaskPartition (closed (machine .literal n) U)}
    (tasks : ProcessTasks P) {r} (fair : r.IsFairExecution P) (k) :
    ((∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, MutualExclusion.Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, MutualExclusion.Emits r l .done) :=
  ⟨(literal_theorem_10_6 peers).entryProgress U P tasks r fair k,
   (literal_theorem_10_6 peers).exitProgress U P tasks r fair k⟩

/-- The closed execution may contain arbitrarily scheduled private user
steps. Weak fairness is needed only for the n process classes. -/
example (ok : ScanOK c n) {r : ClosedRun U} (legal : r.IsExecution (closed (machine c n) U))
    (fair : ProcessFair c r) (k i) (trying : At r k i = .trying)
    (clear : ∀ j, At r k j ≠ .critical) : ∃ l ≥ k, MutualExclusion.Emits r l .grant :=
  (global_progress ok legal fair k).1 ⟨i,trying⟩ clear

example : (¬ Solves (machine .literal 1)) ∧ Solves (machine .vacuous 1) :=
  ⟨literal_singleton_not_solves,vacuous_theorem_10_6⟩

/-- A well-formed user can withhold its exit forever on a fair completed run. -/
example : ∃ r : ClosedRun (retaining (signature 1)), ∃ xs,
    r.IsFairExecution (tasks (machine .vacuous 1) (retaining (signature 1))) ∧
    r.events = Word.ofList xs ∧ At r xs.length 0 = .critical :=
  fair_terminal_holder vacuous_theorem_10_6

#print axioms global_progress
#print axioms reachable_cyclic
#print axioms reachable_mutex
#print axioms literal_theorem_10_6
#print axioms vacuous_theorem_10_6
#print axioms machine_eq_with_peers
#print axioms literal_singleton_counterexample
#print axioms literal_closed_singleton_fair
#print axioms literal_singleton_not_solves

end DijkstraChecks
