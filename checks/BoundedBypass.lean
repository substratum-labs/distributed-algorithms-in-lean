import DistributedAlgorithms.MutualExclusion.BoundedBypass
import DistributedAlgorithms.MutualExclusion.DijkstraTheorem
import DistributedAlgorithms.MutualExclusion.RetainingUser
import Mathlib.Tactic.FinCases

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.LocalReplay (Signature)
open DistributedAlgorithms.MutualExclusion

namespace BoundedBypassChecks

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {P : TaskPartition (closed A U)}

/-- Expand both service clauses down to the event and its successor. -/
example (sol : Solves A) (classes : ProcessTasks P) {k : Nat} (bound : BoundedBypass A U k)
    (exitService : ∀ r, r.IsFairExecution P → IndividualService r .done)
    {r} (fair : r.IsFairExecution P) :
    (HoldersReturn r → ∀ s i, At r s i = .trying →
      ∃ l ≥ s, ∃ t, r.events.get? l = some (⟨i,.port .output .grant⟩,t)) ∧
    (∀ s i, At r s i = .exit →
      ∃ l ≥ s, ∃ t, r.events.get? l = some (⟨i,.port .output .done⟩,t)) :=
  theorem_10_8 sol classes bound exitService r fair

/-- Count distinct grants to one peer in a finite interval after a controlled
step. Repeated entries by that same peer occupy different event positions. -/
example {r : Path (Config U) (Label M)} (run : r.IsExecution (closed A U))
    {k s e i j a t} (bound : BoundedBypass A U k) (ne : j ≠ i)
    (start : r.events.get? s = some (a,t)) (own : Owned i a)
    (trying : ∀ m, s ≤ m → m ≤ e → At r m i = .trying) (se : s ≤ e)
    (hits : Finset Nat) (grants : ∀ l ∈ hits, s < l ∧ l ≤ e ∧ ReplyAt r l j .grant) :
    hits.card ≤ k := by
  have sub : (hits : Set Nat) ⊆ bypasses r s i j := by
    intro l hl
    obtain ⟨after,before,grant⟩ := grants l hl
    exact ⟨after,fun m hm ml => trying m hm.le (ml.trans before),grant⟩
  have cap := bound r run s i ⟨trying s le_rfl se,a,t,start,own⟩ j ne
  simpa using (Set.encard_le_encard sub).trans cap

/-- Padding a completed execution cannot satisfy either service obligation. -/
example {r : Path (Config U) (Label M)} {xs} (finite : r.events = Word.ofList xs)
    {b : Reply} (served : IndividualService r b) (i) : At r xs.length i ≠ b.source := by
  intro pending
  obtain ⟨l,le,t,he⟩ := served xs.length i pending
  simp [finite,Word.ofList,le] at he

section TwoProcesses
open Dijkstra (signature machine PC Access Register)

private abbrev users := retaining (signature 2)
private abbrev alg := machine .literal 2

private def config (p q : PC 2) : Config users :=
  (⟨fun i => if i = 0 then p else q, fun x => match x with
    | .turn => (1 : Fin 2)
    | .flag i => if i = 0 then p.flag else q.flag⟩,
   fun i => if i = 0 then p.region else q.region)

/-- User 0 requests first. Process 1 sees its own turn, scans user 0's
still-clear flag, and grants before process 0 takes any controlled step. -/
private def earlyGrant : Path (Config users) (Label (signature 2)) :=
  let waiting := config (.set1 false)
  Path.ofList (config .remainder .remainder)
    [(⟨0,.port .input .tryEntry⟩,waiting .remainder),
     (⟨1,.port .input .tryEntry⟩,waiting (.set1 false)),
     (⟨1,.access _ Access.set1⟩,waiting .testTurn),
     (⟨1,.access _ Access.readTurn⟩,waiting .set2),
     (⟨1,.access _ Access.set2⟩,waiting (.check {1})),
     (⟨1,.access _ (Access.scan 0)⟩,waiting .leaveTry),
     (⟨1,.port .output .grant⟩,waiting .critical)]

private theorem earlyGrant_legal : earlyGrant.IsExecution (closed alg users) := by
  constructor
  · exact ⟨⟨fun i => by fin_cases i <;> rfl,fun x => by
             cases x with | turn => trivial | flag i => fin_cases i <;> rfl⟩,
           fun i => by fin_cases i <;> rfl⟩
  intro m a t he
  have away {F : Fin 2 → Prop} (h : F 0) : ∀ j, j ≠ 1 → F j := by
    intro j ne
    fin_cases j <;> first | exact h | exact (ne rfl).elim
  have away' {F : Fin 2 → Prop} (h : F 1) : ∀ j, j ≠ 0 → F j := by
    intro j ne
    fin_cases j <;> first | exact h | exact (ne rfl).elim
  have frame {p q : PC 2} (x : Register 2) (ne : x ≠ .flag 1) :
      (config (.set1 false) q).1.heap x = (config (.set1 false) p).1.heap x := by
    cases x with
    | turn => rfl
    | flag j => fin_cases j <;> first | rfl | exact (ne rfl).elim
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  all_goals try (cases he)
  · exact ⟨⟨⟨rfl,rfl⟩,away' rfl⟩,⟨rfl,rfl,rfl⟩,away' rfl⟩
  · exact ⟨⟨⟨rfl,rfl⟩,away rfl⟩,⟨rfl,rfl,rfl⟩,away rfl⟩
  · exact ⟨⟨⟨⟨false,rfl⟩,rfl,frame⟩,away rfl⟩,rfl,away rfl⟩
  · exact ⟨⟨⟨rfl,rfl,fun _ _ => rfl⟩,away rfl⟩,rfl,away rfl⟩
  · exact ⟨⟨⟨rfl,rfl,frame⟩,away rfl⟩,rfl,away rfl⟩
  · refine ⟨⟨⟨⟨{1},rfl,by decide⟩,?_,fun _ _ => rfl⟩,away rfl⟩,rfl,away rfl⟩
    change (PC.leaveTry, Dijkstra.Flag.zero) =
      (Access.scan (i := (1 : Fin 2)) 0).result .literal (.check {1}) .zero
    decide
  · exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,away rfl⟩,rfl,away rfl⟩

/-- The peer grant lies inside the request-based interval. Through the end
of the same legal prefix the printed rule has no start for process 0. -/
example : Solves alg ∧ earlyGrant.IsExecution (closed alg users) ∧
    (∀ m, 1 ≤ m → m ≤ 7 → At earlyGrant m 0 = .trying) ∧
    ReplyAt earlyGrant 6 1 .grant ∧ (∀ s, ¬ TryingStep earlyGrant s 0) := by
  refine ⟨Dijkstra.literal_theorem_10_6 (by decide),earlyGrant_legal,?_,⟨_,rfl⟩,?_⟩
  · intro m lo hi
    have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases this with h|h|h|h|h|h|h <;> subst m <;> rfl
  · rintro s ⟨_,a,t,he,own⟩
    rcases s with _ | _ | _ | _ | _ | _ | _ | s
    all_goals cases he
    all_goals first | exact (by decide : (1 : Fin 2) ≠ 0) own.1 | cases own.2

end TwoProcesses

#print axioms DistributedAlgorithms.MutualExclusion.eventually_trying_step
#print axioms DistributedAlgorithms.MutualExclusion.grants_during_persistent_try
#print axioms DistributedAlgorithms.MutualExclusion.trying_service_of_bounded_bypass
#print axioms DistributedAlgorithms.MutualExclusion.theorem_10_8
#print axioms earlyGrant_legal

end BoundedBypassChecks
