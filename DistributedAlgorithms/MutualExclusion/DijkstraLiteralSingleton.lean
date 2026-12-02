import DistributedAlgorithms.MutualExclusion.DijkstraTheorem
import DistributedAlgorithms.MutualExclusion.RetainingUser

/-! A concrete closed Chapter 9 execution witnessing failure of the literal
singleton in the same Solves interface as Theorem 10.6. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
open SharedMemory.LocalReplay (Op)

private abbrev U₁ := retaining (signature 1)
private abbrev A₁ := machine .literal 1

private def solo (p : PC 1) : Config U₁ :=
  (⟨fun _ => p,fun x => match x with | .turn => (0 : Fin 1) | .flag _ => p.flag⟩,
    fun _ => p.region)

def literalClosedEvents : List (MutualExclusion.Label (signature 1) × Config U₁) :=
  [ (⟨0,.port .input .tryEntry⟩,solo (.set1 false)),
    (⟨0,.access _ (Access.set1 (i := 0))⟩,solo .testTurn),
    (⟨0,.access _ (Access.readTurn (i := 0))⟩,solo .set2),
    (⟨0,.access _ (Access.set2 (i := 0))⟩,solo (.check {0})) ]

def literalClosedSingleton : ClosedRun U₁ := Path.ofList (solo .remainder) literalClosedEvents

private theorem soloRun : literalClosedSingleton.IsExecution (closed A₁ U₁) := by
  constructor
  · exact ⟨⟨fun _ => rfl,fun x => by cases x with | turn => trivial | flag => rfl⟩,fun _ => rfl⟩
  intro k a t ev
  have away {p q} (j : Fin 1) (h : j ≠ 0) : (solo q).1.proc j = (solo p).1.proc j :=
    (h (Subsingleton.elim j 0)).elim
  have usr {p q} (j : Fin 1) (h : j ≠ 0) : (solo q).2 j = (solo p).2 j :=
    (h (Subsingleton.elim j 0)).elim
  have flagFrame {p q : PC 1} (x : Register 1) (h : x ≠ .flag 0) :
      (solo q).1.heap x = (solo p).1.heap x := by
    cases x with
    | turn => rfl
    | flag j => exact (h (congrArg Register.flag (Subsingleton.elim j 0))).elim
  cases k with
  | zero =>
    cases ev
    exact ⟨⟨⟨rfl,rfl⟩,away⟩,⟨rfl,rfl,rfl⟩,usr⟩
  | succ k => cases k with
    | zero =>
      cases ev
      exact ⟨⟨⟨⟨false,rfl⟩,rfl,flagFrame⟩,away⟩,rfl,usr⟩
    | succ k => cases k with
      | zero =>
        cases ev
        exact ⟨⟨⟨rfl,rfl,fun x _ => by cases x <;> rfl⟩,away⟩,rfl,usr⟩
      | succ k => cases k with
        | zero =>
          cases ev
          exact ⟨⟨⟨rfl,rfl,flagFrame⟩,away⟩,rfl,usr⟩
        | succ k => simp [literalClosedSingleton,Path.ofList,literalClosedEvents,Word.ofList] at ev

/-- The retaining user has no private or input step at the trying endpoint.
Every process task at this endpoint would give a literal scan step. -/
theorem literal_closed_singleton_fair :
    literalClosedSingleton.IsFairExecution (tasks A₁ U₁) := by
  refine ⟨soloRun,(Path.fair_iff_of_finite _ _ (xs := literalClosedEvents) rfl).2 ?_⟩
  rintro ⟨i,b⟩ ⟨⟨j,op⟩,t,mem,st⟩
  obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
  cases b with
  | true =>
    have proj := (simulate_step (prefix_alignment (reachable_at soloRun 4)).1 st).1
    exact literal_singleton_terminal j ⟨_,_,owned_event op kind,proj⟩
  | false =>
    have user := st.2.1
    cases op with
    | port d a => cases d with
      | input => exact Region.noConfusion user.2.1
      | output => cases kind
    | user _ => exact user
    | _ => cases kind

theorem literal_singleton_not_solves : ¬ Solves (machine .literal 1) := by
  intro sol
  obtain ⟨k,le,j,t,act⟩ := sol.entryProgress U₁ _ (tasks_process ..) literalClosedSingleton
    literal_closed_singleton_fair 4 ⟨0,rfl⟩ (fun _ => Region.noConfusion)
  have noneAt := literalClosedSingleton.events.none_of_le (i := 4) rfl le
  rw [noneAt] at act
  contradiction

end DistributedAlgorithms.MutualExclusion.Dijkstra
