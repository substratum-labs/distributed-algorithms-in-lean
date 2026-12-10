import DistributedAlgorithms.IOA.AsyncLCRLiveness
import DistributedAlgorithms.IOA.AsyncLCRMessages
import DistributedAlgorithms.IOA.AsyncLCRTime
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace DistributedAlgorithms.AsyncLCR.Checks

open IOA

def idOne (_ : Fin 1) : Nat := 7

def config (pending : List Nat) (state : Status) (inFlight : List Nat) : Config 1
  | .inl _ => ⟨pending, state⟩
  | .inr _ => inFlight

/-- The single process sends to itself through a real queued link. -/
def oneLoop : Path (Config 1) (Act 1) := Path.ofList (config [7] .searching []) [
  (.send 0 7, config [] .searching [7]),
  (.receive 0 7, config [] .chosen []),
  (.respond 0 (), config [] .reported [])]

private theorem present {a : Act 1} {c : PointToPoint.Component (Fin 1) (Fin 1)}
    (h : (PointToPoint.family (endpoints idOne) c).role a ≠ .absent) :
    (network idOne).role a ≠ .absent :=
  fun absent => h ((familyRole_absent_iff (PointToPoint.family (endpoints idOne)) a).1 absent c)

theorem oneLoop_execution : oneLoop.IsExecution (network idOne) := by
  refine ⟨?_, ?_⟩
  · intro c
    cases c <;> rfl
  intro k a s hit
  rcases k with _ | _ | _ | k
  · cases hit
    refine ⟨present (c := .inl 0) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      rw [Fin.eq_zero i]
      exact ⟨rfl, by decide, rfl, rfl⟩
    | inr e =>
      rw [Fin.eq_zero e]
      exact ⟨(.send, 7), rfl, rfl⟩
  · cases hit
    refine ⟨present (c := .inr 0) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      rw [Fin.eq_zero i]
      exact ⟨rfl, rfl⟩
    | inr e =>
      rw [Fin.eq_zero e]
      exact ⟨(.receive, 7), rfl, rfl, rfl⟩
  · cases hit
    refine ⟨present (c := .inl 0) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      rw [Fin.eq_zero i]
      exact ⟨rfl, rfl, rfl⟩
    | inr e => rfl
  · cases hit

theorem oneLoop_fair : oneLoop.IsFairExecution (tasks idOne) := by
  refine ⟨oneLoop_execution, ?_⟩
  apply (oneLoop.fair_iff_of_finite (tasks idOne) rfl).2
  rintro ⟨c,task⟩ enabled
  have localEnabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints idOne))
    (PointToPoint.localTasks (endpoints idOne) (processTasks idOne)) _ c task).1 enabled
  cases c with
  | inl i =>
    change Bool at task
    rcases localEnabled with ⟨a,t,member,move⟩
    change (processTasks idOne i).member task a at member
    change localStep idOne i ⟨[], .reported⟩ a t at move
    cases a <;> simp [processTasks] at member
    · exact Status.noConfusion move.2.1
    · cases move.2.2.1
  | inr e =>
    change Unit at task
    cases task
    obtain ⟨a,t,⟨v,dec⟩,⟨port,decode,step⟩⟩ := localEnabled
    rw [dec] at decode
    cases Option.some.inj decode
    have empty : ([] : List Nat) = v :: t := ReliableFIFO.step_receive step
    cases empty

example : NoStops oneLoop := by
  intro k i t
  rcases k with _ | _ | _ | k <;> intro hit <;> cases hit

example : ∃ k, AnnounceAt oneLoop 0 k :=
  maximum_eventually_announces (fun {i j} _ => Subsingleton.elim i j) oneLoop_fair
    (by intro k i t; rcases k with _ | _ | _ | k <;> intro hit <;> cases hit)
    (by intro j; rfl)

example (k : Nat) : PointToPoint.sendCount oneLoop k ≤ 1 :=
  sends_le_triangular (fun {i j} _ => Subsingleton.elim i j) oneLoop_execution k

example : PointToPoint.sendCount oneLoop 3 = 1 := rfl

open scoped NNReal

private def tick : Duration := ⟨1, zero_lt_one⟩
private def cap : Duration := ⟨1+1, add_pos zero_lt_one zero_lt_one⟩

private def allBounds (_ : (tasks idOne).Task) : Option Duration := some cap

/-- This finite fair execution admits an actual clock with the stated bounds. -/
theorem oneLoop_clock : Nonempty (Path.Clock oneLoop_fair allBounds) := by
  let localFinite : ∀ c, Fintype ((PointToPoint.localTasks
      (endpoints idOne) (processTasks idOne) c).Task) := fun c => by
    cases c
    · exact inferInstanceAs (Fintype Bool)
    · exact inferInstanceAs (Fintype Unit)
  let : Fintype (tasks idOne).Task := inferInstanceAs
    (Fintype ((c : PointToPoint.Component (Fin 1) (Fin 1)) ×
      (PointToPoint.localTasks (endpoints idOne) (processTasks idOne) c).Task))
  apply Path.clock_nonempty_of_finite_tasks oneLoop_fair allBounds tick
  intro c b fits
  have eq := Option.some.inj fits
  rw [← eq]
  exact le_rfl

example : ∃ time : Path.Clock oneLoop_fair allBounds,
    ∃ j, AnnounceAt oneLoop 0 j ∧ time.val (j+1) ≤ cap.val + cap.val + cap.val := by
  obtain ⟨clock⟩ := oneLoop_clock
  refine ⟨clock, ?_⟩
  have due := maximum_announces_by (fun {i j} _ => Subsingleton.elim i j) oneLoop_fair
    (by intro k i t; rcases k with _ | _ | _ | k <;> intro hit <;> cases hit)
    (top := 0) (by intro j; rfl) clock.property
      (l := cap) (d := cap) (fun _ => rfl) (fun _ => rfl) rfl
  simpa using due

#print axioms announces_maximum
#print axioms announce_once
#print axioms pending_eventually_sent
#print axioms maximum_eventually_announces
#print axioms oneLoop_fair
#print axioms sends_le_triangular
#print axioms eventually_no_sends
#print axioms sends_ordered
#print axioms event_deadlines
#print axioms maximum_announces_by
#print axioms oneLoop_clock

end DistributedAlgorithms.AsyncLCR.Checks
