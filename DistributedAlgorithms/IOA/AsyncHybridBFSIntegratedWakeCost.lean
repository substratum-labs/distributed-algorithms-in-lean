import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedSteps

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

omit [DecidableEq Node] in
def countsWake (e : Edge) : Act Node Edge → Bool
  | .send d (.work (.wake _)) => decide (d = e)
  | _ => false

def wakeBudget (s : LocalState Edge) (e : Edge) : Nat :=
  (if s.search.started then 0 else 1) + (if s.wakePending e then 1 else 0)

omit [DecidableEq Edge] in
private theorem activation_wake_budget (i : Node) (s : LocalState Edge) (e : Edge) :
    wakeBudget (activate G b old i s) e ≤ wakeBudget s e := by
  by_cases oldStart : s.search.started = true
  · simp [activate,oldStart]
  · unfold activate
    rw [ite_eq_right oldStart]
    cases wakes : s.wakePending e <;>
      cases allows : s.oldChildren e <;>
      simp [wakeBudget,DelayedSeed.activate,oldStart,wakes,allows]

private theorem received_wake_budget {i : Node} {s : LocalState Edge} {d e : Edge} (job : Job) :
    wakeBudget (receiveWork G root b old parents i d job s) e ≤ wakeBudget s e := by
  unfold receiveWork
  split
  · exact le_rfl
  · have performBound : wakeBudget (perform G b old parents i d job s) e ≤ wakeBudget s e := by
      cases job with
      | search | register => exact le_rfl
      | wake tag =>
        change wakeBudget (if tag = b.base ∧ parents i = some d then activate G b old i s else s) e ≤ _
        split
        · exact activation_wake_budget i s e
        · exact le_rfl
    unfold engageOrAck
    split <;> exact performBound

private theorem local_wake_budget {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (e : Edge) :
    wakeBudget t e + (if countsWake e a then 1 else 0) ≤ wakeBudget s e := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact le_rfl
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact le_rfl
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact activation_wake_budget i s e
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      exact le_rfl
  | receive d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact le_rfl
    | work job =>
      obtain ⟨_,rfl⟩ := move
      exact received_wake_budget job
  | send d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact le_rfl
    | work job =>
      cases job with
      | search | register =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact le_rfl
      | wake tag =>
        obtain ⟨_,_,_,queued,_,rfl⟩ := move
        by_cases here : d = e
        · subst d
          simp [wakeBudget,queued,countsWake]
        · simp [wakeBudget,countsWake,here,Function.update_of_ne (Ne.symm here)]

omit [DecidableEq Node] in
def wakeSendsOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  Word.rank fun n => (r.events.get? n).elim false (fun event => countsWake e event.1)

/-- Each oriented port sends at most one wake in an initialized block.
Counting uses actual sends, including those whose receivers have not yet started. -/
theorem actual_wake_cost {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (e : Edge) (n : Nat) :
    wakeSendsOn r e n + wakeBudget (node (r.stateAt n) (G.source e)) e ≤ 1 := by
  induction n with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = makeInitial G old parents (G.source e) :=
      run.1 (.inl _)
    simp [wakeSendsOn,Word.rank,initial,wakeBudget,makeInitial]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [wakeSendsOn,Word.rank,hit,Path.stateAt] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      have count : wakeSendsOn r e (n+1) = wakeSendsOn r e n + (if countsWake e a then 1 else 0) := by
        simp [wakeSendsOn,Word.rank,hit]
      have spends : wakeBudget (node t (G.source e)) e + (if countsWake e a then 1 else 0) ≤
          wakeBudget (node (r.stateAt n) (G.source e)) e := by
        by_cases source : actor G a = G.source e
        · have action := actor_step move
          rw [source] at action
          exact local_wake_budget action e
        · rw [other_endpoint move source]
          have other : countsWake e a = false := by
            cases a with
            | send d frame =>
              cases frame with
              | acknowledgment => rfl
              | work job =>
                cases job with
                | search | register => rfl
                | wake tag =>
                  have off : d ≠ e := fun same => source (same ▸ rfl)
                  simp [countsWake,off]
            | invoke | respond | stop | internal | receive => rfl
          simp [other]
      rw [count]
      omega

end DistributedAlgorithms.HybridBFS.Integrated

