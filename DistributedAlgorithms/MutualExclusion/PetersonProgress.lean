import DistributedAlgorithms.MutualExclusion.PetersonFair
import DistributedAlgorithms.MutualExclusion.DijkstraFair

/-! Lynch, Lemma 10.11. Process fairness includes finite fair words. -/
namespace DistributedAlgorithms.MutualExclusion.Peterson
open IOA

variable {U : Collection signature} {P : TaskPartition (closed machine U)} {r : Run U}

/-- Before the next instruction of i, its location is fixed. A continuously
active location therefore gets an actual instruction, even with a holder. -/
theorem eventually_at_location (classes : ProcessTasks P) (fair : r.IsFairExecution P)
    (k i) (p : PC) (hp : (now r k i).own = p) (on : Active p.region) :
    ∃ l ≥ k, (now r l i).own = p ∧ InstructionAt r l i := by
  by_contra denied
  have fixed (l) (hl : k ≤ l) : (now r l i).own = p := by
    induction hl with
    | refl => exact hp
    | @step m hm ih =>
      rcases clock_step fair.1 m i with same | act | other
      · rw [same,ih]
      · exact (denied ⟨m,hm,ih,act⟩).elim
      · rw [other.peer_post]; exact ih
  obtain ⟨l,hl,act⟩ := scheduled classes fair (k := k) (i := i)
    (fun l hl => by rw [fixed l hl]; exact on)
  exact denied ⟨l,hl,fixed l hl,act⟩

theorem individual_exit (classes : ProcessTasks P) (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  intro k i waiting
  rw [region_now fair.1] at waiting
  have finish (l) (le : k ≤ l) (hp : (now r l i).own = .leaveExit) :
      ∃ m ≥ k, ReplyAt r m i .done := by
    obtain ⟨m,hm,p,act⟩ := eventually_at_location classes fair l i _ hp (Or.inr rfl)
    exact ⟨m,le.trans hm,act.done p⟩
  have exits (p : PC) : p.region = .exit → p = .reset ∨ p = .leaveExit := by cases p <;> decide
  rcases exits _ waiting with reset | leaveExit
  · obtain ⟨l,hl,p,act⟩ := eventually_at_location classes fair k i _ reset (Or.inr rfl)
    exact finish (l+1) (by omega) (by rw [act.post]; simp [View.advance,p])
  · exact finish k le_rfl leaveExit

/-- Without grants, the coarse rank decreases at every change of stage.
The two polling locations share a stage. -/
private def stage : PC → Nat
  | .critical => 8 | .reset => 7 | .leaveExit => 6 | .rem => 5
  | .setFlag => 4 | .setTurn => 3 | .checkFlag | .checkTurn => 2 | .leaveTry => 1

/-- A blocked poller may alternate reads indefinitely. For an unblocked
poller, count the remaining reads before a successful test. -/
private def reads (v : View) : Nat :=
  if v.mine && v.other.flag then 0 else
  match v.own with
  | .checkFlag => if v.mine then 1 else 2
  | .checkTurn => if v.mine then 2 else 1
  | _ => 0

private def rank (v : View) := 5 * (stage v.own + stage v.other) + reads v + reads v.swap

private theorem rank_swap (v : View) : rank v.swap = rank v := by
  unfold rank
  rw [View.swap_swap]
  change 5 * (stage v.other + stage v.own) + _ + _ = _
  omega

private def eligible (v : View) : Bool :=
  match v.own with
  | .critical | .rem => false
  | .checkFlag | .checkTurn => !(v.mine && v.other.flag)
  | _ => true

private theorem eligible_active (v : View) (yes : eligible v) : Active v.own.region := by
  cases hp : v.own <;> simp_all [eligible,PC.region,Active]

/-- With no holder, either the original contender can advance or its
flagged peer can. An exiting peer qualifies until it clears its flag. -/
private theorem contender (v : View) :
    v.own.region = .trying → v.other ≠ .critical → eligible v ∨ eligible v.swap := by
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;> decide

/-- Only the blocked polling loop can advance at equal rank. Its reads
preserve the other process's eligibility. These are single-instruction
properties, independent of any bound on the length of an execution. -/
private theorem rank_instruction (v : View) :
    v.own ≠ .leaveTry →
    rank v.advance ≤ rank v ∧ (rank v.advance = rank v →
      eligible v = false ∧ eligible v.advance.swap = eligible v.swap) := by
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;> decide

private theorem no_grant_pc {k i} (no : ¬ Emits r k .grant) (act : InstructionAt r k i) :
    (now r k i).own ≠ .leaveTry := fun hp => no ⟨i,act.grant hp⟩

private theorem nonincreasing (run : r.IsExecution (closed machine U)) {k}
    (no : ¬ Emits r k .grant) (i) : rank (now r (k+1) i) ≤ rank (now r k i) := by
  rcases clock_step run k i with same | act | other
  · rw [same]
  · rw [act.post]; exact (rank_instruction _ (no_grant_pc no act)).1
  · have h := (rank_instruction _ (no_grant_pc no other)).1
    rw [other.peer_post,rank_swap,← rank_swap (now r k i)]
    simpa only [now,view_peer] using h

theorem entry_progress (classes : ProcessTasks P) (fair : r.IsFairExecution P) {k}
    (someTry : ∃ i, At r k i = .trying) (empty : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  obtain ⟨i,trying⟩ := someTry
  by_contra! never
  have pending (l) (hl : k ≤ l) : (now r l i).own.region = .trying ∧
      (now r l i).other ≠ .critical := by
    induction hl with
    | refl =>
      refine ⟨(region_now fair.1 k i).symm.trans trying,fun hp => empty (peer i) ?_⟩
      rw [region_now fair.1]; change (now r k i).other.region = _; rw [hp]; rfl
    | @step m hm ih =>
      rcases clock_step fair.1 m i with same | act | other
      · rwa [same]
      · rw [act.post]
        refine ⟨?_,ih.2⟩
        have advance (v : View) : v.own.region = .trying → v.own ≠ .leaveTry →
            v.advance.own.region = .trying := by
          obtain ⟨p,q,b⟩ := v
          cases p <;> cases b <;> cases h : q.flag <;> simp [View.advance,PC.region,h]
        exact advance _ ih.1 (no_grant_pc (never m hm) act)
      · rw [other.peer_post]
        refine ⟨ih.1,?_⟩
        have clear (v : View) : v.own ≠ .leaveTry → v.advance.own ≠ .critical := by
          obtain ⟨p,q,b⟩ := v
          cases p <;> cases b <;> cases h : q.flag <;> simp [View.advance,h]
        exact clear _ (no_grant_pc (never m hm) other)
  obtain ⟨value,b,stable⟩ := Dijkstra.rank_constant (fun l => rank (now r l i))
    ⟨k,fun l hl => nonincreasing fair.1 (never l hl) i⟩
  let start := max k b
  have ks : k ≤ start := le_max_left ..
  have bs : b ≤ start := le_max_right ..
  have chooseActor : ∃ j, eligible (now r start j) ∧ ∀ l ≥ start, rank (now r l j) = value := by
    rcases contender _ (pending start ks).1 (pending start ks).2 with own | peerOn
    · exact ⟨i,own,fun l hl => stable l (bs.trans hl)⟩
    · exact ⟨peer i,by simpa only [now,view_peer] using peerOn,fun l hl => by
        rw [now,view_peer,rank_swap]; exact stable l (bs.trans hl)⟩
  obtain ⟨j,on,fixed⟩ := chooseActor
  have always (l) (hl : start ≤ l) : eligible (now r l j) := by
    induction hl with
    | refl => exact on
    | @step m hm ih =>
      have eq := (fixed (m+1) (Nat.le_succ_of_le hm)).trans (fixed m hm).symm
      rcases clock_step fair.1 m j with same | act | other
      · rwa [same]
      · rw [act.post] at eq
        have off := ((rank_instruction _ (no_grant_pc (never m (ks.trans hm)) act)).2 eq).1
        simp [off] at ih
      · have facts := (rank_instruction _ (no_grant_pc (never m (ks.trans hm)) other)).2
        simp only [now,view_peer] at facts
        rw [other.peer_post,rank_swap,← rank_swap (now r m j)] at eq
        rw [other.peer_post,(facts eq).2,View.swap_swap]
        exact ih
  obtain ⟨l,hl,act⟩ := scheduled classes fair (fun l hl => eligible_active _ (always l hl))
  have eq := (fixed (l+1) (Nat.le_succ_of_le hl)).trans (fixed l hl).symm
  rw [act.post] at eq
  have off := ((rank_instruction _ (no_grant_pc (never l (ks.trans hl)) act)).2 eq).1
  exact Bool.noConfusion ((always l hl).symm.trans off)

theorem lemma_10_11 (classes : ProcessTasks P) (fair : r.IsFairExecution P) (k) :
    ((∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) → ∃ l ≥ k, Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done) := by
  refine ⟨entry_progress classes fair,?_⟩
  rintro ⟨i,waiting⟩
  obtain ⟨l,hl,out⟩ := individual_exit classes fair k i waiting
  exact ⟨l,hl,i,out⟩

theorem solves : Solves machine where
  mutex _ _ reach _ _ := reachable_mutex reach
  wellFormed _ _ reach _ _ _ := wellFormed reach
  quiescent _ _ reach i inactive := fun h => inactive ((active_iff_enabled reach i).2 h)
  entryProgress _ _ classes _ fair k := (lemma_10_11 classes fair k).1
  exitProgress _ _ classes _ fair k := (lemma_10_11 classes fair k).2

end DistributedAlgorithms.MutualExclusion.Peterson
