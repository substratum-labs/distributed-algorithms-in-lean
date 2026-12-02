import DistributedAlgorithms.MutualExclusion.PetersonProgress
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds

/-! Lynch §10.5.1, Theorem 10.14. After a waiter writes turn, the peer can
finish an entry already under way. Its next turn write favors the waiter
until the waiter passes. A peer already in critical uses the time remaining
on the deadline of the grant that put it there. -/
namespace DistributedAlgorithms.MutualExclusion.Peterson
open IOA
open scoped NNReal

variable {U : Collection signature} {P : TaskPartition (closed machine U)} {r : Run U}
    {time : Nat → ℝ≥0} {ℓ c : Duration}

/-- While polling with unfavorable turn, count down the peer's outstanding
entry, residence and reset. With flag clear, the waiter needs at most two
reads. If the peer raises its flag between them, its turn write is due.
With favorable turn, only the waiter's own reads and grant remain. -/
private def waitRank (v : View) : Nat :=
  match v.own with
  | .setFlag => 13
  | .setTurn => 12
  | .checkFlag | .checkTurn =>
    if !v.mine then (if v.own = .checkFlag then 3 else 2)
    else match v.other with
      | .checkFlag => 11
      | .checkTurn => 10
      | .leaveTry => 9
      | .critical => 8
      | .reset => 7
      | .rem | .leaveExit | .setFlag => if v.own = .checkTurn then 6 else 5
      | .setTurn => 4
  | .leaveTry => 1
  | _ => 0

private def peerDue (n : Nat) : Bool := n == 4 || (7 ≤ n && n ≤ 11)

private structure RankFacts (v : View) : Prop where
  ownStep : v.own ≠ .leaveTry → 0 < waitRank v.advance ∧ waitRank v.advance ≤ waitRank v
  peerStep : 0 < waitRank v.swap.advance.swap ∧ waitRank v.swap.advance.swap ≤ waitRank v
  ownDrop : peerDue (waitRank v) = false → waitRank v.advance < waitRank v
  peerDrop : peerDue (waitRank v) = true → waitRank v.swap.advance.swap < waitRank v
  holder : waitRank v = 8 → v.other = .critical
  ownActive : peerDue (waitRank v) = false → Active v.own.region
  peerActive : peerDue (waitRank v) = true → waitRank v ≠ 8 → Active v.other.region

/-- Local instruction laws. In particular the choice of which deadline to
use depends only on rank, so it survives every equal-rank interleaving. -/
private theorem rank_facts (v : View) (pos : 0 < waitRank v) : RankFacts v := by
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;>
    first | exact (Nat.not_lt_zero _ pos).elim | constructor <;> (try unfold Active) <;> decide

private theorem input_instruction (run : r.IsExecution (closed machine U)) {k i b}
    (hit : RequestAt r k i b) : InstructionAt r k i := by
  obtain ⟨t,he⟩ := hit
  rcases (simulate_step (prefix_invariant (reachable_at run k)).1 (run.2 _ _ _ he)).1 with
    ⟨bad,_⟩ | ⟨label,post⟩
  · cases bad
  · exact ⟨t,label ▸ he,by simpa only [now,Path.poststate he] using post⟩

private theorem release_post (run : r.IsExecution (closed machine U)) {k i}
    (hit : RequestAt r k i .release) : (now r (k+1) i).own = .reset := by
  obtain ⟨t,he⟩ := hit
  rw [now,Path.poststate he]
  exact (run.2 _ _ _ he).1.1.1

/-- The grant opening the current residence is in the prefix, even if that
residence began before the waiting user's request. -/
private theorem current_grant (run : r.IsExecution (closed machine U)) {s i}
    (held : (now r s i).own = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧
      ∀ k, g < k → k < s → ¬ RequestAt r k i .release := by
  induction s with
  | zero =>
    have start : (now r 0 i).own = .rem := run.1.1.1 i
    cases start.symm.trans held
  | succ s ih =>
    by_cases old : (now r s i).own = .critical
    · obtain ⟨g,gs,grant,stay⟩ := ih old
      refine ⟨g,by omega,grant,?_⟩
      intro k gk ks rel
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ks) with lt | rfl
      · exact stay _ gk lt rel
      · cases (release_post run rel).symm.trans held
    · rcases clock_step run s i with same | act | other
      · exact (old (same ▸ held)).elim
      · have enters (v : View) : v.advance.own = .critical → v.own = .leaveTry := by
          obtain ⟨p,q,b⟩ := v
          cases p <;> cases b <;> cases h : q.flag <;> simp [View.advance,h]
        exact ⟨s,by omega,act.grant (enters _ (act.post ▸ held)),fun _ lo hi => by omega⟩
      · rw [other.peer_post] at held
        exact (old held).elim

private theorem release_due (run : r.IsExecution (closed machine U))
    (steps : ProcessTiming P r time ℓ) (returns : TimedReturns r time c) {s i}
    (held : (now r s i).own = .critical) :
    ∃ j ≥ s, InstructionAt r j i ∧ time (j+1) ≤ time s + c.val := by
  obtain ⟨g,gs,grant,stay⟩ := current_grant run held
  obtain ⟨j,⟨after,rel,_⟩,due⟩ := returns g i grant
  exact ⟨j,le_of_not_gt (fun early => stay j after early rel),input_instruction run rel,
    due.trans (add_le_add_left (steps.1.mono gs) _)⟩

private abbrev rankAt (r : Run U) (k i) := waitRank (now r k i)

private def allowance (n : Nat) (ℓ c : Duration) := if n = 8 then c.val else ℓ.val

private theorem active_due (run : r.IsExecution (closed machine U)) (steps : ProcessTiming P r time ℓ)
    {s i} (on : Active (now r s i).own.region) :
    ∃ j ≥ s, InstructionAt r j i ∧ time (j+1) ≤ time s + ℓ.val := by
  obtain ⟨j,sj,⟨a,t,he,owned⟩,due⟩ := steps.2 s i ((region_now run s i) ▸ on)
  exact ⟨j,sj,instruction_of_owned run he owned,due⟩

private theorem rank_deadline (run : r.IsExecution (closed machine U))
    (steps : ProcessTiming P r time ℓ) (returns : TimedReturns r time c)
    {s i} (pos : 0 < rankAt r s i) :
    ∃ j ≥ s, (if peerDue (rankAt r s i) then InstructionAt r j (peer i) else InstructionAt r j i) ∧
      time (j+1) ≤ time s + allowance (rankAt r s i) ℓ c := by
  have facts := rank_facts _ pos
  by_cases held : rankAt r s i = 8
  · simpa [held,allowance,peerDue] using
      release_due run steps returns (i := peer i) (facts.holder held)
  · cases side : peerDue (rankAt r s i) with
    | false => simpa [side,allowance,held] using active_due run steps (facts.ownActive side)
    | true => simpa [side,allowance,held] using
                active_due run steps (i := peer i) (facts.peerActive side held)

private theorem pending_step (run : r.IsExecution (closed machine U)) {k i}
    (pos : 0 < rankAt r k i) (miss : ¬ ReplyAt r k i .grant) :
    0 < rankAt r (k+1) i ∧ rankAt r (k+1) i ≤ rankAt r k i := by
  have facts := rank_facts _ pos
  rcases clock_step run k i with same | own | other
  · simp only [rankAt,same]; exact ⟨pos,le_rfl⟩
  · simp only [rankAt,own.post]
    exact facts.ownStep (fun p => miss (own.grant p))
  · simp only [rankAt,other.peer_post]; exact facts.peerStep

/-- If no grant intervenes, either an earlier instruction has already reduced
the rank, or the selected instruction reduces it at its own post-boundary. -/
private theorem deadline_drop (run : r.IsExecution (closed machine U)) {s j i}
    (pos : 0 < rankAt r s i) (sj : s ≤ j)
    (act : if peerDue (rankAt r s i) then InstructionAt r j (peer i) else InstructionAt r j i)
    (miss : ∀ g, s ≤ g → g ≤ j → ¬ ReplyAt r g i .grant) :
    0 < rankAt r (j+1) i ∧ rankAt r (j+1) i < rankAt r s i := by
  have through (k) (sk : s ≤ k) (kj : k ≤ j) :
      0 < rankAt r k i ∧ rankAt r k i ≤ rankAt r s i := by
    induction sk with
    | refl => exact ⟨pos,le_rfl⟩
    | @step m sm ih =>
      have mj : m ≤ j := by omega
      obtain ⟨positive,le⟩ := ih mj
      obtain ⟨next,down⟩ := pending_step run positive (miss m sm mj)
      exact ⟨next,down.trans le⟩
  obtain ⟨positive,le⟩ := through j sj le_rfl
  obtain ⟨next,down⟩ := pending_step run positive (miss j sj le_rfl)
  refine ⟨next,?_⟩
  rcases le.lt_or_eq with lt | eq
  · exact down.trans_lt lt
  · rw [← eq] at act ⊢
    have facts := rank_facts _ positive
    cases side : peerDue (rankAt r j i) with
    | false =>
      simp only [side,Bool.false_eq_true,ite_false] at act
      simpa only [rankAt,act.post] using facts.ownDrop side
    | true =>
      simp only [side,ite_true] at act
      simpa only [rankAt,act.peer_post] using facts.peerDrop side

/-- Only ranks at or above the peer's critical section can incur a residence
delay. Crossing that rank consumes the single residence allowance. -/
private def budget (n : Nat) (ℓ c : Duration) : ℝ≥0 :=
  (if 8 ≤ n then c.val else 0) + n * ℓ.val

private theorem budget_drop {m n : Nat} (lt : m < n) (ℓ c : Duration) :
    allowance n ℓ c + budget m ℓ c ≤ budget n ℓ c := by
  have mul : (m : ℝ≥0) * ℓ.val + ℓ.val ≤ n * ℓ.val := by
    have le : ((m+1 : Nat) : ℝ≥0) ≤ n := by exact_mod_cast lt
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      mul_le_mul_of_nonneg_right le (zero_le : 0 ≤ ℓ.val)
  by_cases critical : n = 8
  · subst n
    have low : ¬ 8 ≤ m := by omega
    simp only [allowance,budget,low,zero_add,le_refl,↓reduceIte]
    exact add_le_add_right ((le_add_of_nonneg_right (zero_le : 0 ≤ ℓ.val)).trans mul) _
  · have residence : (if 8 ≤ m then c.val else 0) ≤ (if 8 ≤ n then c.val else 0) := by
      split_ifs <;> first | exact le_rfl | exact zero_le | omega
    simp only [allowance,critical,ite_false,budget]
    rw [add_left_comm,add_comm ℓ.val]
    exact add_le_add residence mul

private theorem bounded_grant (run : r.IsExecution (closed machine U))
    (steps : ProcessTiming P r time ℓ) (returns : TimedReturns r time c)
    {s i} (pos : 0 < rankAt r s i) :
    ∃ g ≥ s, ReplyAt r g i .grant ∧ time (g+1) ≤ time s + budget (rankAt r s i) ℓ c := by
  obtain ⟨j,sj,act,due⟩ := rank_deadline run steps returns pos
  by_cases hit : ∃ g, s ≤ g ∧ g ≤ j ∧ ReplyAt r g i .grant
  · obtain ⟨g,sg,gj,grant⟩ := hit
    have fits := budget_drop pos ℓ c
    simp [budget] at fits
    exact ⟨g,sg,grant,(steps.1.mono (Nat.succ_le_succ gj)).trans
      (due.trans (add_le_add_right fits _))⟩
  · obtain ⟨positive,lt⟩ := deadline_drop run pos sj act (fun g sg gj out => hit ⟨g,sg,gj,out⟩)
    obtain ⟨g,jg,grant,finish⟩ := bounded_grant run steps returns positive
    refine ⟨g,by omega,grant,finish.trans ?_⟩
    calc
      time (j+1) + budget (rankAt r (j+1) i) ℓ c
          ≤ (time s + allowance (rankAt r s i) ℓ c) + budget (rankAt r (j+1) i) ℓ c :=
        add_le_add_left due _
      _ ≤ time s + budget (rankAt r s i) ℓ c := by
        rw [add_assoc]
        exact add_le_add_right (budget_drop lt ℓ c) _
termination_by rankAt r s i

/-- For any collection of legal users and any partition, the deadlines of
the active processes and returning holders bound each individual try. -/
theorem peterson_trying_time (ℓ c : Duration) :
    TryingTimeBound P ℓ c (c.val + 13 * ℓ.val) := by
  classical
  intro r fair time steps returns k i entry
  obtain ⟨t,he⟩ := entry
  have start : (now r (k+1) i).own = .setFlag := by
    rw [now,Path.poststate he]
    exact (fair.1.2 _ _ _ he).1.1.1
  have rank : rankAt r (k+1) i = 13 := by simp [rankAt,waitRank,start]
  obtain ⟨g,kg,out,due⟩ := bounded_grant fair.1 steps returns (s := k+1) (i := i) (by omega)
  have seen : ∃ j, k+1 ≤ j ∧ ReplyAt r j i .grant := ⟨g,kg,out⟩
  refine ⟨Nat.find seen,⟨(Nat.find_spec seen).1,(Nat.find_spec seen).2,
    fun j lo lt reply => Nat.find_min seen lt ⟨lo,reply⟩⟩,?_⟩
  exact (steps.1.mono (Nat.succ_le_succ (Nat.find_min' seen ⟨kg,out⟩))).trans
    (by simpa [rank,budget] using due)

/-- Theorem 10.14 for Peterson's two-process algorithm with cyclic users. -/
theorem theorem_10_14 (ℓ c : Duration) :
    TryingTimeBound (tasks machine cyclicUsers) ℓ c (c.val + 13 * ℓ.val) :=
  peterson_trying_time ℓ c

end DistributedAlgorithms.MutualExclusion.Peterson
