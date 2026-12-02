import DistributedAlgorithms.MutualExclusion.PetersonProgress

/-! Lynch §10.5.1, Lemma 10.12 and Theorem 10.13. -/
namespace DistributedAlgorithms.MutualExclusion.Peterson
open IOA

/-- Orient the view toward the waiter. Count its one outstanding turn write
and the peer's already favorable check or completed test. A peer setTurn
starts a fresh check with turn pointing to the peer. While the waiter's
flag stays up, only the waiter's own setTurn can make that check favorable. -/
private def remaining (v : View) : Nat :=
  (if v.own = .setTurn then 1 else 0) +
  (match v.other with
   | .leaveTry => 1
   | .checkFlag | .checkTurn => if v.mine then 1 else 0
   | _ => 0)

private theorem remaining_le_two (v : View) : remaining v ≤ 2 := by
  unfold remaining
  split <;> cases v.other <;> cases v.mine <;> decide

private theorem own_wait_step (v : View) : v.own.region = .trying →
    v.advance.own.flag ∧ (v.own.flag → remaining v.advance ≤ remaining v) := by
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;> decide

private theorem peer_wait_step (v : View) : v.own.flag →
    remaining v.swap.advance.swap ≤ remaining v := by
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;> decide

private theorem peer_grant_spends (v : View) : v.other = .leaveTry →
    remaining v.swap.advance.swap < remaining v := by
  obtain ⟨p,q,b⟩ := v
  rintro rfl
  cases p <;> decide +revert

variable {U : Collection signature} {r : Run U}

/-- The flag is up just after the initial controlled trying action. Induction
through the same episode keeps it up across arbitrary peer or private steps. -/
private theorem flag_during_wait (run : r.IsExecution (closed machine U)) {s i l}
    (first : TryingStep r s i) (later : s < l)
    (wait : ∀ m, s < m → m ≤ l → At r m i = .trying) : (now r l i).own.flag := by
  obtain ⟨trying,a,t,he,owned⟩ := first
  have act := instruction_of_owned run he owned
  have base : (now r (s+1) i).own.flag := by
    rw [act.post]
    exact (own_wait_step _ ((region_now run s i).symm.trans trying)).1
  induction later with
  | refl => exact base
  | @step m hm ih =>
    have high := ih (fun n hn le => wait n hn (Nat.le_succ_of_le le))
    rcases clock_step run m i with same | own | other
    · rwa [same]
    · rw [own.post]
      exact (own_wait_step _ ((region_now run m i).symm.trans (wait m hm (Nat.le_succ _)))).1
    · rw [other.peer_post]; exact high

private theorem bypass_decreases (run : r.IsExecution (closed machine U)) {s i}
    (first : TryingStep r s i) {a b : Nat} (lt : a < b)
    (early : a ∈ bypasses r s i (peer i)) (late : b ∈ bypasses r s i (peer i)) :
    remaining (now r b i) < remaining (now r a i) := by
  obtain ⟨t,he⟩ := early.2.2
  have grant := instruction_of_owned run he (show Owned (peer i) _ from ⟨rfl,rfl⟩)
  have pc : (now r a i).other = .leaveTry := (run.2 _ _ _ he).1.1.1.1
  have spent : remaining (now r (a+1) i) < remaining (now r a i) := by
    rw [grant.peer_post]; exact peer_grant_spends _ pc
  apply lt_of_le_of_lt _ spent
  have decreases (m) (am : a < m) (mb : m < b) :
      remaining (now r (m+1) i) ≤ remaining (now r m i) := by
    have sm := early.1.trans am
    have high := flag_during_wait run first sm (fun n hn le => late.2.1 n hn (le.trans mb.le))
    have trying := (region_now run m i).symm.trans (late.2.1 m sm mb.le)
    rcases clock_step run m i with same | own | other
    · rw [same]
    · rw [own.post]; exact (own_wait_step _ trying).2 high
    · rw [other.peer_post]; exact peer_wait_step _ high
  have chain (m) (am : a < m) (mb : m ≤ b) :
      remaining (now r m i) ≤ remaining (now r (a+1) i) := by
    induction am with
    | refl => exact le_rfl
    | @step n hn ih => exact (decreases n hn mb).trans (ih (Nat.le_of_succ_le mb))
  exact chain b lt le_rfl

/-- The remaining counts at grant positions inject into {1,2}, even on an
infinite unfair execution. The count is never replenished at peer reset. -/
theorem lemma_10_12 (U : Collection signature) : BoundedBypass machine U 2 := by
  intro r run s i first j ne
  -- Orient the interval toward i, so every bypass is by its unique peer.
  rw [eq_peer ne]
  let grants := bypasses r s i (peer i)
  let count := fun l => remaining (now r l i)
  have maps : Set.MapsTo count grants ({1,2} : Set Nat) := by
    intro l hit
    obtain ⟨t,he⟩ := hit.2.2
    have pc : (now r l i).other = .leaveTry := (run.2 _ _ _ he).1.1.1.1
    have pos := peer_grant_spends _ pc
    have bound := remaining_le_two (now r l i)
    change remaining (now r l i) = 1 ∨ remaining (now r l i) = 2
    omega
  have inj : Set.InjOn count grants := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact ((bypass_decreases run first lt ha hb).ne eq.symm).elim
    · exact same
    · exact ((bypass_decreases run first gt hb ha).ne eq).elim
  simpa [Set.encard_pair (by decide : (1 : Nat) ≠ 2)] using
    Set.encard_le_encard_of_injOn maps inj

/-- Mutual exclusion for arbitrary well-formed users, and lockout freedom
for the cyclic users with the canonical per-process task partition. -/
theorem theorem_10_13 : Solves machine ∧ LockoutFree (tasks machine cyclicUsers) :=
  ⟨solves, theorem_10_8 solves (tasks_process machine cyclicUsers) (lemma_10_12 cyclicUsers)
    (fun _ fair => individual_exit (tasks_process machine cyclicUsers) fair)⟩

end DistributedAlgorithms.MutualExclusion.Peterson
