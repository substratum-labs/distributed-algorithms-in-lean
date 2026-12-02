import DistributedAlgorithms.MutualExclusion.DijkstraRounds

/-! Finite no-grant intervals for the literal guarded scans (Lynch, pp. 274–276).
Only the original witness must keep trying. Other users can enter at any index.
The six budgets in process-deadline intervals are 2 for exit, n+4 to reach
testTurn, 3 to obtain a positive turn, 2 to drain stale writes, n+3 to clear
nonowner scans, and n+5 for the final owner (possibly already retrying). -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
variable {n : Nat} {r : Run n} {a b : Nat}

private theorem stage_le (legal : Legal .literal r) (ng : NoGrant r a b)
    (i : Fin n) {x y} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
    stage (Now r y i) ≤ stage (Now r x i) := by
  induction xy with
  | refl => rfl
  | @step y xy ih =>
    apply le_trans _ (ih (by omega))
    rcases local_view legal y i with eq | ⟨e,act,m⟩
    · rw [eq]
    · exact stage_move m (ng.event (ax.trans xy) yb act)

private def exitDebt : PC n → Nat | .reset => 2 | .leaveExit => 1 | _ => 0

private theorem exit_law {i o : Fin n} {f p e q v} (m : Move .literal i o f p e q v)
    (nc : stage p < 5) : Desc exitDebt p e q := by
  cases m <;> simp_all [Desc,exitDebt,stage,Event.localTask,beginScan]

/-- No grant can create a new exiting process from this holder-free boundary. -/
private theorem exit_clear (R : Rounds r) (legal : Legal .literal r)
    (ng : NoGrant r (R.cut 0) b) (nc : ∀ i, (Now r (R.cut 0) i).region ≠ .critical)
    {k} (lo : R.cut 2 ≤ k) (hi : k ≤ b) (i : Fin n) : stage (Now r k i) ≤ 2 := by
  have small j (lj : R.cut 0 ≤ j) (hj : j ≤ b) : stage (Now r j i) < 5 := by
    apply lt_of_le_of_lt (stage_le legal ng i le_rfl lj hj)
    have h := nc i
    cases hp : Now r (R.cut 0) i <;> simp_all [PC.region,stage]
    split <;> decide
  have rank := local_window_rank (i := i) (a := R.cut 0) (b := b) legal exitDebt (by
    intro j _ _ nz
    cases hp : Now r j i <;> simp_all [exitDebt,Active,PC.region]) (by
    intro j lj hj e act
    exact exit_law (actual_move legal act) (small j lj hj.le))
  have zero := R.clear (h := 0) (d := 2) rank (by cases Now r (R.cut 0) i <;> simp [exitDebt]) lo hi
  have h := small k ((R.mono (by decide : 0 ≤ 2)).trans lo) hi
  change exitDebt (Now r k i) = 0 at zero
  cases hp : Now r k i <;> simp_all [stage,exitDebt]
  split <;> decide

private def Positive (r : Run n) (k : Nat) (i : Fin n) := (Now r k i).flag ≠ .zero
private abbrev Turn (r : Run n) (k : Nat) := (r.stateAt k).turn

private theorem prime_iff {p : PC n} (small : stage p ≤ 2) : stage p = 0 ↔ p.flag ≠ .zero := by
  cases p <;> simp_all [stage,PC.flag]
  rename_i retry
  cases retry <;> simp_all

private theorem positive_stays (legal : Legal .literal r) (ng : NoGrant r a b)
    {x y} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) {i}
    (small : stage (Now r x i) ≤ 2) (pos : Positive r x i) : Positive r y i := by
  have down := stage_le legal ng i ax xy yb
  have zero := (prime_iff small).2 pos
  exact prime_flag (by omega : stage (Now r y i) = 0)

/-- A changed turn names the writer, whose poststate is set2. -/
private theorem turn_step (legal : Legal .literal r) (k : Nat) :
    Turn r (k+1) = Turn r k ∨ Positive r (k+1) (Turn r (k+1)) := by
  rcases turn_view legal k with eq | ⟨i,act,_,eq⟩
  · exact .inl eq
  right
  have post {o : Fin n} {f p q v} (m : Move .literal i o f p .writeTurn q v) : q = .set2 := by
    cases m; rfl
  rw [show Turn r (k+1) = i from eq]
  simp [Positive,post (actual_move legal act),PC.flag]

private theorem turn_history (legal : Legal .literal r) (ng : NoGrant r a b)
    {x y} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
    (clean : ∀ k, x ≤ k → k ≤ b → ∀ i, stage (Now r k i) ≤ 2) :
    Turn r y = Turn r x ∨ Positive r y (Turn r y) := by
  induction xy with
  | refl => exact .inl rfl
  | @step j xj ih =>
    rcases turn_step legal j with same | pos
    · rw [same]
      rcases ih (by omega) with prev | pos
      · exact .inl prev
      · exact .inr (positive_stays legal ng (ax.trans xj) (Nat.le_succ j) yb
          (clean j xj (by omega) _) pos)
    · exact .inr pos

private theorem trying_stage {p : PC n} : stage p ≤ 1 ↔ p.region = .trying := by
  cases p <;> simp [stage,PC.region]
  split <;> decide

private def toTest : PC n → Nat
  | .testTurn => 0 | .check S => 1 + (n-S.card) | .set2 => n+2
  | .setTurn => n+3 | .testFlag _ => n+4 | _ => 1

private theorem toTest_law {i o : Fin n} {f p e q v} (m : Move .literal i o f p e q v)
    (trying : p.region = .trying) (away : p ≠ .testTurn) (ng : e ≠ .output .grant) :
    Desc toTest p e q := by
  cases m <;> simp_all [Desc,toTest,PC.region,Event.localTask,beginScan]
  all_goals first | have := lower_scan (by assumption); omega | omega

/-- A single residual scan suffices for the original contender to reach
testTurn, unless a grant occurs first. User steps can occur throughout. -/
theorem testTurn_or_grant (R : Rounds r) (legal : Legal .literal r) (h : Nat) {i : Fin n}
    (trying : (Now r (R.cut h) i).region = .trying) :
    (∃ k, R.cut h ≤ k ∧ k ≤ R.cut (h+(n+4)) ∧ Now r k i = .testTurn) ∨
    ∃ k, R.cut h ≤ k ∧ k < R.cut (h+(n+4)) ∧ Emits r k .grant := by
  classical
  by_contra! neither
  obtain ⟨away,ng⟩ := neither
  let z := R.cut (h+(n+4))
  have active k (lo : R.cut h ≤ k) (hi : k ≤ z) : (Now r k i).region = .trying :=
    trying_stage.mp ((stage_le legal ng i le_rfl lo hi).trans (trying_stage.mpr trying))
  have rank := local_window_rank (i := i) (a := R.cut h) (b := z) legal toTest (by
    intro k lo hi _
    exact .inl (active k lo hi)) (by
    intro k lo hi e act
    exact toTest_law (actual_move legal act) (active k lo hi.le) (away k lo hi.le)
      (NoGrant.event ng lo hi act))
  have zero := R.clear (d := n+4) rank (by cases Now r (R.cut h) i <;> simp [toTest]; omega)
    (y := z) le_rfl le_rfl
  have ne := away z (R.mono (Nat.le_add_right _ _)) le_rfl
  change toTest (Now r z i) = 0 at zero
  generalize Now r z i = p at zero ne
  cases p <;> simp_all [toTest]

private def seekZero (o : Fin n) : PC n → Nat
  | .setTurn => 1 | .testFlag j => if j = o then 2 else 4 | .testTurn => 3
  | .set1 _ => 5 | .check S => 6 + (n-S.card) | .set2 => n+7 | _ => 1

private theorem seek_law {i o : Fin n} {f p e q v} (m : Move .literal i o f p e q v)
    (small : stage p ≤ 1) (zero : f o = .zero) (self : f i = p.flag)
    (ng : e ≠ .output .grant) (nw : e ≠ .writeTurn) : Desc (seekZero o) p e q := by
  cases m <;> simp_all [Desc,seekZero,stage,PC.flag,Event.localTask,beginScan]
  all_goals first | split_ifs <;> simp_all | have := lower_scan (by assumption); omega | omega

/-- While the final turn is still zero, every earlier turn since exit drain
was identical to it. Only the initially cached index can be different. -/
private theorem turn_positive (R : Rounds r) (legal : Legal .literal r)
    (ng : NoGrant r (R.cut 0) b) (nc : ∀ i, (Now r (R.cut 0) i).region ≠ .critical)
    {i : Fin n} (trying : (Now r (R.cut 0) i).region = .trying)
    {y} (lo : R.cut (2+(n+7)) ≤ y) (hi : y ≤ b) : Positive r y (Turn r y) := by
  by_contra bad
  have start := R.mono (by decide : 0 ≤ 2)
  have same k (lk : R.cut 2 ≤ k) (ky : k ≤ y) : Turn r k = Turn r y :=
    ((turn_history legal ng (start.trans lk) ky hi
      (fun j kj hj => exit_clear R legal ng nc (lk.trans kj) hj)).resolve_right bad).symm
  have zero k (lk : R.cut 2 ≤ k) (ky : k ≤ y) : (Now r k (Turn r y)).flag = .zero := by
    by_contra pos
    exact bad (positive_stays legal ng (start.trans lk) ky hi (exit_clear R legal ng nc lk (ky.trans hi) _) pos)
  have small k (lk : R.cut 2 ≤ k) (ky : k ≤ y) : stage (Now r k i) ≤ 1 := by
    apply le_trans (stage_le legal ng i le_rfl (start.trans lk) (ky.trans hi))
    exact trying_stage.mpr trying
  let mid := 2+(n+4)
  have my : R.cut mid ≤ y := (R.mono (show mid ≤ 2+(n+7) by dsimp [mid]; omega)).trans lo
  have sm : R.cut 2 ≤ R.cut mid := R.mono (Nat.le_add_right _ _)
  obtain visit | ⟨k,lk,ku,out⟩ := testTurn_or_grant R legal 2
    (trying_stage.mp (small _ le_rfl (sm.trans my)))
  · obtain ⟨t,lt,tm,pc⟩ := visit
    have rank := local_window_rank (i := i) (a := R.cut 2) (b := y) legal (seekZero (Turn r y)) (by
      intro k lk ky _
      exact .inl (trying_stage.mp (small k lk ky))) (by
      intro k lk ky e act
      have m := actual_move legal act
      change Move _ _ (Turn r k) _ _ _ _ _ at m
      rw [same k lk ky.le] at m
      apply seek_law m (small k lk ky.le) (zero k lk ky.le) rfl (ng.event (start.trans lk) (lt_of_lt_of_le ky hi) act)
      rintro rfl
      have claim {o : Fin n} {f p q v} (m : Move .literal i o f p .writeTurn q v) : q = .set2 ∧ v = i := by cases m; exact ⟨rfl,rfl⟩
      obtain ⟨post,owner⟩ := claim m
      have z := zero (k+1) (by omega) ky
      rw [← same (k+1) (by omega) ky,show Turn r (k+1) = i from owner,post] at z
      cases z)
    have atMid : seekZero (Turn r y) (Now r (R.cut mid) i) ≤ 3 := by
      have le := rank.between lt tm my
      simpa [pc,seekZero] using le
    have later : WindowRank r i (R.cut mid) y (fun k => seekZero (Turn r y) (Now r k i)) :=
      ⟨fun k lk => rank.down k (sm.trans lk), fun k lk => rank.active k (sm.trans lk),
        fun k lk => rank.drop k (sm.trans lk)⟩
    have done := R.clear later atMid (y := y) (by
      have eq : mid+3 = 2+(n+7) := by dsimp [mid]; omega
      rwa [eq]) le_rfl
    change seekZero _ _ = 0 at done
    generalize Now r y i = p at done
    cases p <;> simp [seekZero] at done
    split at done <;> omega
  · exact ng k (start.trans lk) (lt_of_lt_of_le ku (my.trans hi)) out

private abbrev seekEnd (n : Nat) := 2 + (n+7)
private abbrev flushEnd (n : Nat) := seekEnd n + 2
private abbrev drainEnd (n : Nat) := flushEnd n + (n+3)

/-- Number of process-deadline intervals sufficient from the specified boundary. -/
def grantRounds (n : Nat) := drainEnd n + (n+5)

theorem grantRounds_eq (n : Nat) : grantRounds n = 3*n + 19 := by
  unfold grantRounds drainEnd flushEnd seekEnd
  omega

private abbrev flags (r : Run n) (k : Nat) := fun i => (Now r k i).flag

/-- A cached zero authorizes at most a read and a write. If that participant
turns positive first, the outstanding read can no longer authorize a write. -/
private def cacheDebt (f : Fin n → Flag) : PC n → Nat
  | .testFlag j => if f j = .zero then 2 else 0
  | .setTurn => 1
  | _ => 0

private theorem cache_law {i o : Fin n} {f p e q v} (m : Move .literal i o f p e q v)
    (inside : f o ≠ .zero) : Desc (cacheDebt f) p e q := by
  cases m <;> simp_all [Desc,cacheDebt,Event.localTask,beginScan]

private theorem cache_frame {f g : Fin n → Flag} (keep : ∀ i, f i ≠ .zero → g i ≠ .zero)
    (p : PC n) : cacheDebt g p ≤ cacheDebt f p := by
  cases p <;> simp [cacheDebt]
  split_ifs <;> first | decide | grind

private theorem cache_clear (R : Rounds r) (legal : Legal .literal r)
    (ng : NoGrant r (R.cut 0) b) (nc : ∀ i, (Now r (R.cut 0) i).region ≠ .critical)
    {i : Fin n} (trying : (Now r (R.cut 0) i).region = .trying)
    {y} (lo : R.cut (flushEnd n) ≤ y) (hi : y ≤ b) (j : Fin n) :
    cacheDebt (flags r y) (Now r y j) = 0 := by
  let x := R.cut (seekEnd n)
  have clean : R.cut 2 ≤ x := R.mono (by dsimp [seekEnd]; omega)
  have start : R.cut 0 ≤ x := R.mono (Nat.zero_le _)
  have frame k (xk : x ≤ k) (kb : k < b) (p : PC n) :
      cacheDebt (flags r (k+1)) p ≤ cacheDebt (flags r k) p :=
    cache_frame (fun t pos => positive_stays legal ng (start.trans xk) (Nat.le_succ k) kb
      (exit_clear R legal ng nc (clean.trans xk) kb.le t) pos) p
  have law k (xk : x ≤ k) (kb : k < b) e (act : performed r k = some (j,e)) :=
    cache_law (actual_move legal act) (turn_positive R legal ng nc trying xk kb.le)
  apply R.clear (h := seekEnd n) (d := 2) (w := fun k => cacheDebt (flags r k) (Now r k j))
    (i := j) _ _ lo hi
  · constructor
    · intro k xk kb
      apply (frame k xk kb _).trans
      rcases local_view legal k j with eq | ⟨e,act,_⟩
      · rw [eq]
      · exact (law k xk kb e act).1
    · intro k _ _ nz
      cases hp : Now r k j <;> simp_all [cacheDebt,Active,PC.region]
    · intro k xk kb e act own nz
      exact lt_of_le_of_lt (frame k xk kb _) ((law k xk kb e act).2 own nz)
  · cases Now r (R.cut (seekEnd n)) j <;> simp [cacheDebt]
    split <;> decide

/-- A fresh request enters set1 false with zero debt. A scan collision enters
set1 true and still owes the action that lowers flag 2. -/
private def scanDebt : PC n → Nat
  | .set1 true | .leaveTry => 1 | .check S => 2 + (n-S.card) | .set2 => n+3
  | _ => 0

private theorem scan_law {i o : Fin n} {f p e q v} (m : Move .literal i o f p e q v)
    (other : i ≠ o) (clear : cacheDebt f p = 0) (ng : e ≠ .output .grant) :
    Desc scanDebt p e q := by
  cases m <;> simp_all [Desc,scanDebt,cacheDebt,Event.localTask,beginScan]
  all_goals first | have := lower_scan (by assumption); omega | omega

private theorem scan_clear (R : Rounds r) (legal : Legal .literal r) (ng : NoGrant r (R.cut 0) b)
    {o : Fin n} (stable : ∀ k, R.cut (flushEnd n) ≤ k → k ≤ b →
      Turn r k = o ∧ ∀ j, cacheDebt (flags r k) (Now r k j) = 0)
    (clean : ∀ k, R.cut (flushEnd n) ≤ k → k ≤ b → ∀ i, stage (Now r k i) ≤ 2)
    {y} (lo : R.cut (drainEnd n) ≤ y) (hi : y ≤ b) {j : Fin n} (other : j ≠ o) :
    (Now r y j).flag ≠ .two := by
  have rank := local_window_rank (i := j) (a := R.cut (flushEnd n)) (b := b) legal scanDebt (by
    intro k _ _ nz
    cases hp : Now r k j <;> simp_all [scanDebt,Active,PC.region]) (by
    intro k xk kb e act
    obtain ⟨owner,clear⟩ := stable k xk kb.le
    apply scan_law (actual_move legal act) (fun eq => other (eq.trans owner)) (clear j)
    exact ng.event ((R.mono (Nat.zero_le _)).trans xk) kb act)
  have done := R.clear (d := n+3) rank (by
    cases Now r (R.cut (flushEnd n)) j <;> simp [scanDebt] <;> first | split <;> omega | omega) lo hi
  have sm := clean y ((R.mono (Nat.le_add_right _ _)).trans lo) hi j
  change scanDebt (Now r y j) = 0 at done
  cases hp : Now r y j <;> simp_all [scanDebt,stage,PC.flag]
  rename_i retry
  cases retry <;> simp_all

/-- Finite progress-or-grant bound. In a grant-free window exit debt,
stale writes, and nonowner scans each drain in parallel. -/
theorem grant_in_rounds (R : Rounds r) (legal : Legal .literal r) {i : Fin n}
    (trying : (Now r (R.cut 0) i).region = .trying)
    (nc : ∀ j, (Now r (R.cut 0) j).region ≠ .critical) :
    ∃ k, R.cut 0 ≤ k ∧ k < R.cut (grantRounds n) ∧ Emits r k .grant := by
  by_contra! never
  let b := R.cut (grantRounds n)
  have ng : NoGrant r (R.cut 0) b := never
  let x := R.cut (flushEnd n)
  let o := Turn r x
  have start : R.cut 0 ≤ x := R.mono (Nat.zero_le _)
  have sx : R.cut (seekEnd n) ≤ x := R.mono (Nat.le_add_right _ _)
  have dx : x ≤ R.cut (drainEnd n) := R.mono (Nat.le_add_right _ _)
  have clean k (xk : x ≤ k) (kb : k ≤ b) :=
    exit_clear R legal ng nc (((R.mono (Nat.le_add_right 2 (n+7))).trans sx).trans xk) kb
  have cleared k (xk : x ≤ k) (kb : k ≤ b) := cache_clear R legal ng nc trying xk kb
  have stable k (xk : x ≤ k) (kb : k ≤ b) : Turn r k = o := by
    induction xk with
    | refl => rfl
    | @step j xj ih =>
      rcases turn_view legal j with same | ⟨t,_,pc,_⟩
      · exact same.trans (ih (by omega))
      · have debt := cleared j xj (by omega) t
        simp [pc,cacheDebt] at debt
  have prime k (xk : x ≤ k) (kb : k ≤ b) : stage (Now r k o) = 0 := by
    apply (prime_iff (clean k xk kb o)).2
    exact stable k xk kb ▸ turn_positive R legal ng nc trying (sx.trans xk) kb
  have others k (lk : R.cut (drainEnd n) ≤ k) (kb : k ≤ b) {j : Fin n} (ne : j ≠ o) : (Now r k j).flag ≠ .two :=
    scan_clear R legal ng (fun j xj jb => ⟨stable j xj jb,cleared j xj jb⟩) clean lk kb ne
  have rank := local_window_rank (i := o) (a := R.cut (drainEnd n)) (b := b) legal finish (by
    intro k lk kb _
    exact prime_active (prime k (dx.trans lk) kb)) (by
    intro k lk kb e act
    have m := actual_move legal act
    rw [show (r.stateAt k).turn = o from stable k (dx.trans lk) kb.le] at m
    exact finish_move m (fun j hj => others k lk kb.le hj) (check_self legal k o)
      (prime k (dx.trans lk) kb.le) (ng.event (start.trans (dx.trans lk)) kb act))
  have done := R.clear (d := n+5) rank (by
    cases Now r (R.cut (drainEnd n)) o <;> simp [finish]; omega) (y := b) le_rfl le_rfl
  change finish (Now r b o) = 0 at done
  generalize Now r b o = p at done
  cases p <;> simp [finish] at done

end DistributedAlgorithms.MutualExclusion.Dijkstra
