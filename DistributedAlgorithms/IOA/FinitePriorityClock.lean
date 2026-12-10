import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.IOA.FairExtensionPrefix

namespace DistributedAlgorithms.IOA.Path

open scoped NNReal

variable {S Act : Type} {A : Automaton S Act} {P : TaskPartition A} {r : Path S Act}

private theorem first_terminal_close {c : P.Task} {n finish : Nat}
    (on : P.Enabled c (r.stateAt n)) (disabled : ¬ P.Enabled c (r.stateAt finish))
    (ended : ∀ j ≥ finish, r.events.get? j = none) :
    ∃ j ≥ n, r.Closes P c j ∧
      (∀ k, n ≤ k → k < j → ¬ r.Closes P c k) ∧
      ∀ k, n ≤ k → k ≤ j → P.Enabled c (r.stateAt k) := by
  classical
  have constant (j : Nat) (later : finish ≤ j) : r.stateAt j = r.stateAt finish := by
    induction later with
    | refl => rfl
    | @step k le ih => simp [Path.stateAt,ended k le,ih]
  have before : n ≤ finish := by
    by_contra! after
    exact disabled ((constant n after.le) ▸ on)
  have existsClose : ∃ j, n ≤ j ∧ r.Closes P c j := by
    by_contra absent
    have stays (k : Nat) (le : n ≤ k) : P.Enabled c (r.stateAt k) := by
      induction le with
      | refl => exact on
      | @step h prior ih =>
        cases hit : r.events.get? h with
        | none => simpa [Path.stateAt,hit] using ih
        | some pair =>
          obtain ⟨a,t⟩ := pair
          rw [Path.poststate hit]
          by_contra no
          exact absent ⟨h,prior,a,t,hit,Or.inr no⟩
    exact disabled (stays finish before)
  let j := Nat.find existsClose
  have spec := Nat.find_spec existsClose
  have earlier (k : Nat) (after : n ≤ k) (prior : k < j) : ¬ r.Closes P c k :=
    fun hit => Nat.find_min existsClose prior ⟨after,hit⟩
  refine ⟨j,spec.1,spec.2,earlier,?_⟩
  intro k after its
  induction after with
  | refl => exact on
  | @step h lower ih =>
    cases hit : r.events.get? h with
    | none => simpa [Path.stateAt,hit] using ih ((Nat.le_succ h).trans its)
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [Path.poststate hit]
      by_contra no
      exact earlier h lower (by omega) ⟨a,t,hit,Or.inr no⟩

private noncomputable def delayTick (r : Path S Act) (P : TaskPartition A) (delayed : P.Task)
    (start j : Nat) : Bool :=
  @decide (start ≤ j ∧ ∃ a s, r.events.get? j = some (a,s) ∧ P.member delayed a) (Classical.propDecidable _)

/-- After the designated prefix, only events of the delayed class advance
the clock. Before the boundary the entire prefix takes zero time. -/
noncomputable def delayedClock (r : Path S Act) (P : TaskPartition A) (delayed : P.Task)
    (start : Nat) (gap : ℝ≥0) (k : Nat) : ℝ≥0 :=
  (Word.rank (delayTick r P delayed start) k : ℝ≥0) * gap

/-- A finite path with all faster classes disabled before each delayed event
admits a clock with the prescribed gap between all successive delayed events. -/
theorem delayed_clock_admissible (delayed : P.Task) (start finish : Nat) (gap : ℝ≥0)
    (bound : P.Task → Option Duration)
    (cap : ∀ d, bound delayed = some d → gap ≤ d.val)
    (ended : ∀ j ≥ finish, r.events.get? j = none)
    (disabled : ∀ c, ¬ P.Enabled c (r.stateAt finish))
    (priority : ∀ j a s, start ≤ j → r.events.get? j = some (a,s) → P.member delayed a →
      ∀ c, c ≠ delayed → ¬ P.Enabled c (r.stateAt j)) :
    r.Admissible P bound (delayedClock r P delayed start gap) := by
  classical
  let tick := delayTick r P delayed start
  change r.Admissible P bound (fun k => (Word.rank tick k : ℝ≥0)*gap)
  constructor
  · simp [Word.rank]
  · intro i j h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Word.rank_mono tick h) zero_le
  · intro infinite
    have arrives := infinite finish
    simp [ended finish le_rfl] at arrives
  · intro c n duration bounded on
    obtain ⟨j,after,hit,first,enabled⟩ := first_terminal_close on (disabled c) ended
    have noTick (k : Nat) (lo : n ≤ k) (hi : k < j) : tick k = false := by
      by_contra yes
      have ticking : tick k = true := Bool.eq_true_of_not_eq_false yes
      obtain ⟨past,a,s,event,member⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ticking
      by_cases same : c = delayed
      · subst c
        exact first k lo hi ⟨a,s,event,Or.inl member⟩
      · exact priority k a s past event member c same (enabled k lo hi.le)
    have stableRank : Word.rank tick j = Word.rank tick n := by
      have stays (k : Nat) (lo : n ≤ k) (hi : k ≤ j) : Word.rank tick k = Word.rank tick n := by
        induction lo with
        | refl => rfl
        | @step k earlier ih =>
          simp only [Word.rank,noTick k earlier (by omega),Bool.false_eq_true,ite_false,Nat.add_zero]
          exact ih (by omega)
      exact stays j after le_rfl
    refine ⟨j,after,hit,?_⟩
    by_cases same : c = delayed
    · subst c
      cases ticking : tick j with
      | false => simp [Word.rank,ticking,stableRank]
      | true =>
        rw [Word.rank,ticking,stableRank]
        simp only [ite_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact add_le_add_right (cap duration bounded) _
    · have off : tick j = false := by
        by_contra no
        have ticking : tick j = true := Bool.eq_true_of_not_eq_false no
        obtain ⟨past,a,s,event,member⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ticking
        exact priority j a s past event member c same (enabled j after le_rfl)
      simp [Word.rank,off,stableRank]

/-- The terminal timestamp is exactly the delayed-task count in the suffix
times the duration of each delay. -/
theorem delayed_clock_finite (P : TaskPartition A) (delayed : P.Task) (gap : ℝ≥0)
    (s : S) (warmup rest : List (Act × S)) :
    delayedClock (Path.ofList s (warmup++rest)) P delayed warmup.length gap (warmup.length+rest.length) =
      ((rest.countP (fun pair => @decide (P.member delayed pair.1) (Classical.propDecidable _))) : ℝ≥0)*gap := by
  classical
  let full := Path.ofList s (warmup++rest)
  let shift := delayTick full P delayed warmup.length
  let keep : Act × S → Option Unit := fun pair =>
    if @decide (P.member delayed pair.1) (Classical.propDecidable _) then some () else none
  have prior (k : Nat) (le : k ≤ warmup.length) : Word.rank shift k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have no : shift k = false := by
        change @decide (_ ∧ _) (Classical.propDecidable _) = false
        apply @decide_eq_false _ (Classical.propDecidable _)
        exact fun yes => (Nat.not_le_of_lt (by omega : k < warmup.length)) yes.1
      simp [Word.rank,no,ih (by omega)]
  have after (j : Nat) : shift (warmup.length+j) = (((Word.ofList rest).get? j).bind keep).isSome := by
    have event : full.events.get? (warmup.length+j) = (Word.ofList rest).get? j := by
      change (warmup++rest)[warmup.length+j]? = rest[j]?
      simpa using List.getElem?_append_right (l₁ := warmup) (l₂ := rest) (i := warmup.length+j) (by omega)
    unfold shift delayTick
    rw [event]
    cases h : (Word.ofList rest).get? j with
    | none => simp
    | some pair =>
      obtain ⟨a,t⟩ := pair
      by_cases member : P.member delayed a
      · simp [keep,member]
      · simp [keep,member]
  have shifted (k : Nat) : Word.rank shift (warmup.length+k) = (Word.ofList rest).count keep k := by
    induction k with
    | zero => simpa using prior _ le_rfl
    | succ k ih =>
      rw [Nat.add_succ,Word.rank,ih,after,Word.count_succ]
  have finiteCount (xs : List (Act × S)) :
      (Word.ofList xs).count keep xs.length =
        xs.countP (fun pair => @decide (P.member delayed pair.1) (Classical.propDecidable _)) := by
    induction xs with
    | nil => rfl
    | cons pair xs ih =>
      rw [List.length_cons,Word.ofList_cons,Word.count_cons,ih,List.countP_cons]
      simp [keep]
  change (Word.rank shift (warmup.length+rest.length) : ℝ≥0)*gap = _
  rw [shifted,finiteCount]

end DistributedAlgorithms.IOA.Path
