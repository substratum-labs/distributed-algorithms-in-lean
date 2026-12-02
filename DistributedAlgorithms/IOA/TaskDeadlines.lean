import DistributedAlgorithms.IOA.FairProjection
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Find

/-! Event clocks and fixed-execution timing measures (Lynch, §8.6, pp. 228–229). -/
namespace DistributedAlgorithms.IOA

open scoped NNReal ENNReal

/-- A positive finite duration. A task assigned `none` has no deadline. -/
abbrev Duration := {b : ℝ≥0 // 0 < b}

namespace Path

variable {A : Automaton S Act} {P : TaskPartition A} {r : Path S Act}

/-- Event positions are observations, so an absent event cannot be designated. -/
abbrev EventOccurrence (r : Path S Act) := {n : ℕ // (r.events.get? n).isSome}

/-- The event at position `j` either serves the task or leaves it disabled. -/
def Closes (r : Path S Act) (P : TaskPartition A) (c : P.Task) (j : ℕ) : Prop :=
  ∃ a s, r.events.get? j = some (a, s) ∧ (P.member c a ∨ ¬ P.Enabled c s)

/-- Boundary zero precedes all events. Boundary `j+1` bears the timestamp of
event `j`. Values past a finite word are never observed. -/
structure Admissible (r : Path S Act) (P : TaskPartition A)
    (bound : P.Task → Option Duration) (time : ℕ → ℝ≥0) : Prop where
  origin : time 0 = 0
  mono : Monotone time
  diverges : (∀ n, (r.events.get? n).isSome) → ∀ b, ∃ n, b ≤ time (n+1)
  wait : ∀ c n b, bound c = some b → P.Enabled c (r.stateAt n) →
    ∃ j, n ≤ j ∧ r.Closes P c j ∧ time (j+1) ≤ time n + b.val

/-- All assignments to this particular initialized fair execution. -/
def Clock (_run : r.IsFairExecution P) (bound : P.Task → Option Duration) :=
  {time : ℕ → ℝ≥0 // r.Admissible P bound time}

variable (run : r.IsFairExecution P) (bound : P.Task → Option Duration)

/-- Worst absolute time of a present event, measured from boundary zero. -/
noncomputable def timeUntil (_domain : Nonempty (Clock run bound)) (e : r.EventOccurrence) : ℝ≥0∞ :=
  ⨆ T : Clock run bound, (T.val (e.val+1) : ℝ≥0∞)

/-- Worst elapsed time between two designated occurrences. Truncated subtraction
also covers a target already observed at the reference boundary. -/
noncomputable def timeBetween (_domain : Nonempty (Clock run bound))
    (start finish : r.EventOccurrence) : ℝ≥0∞ :=
  ⨆ T : Clock run bound, ((T.val (finish.val+1) - T.val (start.val+1) : ℝ≥0) : ℝ≥0∞)

theorem timeBetween_le_iff (domain : Nonempty (Clock run bound))
    (e f : r.EventOccurrence) (B : ℝ≥0∞) :
    timeBetween run bound domain e f ≤ B ↔ ∀ T : Clock run bound,
      ((T.val (f.val+1) - T.val (e.val+1) : ℝ≥0) : ℝ≥0∞) ≤ B :=
  iSup_le_iff

/-- A target already observed at the reference contributes zero elapsed time
for every admissible clock on the path. -/
theorem timeBetween_eq_zero_of_le (domain : Nonempty (Clock run bound))
    (e f : r.EventOccurrence) (early : f.val ≤ e.val) : timeBetween run bound domain e f = 0 := by
  apply le_antisymm _ bot_le
  apply (timeBetween_le_iff ..).2
  intro T
  rw [tsub_eq_zero_of_le (T.property.mono (Nat.succ_le_succ early)), ENNReal.coe_zero]
  exact le_rfl

/-- If a task remains unserved through a disabled boundary, an actual event
closed the interval. Missing events simply preserve the state. -/
private theorem close_of_chance {c : P.Task} {n m : ℕ} (nm : n ≤ m)
    (on : P.Enabled c (r.stateAt n))
    (chance : r.TaskOccurs P c m ∨ ¬ P.Enabled c (r.stateAt m)) :
    ∃ j, n ≤ j ∧ j ≤ m ∧ r.Closes P c j := by
  classical
  by_contra no
  have openAt (i : ℕ) (lo : n ≤ i) (hi : i ≤ m) : P.Enabled c (r.stateAt i) := by
    induction lo with
    | refl => exact on
    | @step i lo ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      cases he : r.events.get? i with
      | none => simpa [stateAt, he] using prev
      | some e =>
        obtain ⟨a,s⟩ := e
        simp only [stateAt, he]
        exact of_not_not fun off =>
          no ⟨i, lo, Nat.le_of_succ_le hi, a, s, he, Or.inr off⟩
  rcases chance with ⟨a,s,he,hc⟩ | off
  · exact no ⟨m, nm, le_rfl, a, s, he, Or.inl hc⟩
  · exact off (openAt m nm le_rfl)

/-- In one finite block every task has an occurrence or a disabled boundary.
Virtual boundaries in a finite tail represent its quiescent terminal state. -/
private theorem fair_block [Fintype P.Task] (fair : r.Fair P) (n : ℕ) :
    ∃ endAt > n, ∀ c, ∃ m, n ≤ m ∧ m < endAt ∧
      (r.TaskOccurs P c m ∨ ¬ P.Enabled c (r.stateAt m)) := by
  classical
  have chance (c : P.Task) : ∃ m, n ≤ m ∧
      (r.TaskOccurs P c m ∨ ¬ P.Enabled c (r.stateAt m)) := by
    rcases fair c with acts | off
    · obtain ⟨m, le, h⟩ := acts n
      exact ⟨m, le, Or.inl h⟩
    · obtain ⟨m, le, h⟩ := off n
      exact ⟨m, le, Or.inr h⟩
  choose visit after service using chance
  let M := max n (Finset.univ.sup visit)
  refine ⟨M+1, Nat.lt_succ_of_le (le_max_left ..), fun c => ?_⟩
  have h : visit c ≤ M := (Finset.le_sup (Finset.mem_univ c)).trans (le_max_right ..)
  exact ⟨visit c, after c, Nat.lt_succ_of_le h, service c⟩

/-- Retiming finite windows on a fixed path. From each epoch boundary take a
cut beyond that boundary and all windows opened so far. A window starting
inside an epoch then ends within two ticks, however many events it contains. -/
theorem clock_for_windows (r : Path S Act) (P : TaskPartition A) (finish : ℕ → ℕ)
    (tick : Duration) : ∃ time, r.Admissible P (fun _ => none) time ∧
      ∀ n, time (finish n) ≤ time n + (tick.val + tick.val) := by
  classical
  let next (e : ℕ) := max e ((Finset.range (e+1)).sup finish) + 1
  have advances e : e < next e := Nat.lt_succ_of_le (le_max_left ..)
  let epoch : ℕ → ℕ := Nat.rec 0 (fun _ e => next e)
  have grows : StrictMono epoch := strictMono_nat_of_lt_succ fun k => advances (epoch k)
  have lower (k : ℕ) : k ≤ epoch k := grows.id_le k
  let dec (n : ℕ) : DecidablePred (fun k => epoch k ≤ n) := fun k => Nat.decLe (epoch k) n
  let completed : ℕ → ℕ := fun n => @Nat.findGreatest (fun k => epoch k ≤ n) (dec n) n
  have reached (n : ℕ) : epoch (completed n) ≤ n :=
    @Nat.findGreatest_spec 0 _ (dec n) n (Nat.zero_le n) (show epoch 0 ≤ n from Nat.zero_le n)
  have counts {k n : ℕ} (h : epoch k ≤ n) : k ≤ completed n :=
    @Nat.le_findGreatest k _ (dec n) n ((lower k).trans h) h
  have mono : Monotone completed := fun _ _ h => counts ((reached _).trans h)
  have before (n : ℕ) : n < epoch (completed n + 1) :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ (counts h)
  have exactCount (k : ℕ) : completed (epoch k) = k :=
    le_antisymm (grows.le_iff_le.mp (reached _)) (counts le_rfl)
  let time (n : ℕ) : ℝ≥0 := completed n * tick.val
  have ordered : Monotone time := fun i j h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mono h)) (zero_le : 0 ≤ tick.val)
  refine ⟨time, ⟨?_, ordered, ?_, by simp⟩, ?_⟩
  · simp [time, completed]
  · intro _ b
    obtain ⟨k, hk⟩ := exists_nat_ge (b / tick.val)
    refine ⟨epoch k, le_trans ?_ (ordered (Nat.le_succ _))⟩
    simpa [time, exactCount] using (div_le_iff₀ tick.property).mp hk
  · intro n
    let k := completed n
    have mem : n ∈ Finset.range (epoch (k+1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (before n))
    have endBound : finish n ≤ epoch (k+2) :=
      (Finset.le_sup (f := finish) mem).trans ((le_max_right ..).trans (Nat.le_succ _))
    apply (ordered endBound).trans
    change (completed (epoch (k+2)) : ℝ≥0) * tick.val ≤ (k : ℝ≥0) * tick.val + _
    rw [exactCount (k+2), Nat.cast_add, add_mul, Nat.cast_ofNat, two_mul]

/-- Every fair path with finitely many tasks admits a divergent clock if two
ticks fit in each finite deadline. An epoch ends after a chance for every task.
An obligation beginning inside one epoch closes by the end of the next. -/
theorem clock_nonempty_of_finite_tasks [Fintype P.Task] (tick : Duration)
    (fits : ∀ c b, bound c = some b → tick.val + tick.val ≤ b.val) :
    Nonempty (Clock run bound) := by
  classical
  choose next _ block using fair_block run.2
  obtain ⟨time, base, window⟩ := clock_for_windows r P next tick
  refine ⟨⟨time, base.origin, base.mono, base.diverges, ?_⟩⟩
  intro c n b hb on
  obtain ⟨m, after, inside, chance⟩ := block n c
  obtain ⟨j, nj, jm, closes⟩ := close_of_chance after on chance
  exact ⟨j, nj, closes, (base.mono (Nat.succ_le_of_lt (jm.trans_lt inside))).trans
    ((window n).trans (add_le_add_right (fits c b hb) _))⟩

/-- Position of a label satisfying a specified observation predicate. -/
def EventAt (r : Path S Act) (p : Act → Prop) (n : ℕ) : Prop :=
  ∃ a s, r.events.get? n = some (a,s) ∧ p a

variable {p : Act → Prop}

noncomputable def firstOccurrence (seen : ∃ n, r.EventAt p n) : r.EventOccurrence := by
  classical
  refine ⟨Nat.find seen, ?_⟩
  obtain ⟨a,s,h,_⟩ := Nat.find_spec seen
  simp [h]

theorem firstOccurrence_spec (seen : ∃ n, r.EventAt p n) :
    r.EventAt p (firstOccurrence seen).val := by
  classical
  exact Nat.find_spec seen

theorem firstOccurrence_le (seen : ∃ n, r.EventAt p n) {n} (h : r.EventAt p n) :
    (firstOccurrence seen).val ≤ n := by
  classical
  exact Nat.find_min' seen h

/-- Select a member of a finite nonempty family attaining its latest position. -/
private theorem exists_latest {I : Type} [Fintype I] [Nonempty I] (pos : I → ℕ) :
    ∃ i, ∀ j, pos j ≤ pos i := by
  obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image pos Finset.univ_nonempty
  exact ⟨i, fun j => h j (Finset.mem_univ j)⟩

noncomputable def latestOccurrence {I : Type} [Fintype I] [Nonempty I]
    (e : I → r.EventOccurrence) : r.EventOccurrence :=
  e (exists_latest fun i => (e i).val).choose

theorem latestOccurrence_spec {I : Type} [Fintype I] [Nonempty I] (e : I → r.EventOccurrence) :
    (∃ i, latestOccurrence e = e i) ∧ ∀ j, (e j).val ≤ (latestOccurrence e).val :=
  ⟨⟨_, rfl⟩, (exists_latest fun i => (e i).val).choose_spec⟩

theorem poststate {n a s} (he : r.events.get? n = some (a,s)) : r.stateAt (n+1) = s := by
  simp [stateAt, he]

/-- Transport a forward invariant between arbitrary boundaries of a path. -/
theorem preserves_from (legal : r.Legal A) {Q : S → Prop}
    (step : ∀ {s a t}, A.step s a t → Q s → Q t) {n m} (le : n ≤ m)
    (h : Q (r.stateAt n)) : Q (r.stateAt m) := by
  induction le with
  | refl => exact h
  | @step j _ ih =>
    cases he : r.events.get? j with
    | none => simpa [stateAt, he] using ih
    | some e =>
      obtain ⟨a,s⟩ := e
      rw [poststate he]
      exact step (legal _ _ _ he) ih

/-- Monotonicity makes the earliest closing event timely, including its
incoming time gap from the preceding event or the initial boundary. -/
theorem Admissible.firstClose {bound : P.Task → Option Duration} {time} (clock : r.Admissible P bound time)
    {c n b} (hb : bound c = some b) (on : P.Enabled c (r.stateAt n)) :
    ∃ j, n ≤ j ∧ r.Closes P c j ∧ time (j+1) ≤ time n + b.val ∧
      ∀ i, n ≤ i → i < j → ¬ r.Closes P c i := by
  classical
  obtain ⟨k, nk, close, due⟩ := clock.wait c n b hb on
  have existsClose : ∃ i, n ≤ i ∧ r.Closes P c i := ⟨k, nk, close⟩
  have first := Nat.find_spec existsClose
  have le := Nat.find_min' existsClose (And.intro nk close)
  exact ⟨_, first.1, first.2, (clock.mono (Nat.succ_le_succ le)).trans due,
    fun _ lo lt h => Nat.find_min existsClose lt ⟨lo,h⟩⟩

/-- A permanently enabled task with a finite deadline must actually act. -/
theorem Admissible.service {bound : P.Task → Option Duration} {time} (clock : r.Admissible P bound time)
    {c n b} (hb : bound c = some b) (on : ∀ m, n ≤ m → P.Enabled c (r.stateAt m)) :
    ∃ j, n ≤ j ∧ r.TaskOccurs P c j ∧ time (j+1) ≤ time n + b.val := by
  obtain ⟨j,le,⟨a,s,he,mem | off⟩,due⟩ := clock.wait c n b hb (on n le_rfl)
  · exact ⟨j,le,⟨a,s,he,mem⟩,due⟩
  · exact (off (poststate he ▸ on (j+1) (le.trans (Nat.le_succ _)))).elim

end Path
end DistributedAlgorithms.IOA
