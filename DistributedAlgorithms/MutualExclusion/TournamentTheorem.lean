import DistributedAlgorithms.MutualExclusion.TournamentTiming

/-! Lynch §10.5.3, Theorem 10.20, p. 293. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA
open scoped NNReal

variable {h : Nat} {U : Collection (signature h)} {P : TaskPartition (closed (machine h) U)}
  {r : Path (Config U) (Label (signature h))}

theorem active_iff_enabled {s : Config U} (reach : Reachable (machine h) U s) (i : Leaf h) :
    Active (regionAt U s i) ↔ Enabled (machine h) U s i := by
  have inv := reachable_invariant reach
  have scan : ScanOK i (s.1.proc i) := inv.scan i
  rw [enabled_iff_local, (inv.aligned i).2]
  change Active (s.1.proc i).region ↔ ∃ op, locallyReady (machine h) (s.1.proc i) op
  generalize s.1.proc i = p at scan ⊢
  constructor
  · intro on
    cases p with
    | rem | critical => rcases on with hr | hr <;> cases hr
    | round k phase =>
      cases phase with
      | setFlag => exact ⟨.access (.flag i) (.setFlag k), rfl⟩
      | setTurn => exact ⟨.access (.turn (comp i k)) (.setTurn k), rfl⟩
      | scan R L =>
        obtain ⟨⟨j, hjR⟩, hsub, _⟩ := scan
        have hjOpp : j ∈ opponents i k := hsub hjR
        have peer : j ≠ i := fun eq =>
          (mem_opponents.mp hjOpp).2 (congrArg (fun x => role x k) eq)
        exact ⟨.access (.flag j) (.readFlag k j peer), R, L, rfl, hjR, hjOpp⟩
      | testTurn => exact ⟨.access (.turn (comp i k)) (.readTurn k), rfl⟩
    | grant => exact ⟨.port .output .grant, .critical, rfl, rfl⟩
    | reset => exact ⟨.access (.flag i) .reset, rfl⟩
    | done => exact ⟨.port .output .done, .rem, rfl, rfl⟩
  · rintro ⟨op, ready⟩
    cases op with
    | internal a => exact nomatch a
    | user => exact ready.elim
    | port d b =>
      cases d with
      | input => exact ready.elim
      | output =>
        dsimp [locallyReady, machine, portRule] at ready
        cases b with
        | grant =>
          obtain ⟨_, hp, _⟩ := ready
          rw [hp]
          exact .inl rfl
        | done =>
          obtain ⟨_, hp, _⟩ := ready
          rw [hp]
          exact .inr rfl
    | access x a =>
      dsimp [locallyReady, machine] at ready
      cases a with
      | setFlag k | setTurn k | readTurn k =>
        dsimp [Access.ready] at ready
        rw [ready]
        exact .inl rfl
      | readFlag k j peer =>
        dsimp [Access.ready] at ready
        obtain ⟨R, L, hp, _, _⟩ := ready
        rw [hp]
        exact .inl rfl
      | reset =>
        dsimp [Access.ready] at ready
        rw [ready]
        exact .inr rfl

private theorem done_pre (run : r.IsExecution (closed (machine h) U)) {j : Nat} {i : Leaf h}
    (out : ReplyAt r j i .done) : pc r j i = .done := by
  obtain ⟨t, e⟩ := out
  exact (run.2 _ _ _ e).1.1.1.1

/-- Identify the real event behind a change of instruction in the exit region. -/
private theorem exit_change (run : r.IsExecution (closed (machine h) U)) {j : Nat} {i : Leaf h}
    (exiting : (pc r j i).region = .exit) (diff : pc r (j + 1) i ≠ pc r j i) :
    (pc r j i = .reset ∧ ∃ t, r.events.get? j = some (⟨i, .access (.flag i) .reset⟩, t)) ∨
      ReplyAt r j i .done := by
  cases e : r.events.get? j with
  | none => exact (diff (by simp [pc, Path.stateAt, e])).elim
  | some ev =>
    obtain ⟨⟨a, op⟩, t⟩ := ev
    have st := run.2 _ _ _ e
    simp only [pc, Path.poststate e] at diff
    by_cases eq : i = a
    · subst a
      have reg : At r j i = .exit := (region_eq run j i).trans exiting
      cases op with
      | internal a => exact nomatch a
      | user => exact (diff st.1.1.1).elim
      | port d b =>
        cases d with
        | input =>
          have src := (U.sends st.2.1).1
          cases b <;> cases reg.symm.trans src
        | output =>
          cases b with
          | grant =>
            have hp : pc r j i = .grant := st.1.1.1.1
            rw [hp] at exiting
            cases exiting
          | done => exact .inr ⟨t, e⟩
      | access x a =>
        have ready : Access.ready a (pc r j i) := st.1.1.1
        cases a with
        | reset =>
          dsimp [Access.ready] at ready
          exact .inl ⟨ready, t, rfl⟩
        | setFlag k | setTurn k | readTurn k =>
          dsimp [Access.ready] at ready
          rw [ready] at exiting
          cases exiting
        | readFlag k b peer =>
          dsimp [Access.ready] at ready
          obtain ⟨R, L, hp, _, _⟩ := ready
          rw [hp] at exiting
          cases exiting
    · exact (diff (st.1.2 i eq)).elim

/-- From this release the process writes zero, then emits its matching done.
Each of the two controlled steps uses one process delay, regardless of peers. -/
theorem exit_steps (run : r.IsExecution (closed (machine h) U)) {time : Nat → ℝ≥0} {ℓ : Duration}
    (steps : ProcessTiming P r time ℓ) {k : Nat} {i : Leaf h}
    (rel : RequestAt r k i .release) :
    ∃ a ≥ k + 1, (∃ t, r.events.get? a = some (⟨i, .access (.flag i) .reset⟩, t)) ∧
      time (a + 1) ≤ time (k + 1) + ℓ.val ∧ ∃ b > a,
      FirstFrom (fun j => ReplyAt r j i .done) (k + 1) b ∧ time (b + 1) ≤ time (a + 1) + ℓ.val := by
  obtain ⟨a, ka, before, diff, mv, due⟩ :=
    next_change run steps (timing_release_post run rel) (.inr rfl)
  have pre : pc r a i = .reset := by apply before <;> omega
  have event := exit_change run (by rw [pre]; rfl) (fun eq => diff (eq.trans pre))
  have reset := event.resolve_right (by intro out; cases pre.symm.trans (done_pre run out))
  obtain ⟨b, ab, after, diff', _, due'⟩ :=
    next_change run steps (reset_move mv diff).1 (.inr rfl)
  have leave : pc r b i = .done := by apply after <;> omega
  have event' := exit_change run (by rw [leave]; rfl) (fun eq => diff' (eq.trans leave))
  have out := event'.resolve_left (by intro hl; cases leave.symm.trans hl.1)
  refine ⟨a, ka, reset.2, due, b, by omega, ⟨by omega, out, ?_⟩, due'⟩
  intro j kj jb earlier
  by_cases ja : j ≤ a
  · have atj : pc r j i = .reset := by apply before <;> omega
    cases atj.symm.trans (done_pre run earlier)
  · obtain ⟨t, he⟩ := earlier
    have changed := owned_changes run
      (show r.EventAt (Owned i) j from ⟨⟨i, .port .output .done⟩, t, he, rfl, rfl⟩)
    have atj1 : pc r (j + 1) i = .done := by apply after <;> omega
    have atj : pc r j i = .done := by apply after <;> omega
    exact changed (atj1.trans atj.symm)

theorem exit_time_bound (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := by
  intro r fair time steps k i rel
  obtain ⟨a, _, _, due, b, _, first, last⟩ := exit_steps fair.1 steps rel
  exact ⟨b, first, last.trans (by rw [two_mul, ← add_assoc]; exact add_le_add due le_rfl)⟩

/-- The clock construction uses local enabledness and the process task's
weak fairness, including at a padded terminal boundary of a finite run. -/
theorem lockout_free (classes : ProcessTasks P) : LockoutFree P := by
  let delay : Duration := ⟨1, zero_lt_one⟩
  apply lockoutFree_of_time_bounds _ (theorem_10_19 delay delay) (exit_time_bound delay)
  intro r fair s i
  exact eventually_active_step_of_enabled
    (fun k j => (active_iff_enabled (reachable_at fair.1 k) j).mp) classes fair

private theorem held_until_release (run : r.IsExecution (closed (machine h) U))
    {s : Nat} {i : Leaf h} (held : At r s i = .critical)
    (never : ¬ ∃ j ≥ s, RequestAt r j i .release) {u : Nat} (su : s ≤ u) :
    At r u i = .critical := by
  induction su with
  | refl => exact held
  | @step j sj ih =>
    cases e : r.events.get? j with
    | none => simpa only [At, Path.stateAt, e] using ih
    | some ev =>
      obtain ⟨⟨a, op⟩, t⟩ := ev
      have st := run.2 _ _ _ e
      rw [At, Path.poststate e]
      by_cases eq : i = a
      · subst a
        cases op with
        | internal a => exact nomatch a
        | user => exact (U.silent st.2.1).trans ih
        | access x a => exact (congrArg U.region st.2.1).trans ih
        | port d b =>
          cases d with
          | input =>
            cases b with
            | tryEntry => cases ih.symm.trans (U.sends st.2.1).1
            | release => exact (never ⟨j, sj, t, e⟩).elim
          | output =>
            have crit : (pc r j i).region = .critical := (region_eq run j i).symm.trans ih
            cases b with
            | grant =>
              have hp : pc r j i = .grant := st.1.1.1.1
              rw [hp] at crit
              cases crit
            | done =>
              have hp : pc r j i = .done := st.1.1.1.1
              rw [hp] at crit
              cases crit
      · exact (congrArg U.region (st.2.2 i eq)).trans ih

/-- If no grant occurs after k, any permanent holder must already hold at k
and cannot release there or later. Earlier completed residences are harmless. -/
private theorem holders_return_of_no_grant (run : r.IsExecution (closed (machine h) U)) (k : Nat)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release)
    (never : ¬ ∃ j ≥ k, Emits r j .grant) : HoldersReturn r := by
  intro s i held
  by_contra retained
  have prior {a b} (ka : k ≤ a) (ab : a ≤ b) (hb : At r b i = .critical) :
      At r a i = .critical := by
    by_contra outside
    obtain ⟨g, ag, _, out⟩ := timing_grant_in_interval run ab outside hb
    exact never ⟨g, ka.trans ag, i, out⟩
  have stays {b} (sb : s ≤ b) := held_until_release run held retained sb
  obtain ⟨j, kj, t, e⟩ := returns i
    (prior le_rfl (le_max_left k s) (stays (le_max_right k s)))
  have back := prior (a := j + 1) (kj.trans (Nat.le_succ _))
    (le_max_left _ s) (stays (le_max_right _ s))
  rw [At, Path.poststate e] at back
  cases ((U.sends (run.2 _ _ _ e).2.1).2).symm.trans back

/-- Entry progress needs only the holders at the specified boundary to
return. A later permanent holder would itself witness a later grant. -/
theorem entry_progress (classes : ProcessTasks P) (fair : r.IsFairExecution P) (k : Nat)
    (waiting : ∃ i, At r k i = .trying)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release) :
    ∃ j ≥ k, Emits r j .grant := by
  by_contra never
  obtain ⟨i, wait⟩ := waiting
  obtain ⟨j, kj, out⟩ := (lockout_free classes r fair).1
    (holders_return_of_no_grant fair.1 k returns never) k i wait
  exact never ⟨j, kj, i, out⟩

theorem solves (h : Nat) : Solves (machine h) where
  mutex _ _ reach := lemma_10_18 reach
  wellFormed _ s reach i b _ st := by
    have reg := ((reachable_invariant reach).aligned i).2
    cases b with
    | grant =>
      have hp : localPC s i = .grant := st.1.1.1.1
      rw [reg, hp]
      rfl
    | done =>
      have hp : localPC s i = .done := st.1.1.1.1
      rw [reg, hp]
      rfl
  quiescent _ _ reach i off := fun enabled => off ((active_iff_enabled reach i).mpr enabled)
  entryProgress _ _ classes _ fair k waiting clear :=
    entry_progress classes fair k waiting (fun i hi => (clear i hi).elim)
  exitProgress _ _ classes r fair k := by
    rintro ⟨i, hi⟩
    obtain ⟨j, kj, out⟩ := (lockout_free classes r fair).2 k i hi
    exact ⟨j, kj, i, out⟩

/-- Lynch §10.5.3, Theorem 10.20. The split-register tournament meets the basic
mutual exclusion specification and gives each process lockout freedom under process-task fairness. -/
theorem theorem_10_20 (h : Nat) : Solves (machine h) ∧
    ∀ (U : Collection (signature h)) (P : TaskPartition (closed (machine h) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves h, fun _ _ => lockout_free⟩

end DistributedAlgorithms.MutualExclusion.Tournament
