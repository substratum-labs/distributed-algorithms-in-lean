import DistributedAlgorithms.MutualExclusion.PetersonNPTiming

/-! Lynch §10.5.2, Theorem 10.17, p. 289. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP
open IOA

variable {m : Nat} {U : Collection (signature m)} {P : TaskPartition (closed (machine m) U)}
  {r : Path (Config U) (Label (signature m))}

theorem active_iff_enabled {s : Config U} (reach : Reachable (machine m) U s) (i : Id m) :
    Active (regionAt U s i) ↔ Enabled (machine m) U s i := by
  have inv := reachable_invariant reach
  have scan := inv.scan i
  rw [enabled_iff_local, (inv.aligned i).2.1, (inv.aligned i).2.2]
  generalize localPC s i = p at *
  constructor
  · intro on
    cases p with
    | rem | critical => cases on <;> contradiction
    | setFlag k => exact ⟨.access _ .setFlag,k,rfl⟩
    | setTurn k => exact ⟨.access _ (.setTurn k),rfl⟩
    | checkTurn k => exact ⟨.access _ (.checkTurn k),rfl⟩
    | checkFlag k S =>
      have fresh : ∃ j, j ∉ S := by
        by_contra! full
        exact scan.2 (Finset.eq_univ_of_forall full)
      obtain ⟨j,unread⟩ := fresh
      exact ⟨.access _ (.checkFlag j),k,S,rfl,fun eq => unread (eq ▸ scan.1),unread⟩
    | leaveTry => exact ⟨.port .output .grant,_,rfl,rfl⟩
    | reset => exact ⟨.access _ .reset,rfl⟩
    | leaveExit => exact ⟨.port .output .done,_,rfl,rfl⟩
  · rintro ⟨op,ready⟩
    cases op with
    | internal a => exact nomatch a
    | user => exact ready.elim
    | port d b => cases d with
      | input => exact ready.elim
      | output =>
        cases b <;> obtain ⟨q,src,_⟩ := ready <;> cases p <;>
          first | exact .inl rfl | exact .inr rfl | cases src
    | access x a =>
      change a.ready p.encode.pc at ready
      rw [PC.decode_encode] at ready
      cases a with
      | setFlag => obtain ⟨k,rfl⟩ := ready; exact .inl rfl
      | checkFlag => obtain ⟨k,S,rfl,_⟩ := ready; exact .inl rfl
      | checkTurn | setTurn => subst p; exact .inl rfl
      | reset => subst p; exact .inr rfl

/-- The clock construction uses local enabledness and the process task's
weak fairness, including at a padded terminal boundary of a finite run. -/
theorem lockout_free (classes : ProcessTasks P) : LockoutFree P := by
  let delay : Duration := ⟨1,zero_lt_one⟩
  apply lockoutFree_of_time_bounds _ (theorem_10_16 delay delay) (exit_time_bound delay)
  intro r fair s i
  exact eventually_active_step_of_enabled
    (fun k j => (active_iff_enabled (reachable_at fair.1 k) j).mp) classes fair

private theorem held_until_release (run : r.IsExecution (closed (machine m) U)) {s i}
    (held : At r s i = .critical) (never : ¬ ∃ j ≥ s, RequestAt r j i .release)
    {u} (su : s ≤ u) : At r u i = .critical := by
  induction su with
  | refl => exact held
  | @step j sj ih =>
    cases e : r.events.get? j with
    | none => simpa only [At,Path.stateAt,e] using ih
    | some ev =>
      obtain ⟨⟨a,op⟩,t⟩ := ev
      have cy := reachable_cyclic (reachable_at run j) (run.2 _ _ _ e)
      rw [At,Path.poststate e]
      by_cases eq : i = a
      · subst a
        cases op with
        | port d b => cases d with
          | input => cases b with
            | tryEntry => cases ih.symm.trans cy.1.1
            | release => exact (never ⟨j,sj,t,e⟩).elim
          | output => cases b <;> cases ih.symm.trans cy.1.1
        | _ => exact cy.1.trans ih
      · exact (cy.2 i eq).trans ih

/-- If no grant occurs after k, any permanent holder must already hold at k
and cannot release there or later. Earlier completed residences are harmless. -/
private theorem holders_return_of_no_grant (run : r.IsExecution (closed (machine m) U)) (k)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release)
    (never : ¬ ∃ j ≥ k, Emits r j .grant) : HoldersReturn r := by
  intro s i held
  by_contra retained
  have prior {a b} (ka : k ≤ a) (ab : a ≤ b) (hb : At r b i = .critical) :
      At r a i = .critical := by
    by_contra outside
    obtain ⟨g,ag,_,out⟩ := grant_in_interval run ab outside hb
    exact never ⟨g,ka.trans ag,i,out⟩
  have stays {b} (sb : s ≤ b) := held_until_release run held retained sb
  obtain ⟨j,kj,t,e⟩ := returns i
    (prior le_rfl (le_max_left k s) (stays (le_max_right k s)))
  have back := prior (a := j+1) (kj.trans (Nat.le_succ _))
    (le_max_left _ s) (stays (le_max_right _ s))
  rw [At,Path.poststate e] at back
  cases ((U.sends (run.2 _ _ _ e).2.1).2).symm.trans back

/-- Entry progress needs only the holders at the specified boundary to
return. A later permanent holder would itself witness a later grant. -/
theorem entry_progress (classes : ProcessTasks P) (fair : r.IsFairExecution P) (k)
    (waiting : ∃ i, At r k i = .trying)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release) :
    ∃ j ≥ k, Emits r j .grant := by
  by_contra never
  obtain ⟨i,wait⟩ := waiting
  obtain ⟨j,kj,out⟩ := (lockout_free classes r fair).1
    (holders_return_of_no_grant fair.1 k returns never) k i wait
  exact never ⟨j,kj,i,out⟩

theorem solves (m : Nat) : Solves (machine m) where
  mutex _ _ reach := lemma_10_15 reach
  wellFormed _ _ reach _ _ _ st := (reachable_cyclic reach st).1.1
  quiescent _ _ reach i off := fun enabled => off ((active_iff_enabled reach i).mpr enabled)
  entryProgress _ _ classes _ fair k waiting clear :=
    entry_progress classes fair k waiting (fun i h => (clear i h).elim)
  exitProgress _ _ classes r fair k := by
    rintro ⟨i,h⟩
    obtain ⟨j,kj,out⟩ := (lockout_free classes r fair).2 k i h
    exact ⟨j,kj,i,out⟩

/-- PetersonNP solves the mutual exclusion problem and is lockout-free. -/
theorem theorem_10_17 (m : Nat) : Solves (machine m) ∧
    ∀ (U : Collection (signature m)) (P : TaskPartition (closed (machine m) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves m,fun _ _ => lockout_free⟩

end DistributedAlgorithms.MutualExclusion.PetersonNP
