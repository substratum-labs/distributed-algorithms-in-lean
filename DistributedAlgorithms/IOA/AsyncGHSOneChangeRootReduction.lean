import DistributedAlgorithms.IOA.AsyncGHSChangeRootOrigin
import DistributedAlgorithms.IOA.AsyncGHSRoutingCharge
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- While a process's outbox is nonempty across `[lo, hi)`, no internal handler
can fire at `i` (and every other local step preserves `level`), so
`(r.stateAt hi (.inl i)).level = (r.stateAt lo (.inl i)).level`. -/
theorem nonempty_outbox_interval_preserves_level
    (run : r.IsExecution (network G)) {i lo hi} (hle : lo ≤ hi)
    (nonempty : ∀ k, lo ≤ k → k < hi → (r.stateAt k (.inl i)).outbox ≠ []) :
    (r.stateAt hi (.inl i)).level = (r.stateAt lo (.inl i)).level := by
  induction hle with
  | refl => rfl
  | @step k hlk ih =>
    have hprev := ih (fun m hlm hmk => nonempty m hlm (Nat.lt_trans hmk (Nat.lt_succ_self k)))
    rw [← hprev]
    cases ev : r.events.get? k with
    | none => simp only [Path.stateAt, ev]
    | some st =>
      obtain ⟨act, u⟩ := st
      have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, ev]
      rw [post]
      have part := (run.2 k act u ev).2 (.inl i)
      unfold Participates at part
      split at part
      · rw [part]
      · have actual : localStep G i (r.stateAt k (.inl i)) act (u (.inl i)) := by
          simpa [endpoints, process, PointToPoint.family, PointToPoint.role, PointToPoint.control] using part
        cases act with
        | invoke j _ =>
          obtain ⟨rfl, hEq⟩ := actual
          rw [hEq]
          unfold wakeInput
          cases hst : (r.stateAt k (.inl j)).stopped
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact wake_keeps_level_of_sleep_zero (s := r.stateAt k (.inl j))
              (fun asleep => coreless_level_invariant.stateAt run k j
                (sleeping_core_invariant.stateAt run k j asleep))
          · simp only [↓reduceIte]
        | stop j =>
          obtain ⟨_, hEq⟩ := actual
          rw [hEq]
        | internal j _ =>
          obtain ⟨_, _, _, _, hOut, _⟩ := actual
          exact (nonempty k hlk (Nat.lt_succ_self k) hOut).elim
        | send p m =>
          obtain ⟨_, _, _, _, hEq⟩ := actual
          rw [hEq]
        | receive p m =>
          obtain ⟨_, hEq⟩ := actual
          rw [hEq]
        | respond _ x => exact nomatch x

/-- A `ChangeRootTrigger` service (handling `.changeRoot` or a winning parent
`.report`) preserves the servicing process's installed `level`. -/
theorem changeRoot_trigger_preserves_level
    (run : r.IsExecution (network G)) {i j p m u tail}
    (ev : r.events.get? j = some (.internal i (), u))
    (head : (r.stateAt j (.inl i)).inbox = (p, m) :: tail)
    (trig : ChangeRootTrigger (r.stateAt j (.inl i)) p m) :
    (r.stateAt (j + 1) (.inl i)).level = (r.stateAt j (.inl i)).level := by
  have post : r.stateAt (j + 1) = u := by simp only [Path.stateAt, ev]
  rw [post, service_head_effect run.2 ev head]
  rcases trig with rfl | ⟨v, rfl, hpar, hns, himp⟩
  · unfold dispatch followBest
    dsimp only
    split
    · rfl
    · split <;> rfl
  · unfold dispatch receiveReport
    dsimp only
    rw [hpar, ite_eq_right (by simp), ite_eq_right hns, ite_eq_left himp]
    unfold followBest
    split
    · rfl
    · split <;> rfl

/-- Under `noDrop` at `i`, two physical `.changeRoot` sends by `i` at `a < b`
with `¬ level(a, i) < level(b, i)` trace to strictly ordered `ChangeRootTrigger`
staging services `j1 < a < j2 < b` across which `i`'s installed level is
constantly `L := level(a, i)`, together with either an intervening level-`L`
`Initiate` service at `i` in `(j1, j2)` or `NoInstallation r i (j1 + 1) j2`. -/
theorem two_changeRoot_sends_at_same_level_reduction
    (run : r.IsExecution (network G)) {i a b p q t u}
    (noDropI : ∀ k, (r.stateAt k (.inl i)).level ≤ (r.stateAt (k + 1) (.inl i)).level)
    (hab : a < b)
    (hp : G.source p = i) (hq : G.source q = i)
    (sentA : r.events.get? a = some (.send p .changeRoot, t))
    (sentB : r.events.get? b = some (.send q .changeRoot, u))
    (notLt : ¬ (r.stateAt a (.inl i)).level < (r.stateAt b (.inl i)).level) :
    let L := (r.stateAt a (.inl i)).level
    ∃ j1 j2 u1 p1 m1 tail1 u2 p2 m2 tail2,
      j1 < a ∧ a < j2 ∧ j2 < b ∧
      (∀ k, j1 ≤ k → k ≤ b → (r.stateAt k (.inl i)).level = L) ∧
      r.events.get? j1 = some (.internal i (), u1) ∧
      (r.stateAt j1 (.inl i)).inbox = (p1, m1) :: tail1 ∧
      (r.stateAt j1 (.inl i)).bestHop = some p ∧
      HasBranch (r.stateAt j1) i p ∧
      ChangeRootTrigger (r.stateAt j1 (.inl i)) p1 m1 ∧
      r.events.get? j2 = some (.internal i (), u2) ∧
      (r.stateAt j2 (.inl i)).inbox = (p2, m2) :: tail2 ∧
      (r.stateAt j2 (.inl i)).bestHop = some q ∧
      HasBranch (r.stateAt j2) i q ∧
      ChangeRootTrigger (r.stateAt j2 (.inl i)) p2 m2 ∧
      ((∃ inst r_in f mode u_in tail_in,
          j1 < inst ∧ inst < j2 ∧
          r.events.get? inst = some (.internal i (), u_in) ∧
          (r.stateAt inst (.inl i)).inbox = (r_in, .initiate L f mode) :: tail_in) ∨
       NoInstallation r i (j1 + 1) j2) := by
  intro L
  obtain ⟨j1, hj1a, u1, p1, m1, tail1, ev1, head1, best1, br1, trig1, win1⟩ :=
    sent_changeRoot_has_staging_window run sentA
  obtain ⟨j2, hj2b, u2, p2, m2, tail2, ev2, head2, best2, br2, trig2, win2⟩ :=
    sent_changeRoot_has_staging_window run sentB
  rw [hp] at ev1 head1 best1 br1 trig1 win1
  rw [hq] at ev2 head2 best2 br2 trig2 win2
  -- Show `a < j2`: otherwise `j2 < a + 1 ≤ b`, so `(q, .changeRoot)` is in outbox at `a + 1`,
  -- contradicting `physical_changeRoot_drains_source` at `a`.
  have haj2 : a < j2 := by
    by_contra hle
    have hj2leA : j2 ≤ a := Nat.le_of_not_lt hle
    have hmem : (q, Packet.changeRoot) ∈ (r.stateAt (a + 1) (.inl i)).outbox :=
      win2 (a + 1) (Nat.lt_succ_of_le hj2leA) (Nat.succ_le_of_lt hab)
    have hpostA : r.stateAt (a + 1) = t := by simp only [Path.stateAt, sentA]
    rw [hpostA] at hmem
    have hdrain := physical_changeRoot_drains_source run sentA q
    rw [hp] at hdrain
    exact hdrain hmem
  -- Level is constant `L` on `[j1, b]`.
  have hMono : ∀ {m n}, m ≤ n →
      (r.stateAt m (.inl i)).level ≤ (r.stateAt n (.inl i)).level := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (noDropI k)
  have hLevEqAB : (r.stateAt b (.inl i)).level = L :=
    le_antisymm (Nat.le_of_not_lt notLt) (hMono (Nat.le_of_lt hab))
  have hLevJ1Succ : (r.stateAt (j1 + 1) (.inl i)).level = L := by
    have hWin := nonempty_outbox_interval_preserves_level run (Nat.succ_le_of_lt hj1a)
      (fun k hk1 hka => by
        have hmem := win1 k hk1 (Nat.le_of_lt hka)
        intro hempty
        rw [hempty] at hmem
        exact List.not_mem_nil hmem)
    exact hWin.symm
  have hLevJ1 : (r.stateAt j1 (.inl i)).level = L := by
    have htr := changeRoot_trigger_preserves_level run ev1 head1 trig1
    omega
  have hConst : ∀ k, j1 ≤ k → k ≤ b → (r.stateAt k (.inl i)).level = L := by
    intro k hjk hkb
    have h1 := hMono hjk
    have h2 := hMono hkb
    omega
  refine ⟨j1, j2, u1, p1, m1, tail1, u2, p2, m2, tail2,
    hj1a, haj2, hj2b, hConst, ev1, head1, best1, br1, trig1,
    ev2, head2, best2, br2, trig2, ?_⟩
  by_cases hNoInst : NoInstallation r i (j1 + 1) j2
  · exact Or.inr hNoInst
  · left
    -- Unpack `¬ NoInstallation r i (j1 + 1) j2`.
    unfold NoInstallation at hNoInst
    have hEx : ∃ inst, j1 + 1 ≤ inst ∧ inst < j2 ∧
        ∃ r_in lev f mode u_in tail_in,
          r.events.get? inst = some (.internal i (), u_in) ∧
          (r.stateAt inst (.inl i)).inbox = (r_in, .initiate lev f mode) :: tail_in := by
      by_contra hNone
      apply hNoInst
      intro inst hlo hhi u_in r_in lev f mode tail_in evIn headIn
      exact hNone ⟨inst, hlo, hhi, r_in, lev, f, mode, u_in, tail_in, evIn, headIn⟩
    obtain ⟨inst, hlo, hhi, r_in, lev, f, mode, u_in, tail_in, evIn, headIn⟩ := hEx
    have hPostIn : (r.stateAt (inst + 1) (.inl i)).level = lev := by
      have postI : r.stateAt (inst + 1) = u_in := by simp only [Path.stateAt, evIn]
      rw [postI, service_head_effect run.2 evIn headIn]
      exact dispatch_initiate_sets_level ..
    have hLevEq : lev = L := by
      have h1 := hConst (inst + 1) (by omega) (by omega)
      omega
    subst hLevEq
    exact ⟨inst, r_in, f, mode, u_in, tail_in, by omega, hhi, evIn, headIn⟩

/-- Wrapper matching the exact `oneChangeRootPerLevel` hypothesis of
`fair_execution_reaches_mst_and_core_leader` and `physical_packets_le_five_n_log_n`:
under `noDrop`, either `oneChangeRootPerLevel` holds globally, or some node `i`
has two `.changeRoot` sends at the same level `L` with either an intervening
same-level `Initiate` reinstallation or two `ChangeRootTrigger` services in the
same installation epoch. -/
theorem oneChangeRootPerLevel_or_same_level_reinstall_or_double_trigger
    (run : r.IsExecution (network G))
    (noDrop : ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level) :
    (∀ a b, a < b → ∀ p q t u,
      G.source p = G.source q →
      r.events.get? a = some (.send p .changeRoot, t) →
      r.events.get? b = some (.send q .changeRoot, u) →
      (r.stateAt a (.inl (G.source p))).level < (r.stateAt b (.inl (G.source q))).level) ∨
    (∃ i L a b p q j1 j2,
      j1 < a ∧ a < j2 ∧ j2 < b ∧
      G.source p = i ∧ G.source q = i ∧
      (∀ k, j1 ≤ k → k ≤ b → (r.stateAt k (.inl i)).level = L) ∧
      ((∃ inst r_in f mode u_in tail_in,
          j1 < inst ∧ inst < j2 ∧
          r.events.get? inst = some (.internal i (), u_in) ∧
          (r.stateAt inst (.inl i)).inbox = (r_in, .initiate L f mode) :: tail_in) ∨
       (NoInstallation r i (j1 + 1) j2 ∧
        (∃ u1 p1 m1 tail1,
          r.events.get? j1 = some (.internal i (), u1) ∧
          (r.stateAt j1 (.inl i)).inbox = (p1, m1) :: tail1 ∧
          ChangeRootTrigger (r.stateAt j1 (.inl i)) p1 m1) ∧
        (∃ u2 p2 m2 tail2,
          r.events.get? j2 = some (.internal i (), u2) ∧
          (r.stateAt j2 (.inl i)).inbox = (p2, m2) :: tail2 ∧
          ChangeRootTrigger (r.stateAt j2 (.inl i)) p2 m2)))) := by
  by_cases hOne : ∀ a b, a < b → ∀ p q t u,
      G.source p = G.source q →
      r.events.get? a = some (.send p .changeRoot, t) →
      r.events.get? b = some (.send q .changeRoot, u) →
      (r.stateAt a (.inl (G.source p))).level < (r.stateAt b (.inl (G.source q))).level
  · exact Or.inl hOne
  · right
    have hEx : ∃ a b p q t u,
        a < b ∧ G.source p = G.source q ∧
        r.events.get? a = some (.send p .changeRoot, t) ∧
        r.events.get? b = some (.send q .changeRoot, u) ∧
        ¬ (r.stateAt a (.inl (G.source p))).level < (r.stateAt b (.inl (G.source q))).level := by
      by_contra hNone
      apply hOne
      intro a b hab p q t u hsrc sa sb
      by_contra hnot
      exact hNone ⟨a, b, p, q, t, u, hab, hsrc, sa, sb, hnot⟩
    obtain ⟨a, b, p, q, t, u, hab, hsrc, sa, sb, hnot⟩ := hEx
    let i := G.source p
    have hp : G.source p = i := rfl
    have hq : G.source q = i := hsrc.symm
    rw [hp, hq] at hnot
    obtain ⟨j1, j2, u1, p1, m1, tail1, u2, p2, m2, tail2,
      hj1a, haj2, hj2b, hConst, ev1, head1, _, _, trig1, ev2, head2, _, _, trig2, hRest⟩ :=
      two_changeRoot_sends_at_same_level_reduction run (fun k => noDrop k i) hab hp hq sa sb hnot
    refine ⟨i, (r.stateAt a (.inl i)).level, a, b, p, q, j1, j2,
      hj1a, haj2, hj2b, hp, hq, hConst, ?_⟩
    rcases hRest with hInst | hNoInst
    · exact Or.inl hInst
    · exact Or.inr ⟨hNoInst, ⟨u1, p1, m1, tail1, ev1, head1, trig1⟩,
        ⟨u2, p2, m2, tail2, ev2, head2, trig2⟩⟩

end DistributedAlgorithms.GHS.Protocol

