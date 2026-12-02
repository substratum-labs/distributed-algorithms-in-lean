import DistributedAlgorithms.MutualExclusion.TicketME.Sim
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.40:
end-to-end verification of the finite modulo-`n` `TicketME` mutual exclusion
algorithm for every `n > 0`, transferring safety, progress, individual exit
service, explicit FIFO by `enter` order, and `BoundedBypass 1` from `QueueME`
via Lemma 10.45 (`InfInv`) and Lemma 10.46 (`SimRel`).

Also includes concrete distinguishing wraparound witnesses for `n = 1` (full
ticket window where finite `next = granted` while the ghost queue is nonempty)
and `n = 2` (wraparound of `next` and `granted` without false `test` match). -/
namespace DistributedAlgorithms.MutualExclusion.TicketME

open IOA SharedMemory.LocalReplay

set_option allowUnsafeReducibility true in
attribute [local reducible] ports signature infSignature QueueME.signature

/-! ### End-to-End Correctness, FIFO, 1-Bounded Bypass, and `n²` Alphabet (Theorem 10.40) -/

section Theorem10_40

variable {n : Nat}

/-- Exact `n²` value alphabet size of `TicketME`'s single shared cell. -/
theorem ticketME_value_card (n : Nat) :
    Fintype.card ((signature n).Value .cell) = n * n := by
  change Fintype.card (Fin n × Fin n) = n * n
  simp

theorem ticketME_value_card_sq (n : Nat) :
    Fintype.card ((signature n).Value .cell) = n ^ 2 := by
  rw [ticketME_value_card, sq]

theorem ticketME_mutex (hn : 0 < n) {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n hn) U s) (i j : Fin n)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  obtain ⟨s_inf, _, hsim, _, hreach_q⟩ := reachable_fin_to_inf_and_queue hn reach
  have hi_q : regionAt (queueCollection (infCollection U)) (toQueueConfig s_inf) i = .critical := by
    simpa [regionAt, toQueueConfig, queueCollection, infCollection, hsim.users] using hi
  have hj_q : regionAt (queueCollection (infCollection U)) (toQueueConfig s_inf) j = .critical := by
    simpa [regionAt, toQueueConfig, queueCollection, infCollection, hsim.users] using hj
  exact QueueME.queueME_mutex hreach_q i j hi_q hj_q

theorem ticketME_wellFormed (hn : 0 < n) {U : Collection (signature n)} {s t : Config U}
    (reach : Reachable (machine n hn) U s) (i : Fin n) (b : Reply)
    (st : (closed (machine n hn) U).step s ⟨i, .port .output b⟩ t) :
    regionAt U s i = b.source := by
  obtain ⟨s_inf, hinv, hsim, _, hreach_q⟩ := reachable_fin_to_inf_and_queue hn reach
  obtain ⟨st_inf, _⟩ := sim_step_fin_to_inf hn hinv hsim st
  have st_q := toQueueConfig_step hinv st_inf
  have hwf := QueueME.queueME_wellFormed hreach_q i b st_q
  simpa [regionAt, toQueueConfig, queueCollection, infCollection, hsim.users] using hwf

theorem ticketME_quiescent (hn : 0 < n) {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n hn) U s) (i : Fin n)
    (hnot : ¬ Active (regionAt U s i)) : ¬ Enabled (machine n hn) U s i := by
  obtain ⟨s_inf, _, hsim, _, hreach_q⟩ := reachable_fin_to_inf_and_queue hn reach
  have hnot_q : ¬ Active (regionAt (queueCollection (infCollection U)) (toQueueConfig s_inf) i) := by
    simpa [regionAt, toQueueConfig, queueCollection, infCollection, hsim.users] using hnot
  have hdis_q := QueueME.queueME_quiescent hreach_q i hnot_q
  intro hen
  apply hdis_q
  rw [mapToQueuePath_enabled_iff]
  exact (sim_enabled_iff hn hsim i).mp hen

theorem ticketME_individualExitService (hn : 0 < n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n hn) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  let r_inf := liftPath r
  have run_inf := liftPath_isExecution hn fair.1
  let r_q := mapToQueuePath r_inf
  have run_q := mapToQueuePath_isExecution run_inf
  have pfair_q : QueueME.ProcessFair r_q :=
    mapToQueuePath_processFair (liftPath_processFair hn fair.1 (processFair_of_partition hn classes fair.2))
  intro k i hi
  have hi_q : At r_q k i = .exit := by
    rw [mapToQueuePath_at, liftPath_at hn fair.1]
    exact hi
  obtain ⟨l, hlk, hrep_q⟩ := QueueME.queueME_individualExitService_of_processFair run_q pfair_q k i hi_q
  exact ⟨l, hlk, (liftPath_replyAt_iff r l i .done).mp ((mapToQueuePath_replyAt_iff r_inf l i .done).mp hrep_q)⟩

theorem ticketME_exitProgress (hn : 0 < n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n hn) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  obtain ⟨l, hlk, t, ht⟩ := ticketME_individualExitService hn classes fair k i hi
  exact ⟨l, hlk, i, t, ht⟩

theorem ticketME_entryProgress (hn : 0 < n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n hn) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  let r_inf := liftPath r
  have run_inf := liftPath_isExecution hn fair.1
  let r_q := mapToQueuePath r_inf
  have run_q := mapToQueuePath_isExecution run_inf
  have pfair_q : QueueME.ProcessFair r_q :=
    mapToQueuePath_processFair (liftPath_processFair hn fair.1 (processFair_of_partition hn classes fair.2))
  have htry_q : ∃ i, At r_q k i = .trying := by
    obtain ⟨i, hi⟩ := trying
    exact ⟨i, by rw [mapToQueuePath_at, liftPath_at hn fair.1]; exact hi⟩
  have hnc_q : ∀ i, At r_q k i ≠ .critical := fun i h =>
    noHolder i (by rw [mapToQueuePath_at, liftPath_at hn fair.1] at h; exact h)
  obtain ⟨l, hlk, hem_q⟩ := QueueME.queueME_entryProgress_of_processFair run_q pfair_q k htry_q hnc_q
  exact ⟨l, hlk, (liftPath_emits_iff r l .grant).mp ((mapToQueuePath_emits_iff r_inf l .grant).mp hem_q)⟩

/-- `TicketME` solves the mutual exclusion problem for every `n > 0`. -/
theorem ticketME_solves (hn : 0 < n) : Solves (machine n hn) where
  mutex _ _ reach i j hi hj := ticketME_mutex hn reach i j hi hj
  wellFormed _ _ reach i b _ st := ticketME_wellFormed hn reach i b st
  quiescent _ _ reach i hnot := ticketME_quiescent hn reach i hnot
  entryProgress _ _ classes _ fair k htry hnc := ticketME_entryProgress hn classes fair k htry hnc
  exitProgress _ _ classes _ fair k hex := ticketME_exitProgress hn classes fair k hex

/-- Explicit FIFO guarantee for `TicketME` with respect to atomic `enter` enqueue order,
without any fairness assumption. -/
theorem ticketME_fifo (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U))
    {s₁ s₂ l : Nat} {i j : Fin n}
    (he₁ : EnqueueAt r s₁ i) (he₂ : EnqueueAt r s₂ j)
    (h₁₂ : s₁ < s₂) (h₂l : s₂ ≤ l)
    (htry : ∀ m, s₁ < m → m ≤ l → At r m i = .trying) :
    ¬ ReplyAt r l j .grant := by
  let r_inf := liftPath r
  have run_inf := liftPath_isExecution hn run
  let r_q := mapToQueuePath r_inf
  have run_q := mapToQueuePath_isExecution run_inf
  have he₁_q : QueueME.EnqueueAt r_q s₁ i :=
    (mapToQueuePath_enqueueAt_iff r_inf s₁ i).mpr ((liftPath_enqueueAt_iff r s₁ i).mpr he₁)
  have he₂_q : QueueME.EnqueueAt r_q s₂ j :=
    (mapToQueuePath_enqueueAt_iff r_inf s₂ j).mpr ((liftPath_enqueueAt_iff r s₂ j).mpr he₂)
  have htry_q : ∀ m, s₁ < m → m ≤ l → At r_q m i = .trying := fun m h1 h2 => by
    rw [mapToQueuePath_at, liftPath_at hn run]
    exact htry m h1 h2
  intro hrep
  have hrep_q : ReplyAt r_q l j .grant :=
    (mapToQueuePath_replyAt_iff r_inf l j .grant).mpr ((liftPath_replyAt_iff r l j .grant).mpr hrep)
  exact QueueME.queueME_fifo run_q he₁_q he₂_q h₁₂ h₂l htry_q hrep_q

/-- `TicketME` guarantees 1-bounded bypass for arbitrary cyclic users, without fairness. -/
theorem ticketME_boundedBypass (hn : 0 < n) (U : Collection (signature n)) :
    BoundedBypass (machine n hn) U 1 := by
  intro r run s i htryStep j hne
  let r_inf := liftPath r
  have run_inf := liftPath_isExecution hn run
  let r_q := mapToQueuePath r_inf
  have run_q := mapToQueuePath_isExecution run_inf
  have htry_q : TryingStep r_q s i := by
    rcases htryStep with ⟨hat, ⟨k, op⟩, t, he, hown⟩
    rcases hown with ⟨hki, hop⟩
    change k = i at hki
    subst k
    refine ⟨by rw [mapToQueuePath_at, liftPath_at hn run]; exact hat,
      queueOfInfLabel (infOfFinLabel ⟨i, op⟩),
      toQueueConfig (stepInfState (liftState r s) ⟨i, op⟩ t), ?_, ?_⟩
    · simp [r_q, r_inf, mapToQueuePath, mapToQueueEvents, liftPath, liftEvents, he]
    · exact ⟨rfl, by rw [queueOfInfLabel, infOfFinLabel, processOp_queueOfInfOp, processOp_infOfFinOp]; exact hop⟩
  have hbyp : bypasses r s i j = bypasses r_q s i j := by
    ext l
    simp only [bypasses, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hsl, htry, hrep⟩
      refine ⟨hsl, fun m h1 h2 => ?_, ?_⟩
      · rw [mapToQueuePath_at, liftPath_at hn run]; exact htry m h1 h2
      · exact (mapToQueuePath_replyAt_iff r_inf l j .grant).mpr ((liftPath_replyAt_iff r l j .grant).mpr hrep)
    · rintro ⟨hsl, htry, hrep⟩
      refine ⟨hsl, fun m h1 h2 => ?_, ?_⟩
      · rw [← liftPath_at hn run m i, ← mapToQueuePath_at r_inf m i]; exact htry m h1 h2
      · exact (liftPath_replyAt_iff r l j .grant).mp ((mapToQueuePath_replyAt_iff r_inf l j .grant).mp hrep)
  rw [hbyp]
  exact QueueME.queueME_boundedBypass (queueCollection (infCollection U)) r_q run_q s i htry_q j hne

/-- Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.40:
For every `n > 0`, `TicketME` uses a single atomic shared cell of exact size `n²`,
solves mutual exclusion for arbitrary cyclic users, guarantees 1-bounded bypass,
and enforces explicit FIFO grant order with respect to atomic `enter` order. -/
theorem theorem_10_40 (hn : 0 < n) :
    Solves (machine n hn) ∧
    (∀ U, BoundedBypass (machine n hn) U 1) ∧
    Fintype.card ((signature n).Value .cell) = n * n ∧
    (∀ U (r : ClosedRun U), r.IsExecution (closed (machine n hn) U) →
      ∀ s₁ s₂ l i j, EnqueueAt r s₁ i → EnqueueAt r s₂ j →
        s₁ < s₂ → s₂ ≤ l → (∀ m, s₁ < m → m ≤ l → At r m i = .trying) →
        ¬ ReplyAt r l j .grant) :=
  ⟨ticketME_solves hn, ticketME_boundedBypass hn, ticketME_value_card n,
   fun _ _ run _ _ _ _ _ he₁ he₂ h₁₂ h₂l htry => ticketME_fifo hn run he₁ he₂ h₁₂ h₂l htry⟩

end Theorem10_40

/-! ### Concrete Distinguishing Wraparound Witnesses -/

/-- Standard cyclic user collection for finite `TicketME`. -/
def cyclicUsers (n : Nat) : Collection (signature n) where
  User _ := Region
  region r := r
  start r := r = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal a _ _ := nomatch a
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent a := nomatch a

private def mkCfg {n : Nat} (p : Fin n → ProcState n) (v : Fin n × Fin n)
    (u : Fin n → Region) : Config (cyclicUsers n) :=
  (⟨p, fun _ => v⟩, u)

/-- Distinguishing 1-process full-window wraparound witness (`n = 1`):
after `tryEntry` and `enter`, the finite shared cell wraps back to `(0, 0)`
(`nextAt = grantedAt = 0`), while the lifted infinite state has `(next, granted) = (1, 0)`
and nonempty ghost queue `[0]`. -/
theorem wraparound_full_window_one_process :
    ∃ (r : ClosedRun (cyclicUsers 1)),
      r.IsExecution (closed (machine 1 (by decide)) (cyclicUsers 1)) ∧
      nextAt (r.stateAt 2) = grantedAt (r.stateAt 2) ∧
      pcAt (r.stateAt 2) ⟨0, by decide⟩ = .leaveTry ∧
      infNextAt ((liftPath r).stateAt 2) = 1 ∧
      infGrantedAt ((liftPath r).stateAt 2) = 0 ∧
      ghostQueue ((liftPath r).stateAt 2) = [⟨0, by decide⟩] := by
  let h1 : 0 < 1 := by decide
  let i0 : Fin 1 := ⟨0, h1⟩
  let s0 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.rem, none⟩) (i0, i0) (fun _ => .remainder)
  let s1 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.enter, none⟩) (i0, i0) (fun _ => .trying)
  let s2 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.leaveTry, some i0⟩) (i0, i0) (fun _ => .trying)
  let r : ClosedRun (cyclicUsers 1) :=
    Path.ofList s0 [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)]
  have hrun : r.IsExecution (closed (machine 1 h1) (cyclicUsers 1)) := by
    refine ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩
    intro k a t hk
    cases k with
    | zero =>
      change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][0]? = some (a, t) at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨⟨⟨rfl, rfl⟩, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩,
        ⟨rfl, rfl⟩, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩
    | succ k =>
      cases k with
      | zero =>
        change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][1]? = some (a, t) at hk
        simp at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨⟨⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩,
            fun j hj => (hj (Subsingleton.elim j i0)).elim⟩,
          rfl, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩
      | succ k =>
        change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][k + 2]? = some (a, t) at hk
        simp at hk
  refine ⟨r, hrun, rfl, rfl, rfl, rfl, ?_⟩
  have hinv2 : InfInv ((liftPath r).stateAt 2) := infPath_inv (liftPath_isExecution h1 hrun) 2
  have htk : infTicketAt ((liftPath r).stateAt 2) i0 = some 0 := rfl
  unfold ghostQueue
  change (List.range (1 - 0)).filterMap (fun k => ticketHolder ((liftPath r).stateAt 2) (0 + k)) = [i0]
  simp only [Nat.sub_zero, List.range_one, List.filterMap_cons, List.filterMap_nil, Nat.add_zero]
  rw [(ticketHolder_eq_some_iff hinv2 0 i0).mpr htk]

/-- Distinguishing 2-process wraparound witness (`n = 2`) without a false `test` match:
1. Process `0` completes one full cycle (`cell` reaches `(1, 1)`).
2. Process `0` enters (`ticket 0 = some 1`, `next` wraps `1 → 0`, `cell = (0, 1)`, `pc 0 = .leaveTry`).
3. Process `1` enters (`ticket 1 = some 0`, `cell` reaches full-window `(1, 1)` with `next = granted = 1`,
   `pc 1 = .test`).
4. Process `1` executes `test`: `some 0 ≠ some 1`, so no false match (`pc 1` stays `.test`).
5. Process `0` executes `grant → release → reset`: `granted` wraps `1 → 0`, `cell = (1, 0)`.
6. Process `1` executes `test`: `some 0 = some 0`, so `pc 1` transitions to `.leaveTry`. -/
theorem wraparound_two_process_no_false_match :
    ∃ (r : ClosedRun (cyclicUsers 2)),
      r.IsExecution (closed (machine 2 (by decide)) (cyclicUsers 2)) ∧
      -- Step 10: full-window wraparound with finite `next = granted = 1`, `0` in `leaveTry`, `1` in `test`
      nextAt (r.stateAt 10) = grantedAt (r.stateAt 10) ∧
      pcAt (r.stateAt 10) ⟨1, by decide⟩ = .test ∧
      -- Step 11: after `test`, process `1` still in `test` (no false match)
      pcAt (r.stateAt 11) ⟨1, by decide⟩ = .test ∧
      -- Step 14: after `0` grants, releases, and resets, `granted` wraps to `0`
      grantedAt (r.stateAt 14) = ⟨0, by decide⟩ ∧
      -- Step 15: process `1`'s `test` now matches and transitions to `leaveTry`
      pcAt (r.stateAt 15) ⟨1, by decide⟩ = .leaveTry := by
  let h2 : 0 < 2 := by decide
  let i0 : Fin 2 := ⟨0, h2⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let p2 (a b : ProcState 2) : Fin 2 → ProcState 2 := fun j => if j = i0 then a else b
  let u2 (a b : Region) : Fin 2 → Region := fun j => if j = i0 then a else b
  let s0  := mkCfg (p2 ⟨.rem, none⟩ ⟨.rem, none⟩) (i0, i0) (u2 .remainder .remainder)
  let s1  := mkCfg (p2 ⟨.enter, none⟩ ⟨.rem, none⟩) (i0, i0) (u2 .trying .remainder)
  let s2  := mkCfg (p2 ⟨.leaveTry, some i0⟩ ⟨.rem, none⟩) (i1, i0) (u2 .trying .remainder)
  let s3  := mkCfg (p2 ⟨.crit, some i0⟩ ⟨.rem, none⟩) (i1, i0) (u2 .critical .remainder)
  let s4  := mkCfg (p2 ⟨.reset, some i0⟩ ⟨.rem, none⟩) (i1, i0) (u2 .exit .remainder)
  let s5  := mkCfg (p2 ⟨.leaveExit, none⟩ ⟨.rem, none⟩) (i1, i1) (u2 .exit .remainder)
  let s6  := mkCfg (p2 ⟨.rem, none⟩ ⟨.rem, none⟩) (i1, i1) (u2 .remainder .remainder)
  let s7  := mkCfg (p2 ⟨.enter, none⟩ ⟨.rem, none⟩) (i1, i1) (u2 .trying .remainder)
  let s8  := mkCfg (p2 ⟨.leaveTry, some i1⟩ ⟨.rem, none⟩) (i0, i1) (u2 .trying .remainder)
  let s9  := mkCfg (p2 ⟨.leaveTry, some i1⟩ ⟨.enter, none⟩) (i0, i1) (u2 .trying .trying)
  let s10 := mkCfg (p2 ⟨.leaveTry, some i1⟩ ⟨.test, some i0⟩) (i1, i1) (u2 .trying .trying)
  let s11 := mkCfg (p2 ⟨.leaveTry, some i1⟩ ⟨.test, some i0⟩) (i1, i1) (u2 .trying .trying)
  let s12 := mkCfg (p2 ⟨.crit, some i1⟩ ⟨.test, some i0⟩) (i1, i1) (u2 .critical .trying)
  let s13 := mkCfg (p2 ⟨.reset, some i1⟩ ⟨.test, some i0⟩) (i1, i1) (u2 .exit .trying)
  let s14 := mkCfg (p2 ⟨.leaveExit, none⟩ ⟨.test, some i0⟩) (i1, i0) (u2 .exit .trying)
  let s15 := mkCfg (p2 ⟨.leaveExit, none⟩ ⟨.leaveTry, some i0⟩) (i1, i0) (u2 .exit .trying)
  let evs : List (Label (signature 2) × Config (cyclicUsers 2)) :=
    [ (⟨i0, .port .input .tryEntry⟩, s1),
      (⟨i0, .access .cell .enter⟩, s2),
      (⟨i0, .port .output .grant⟩, s3),
      (⟨i0, .port .input .release⟩, s4),
      (⟨i0, .access .cell .reset⟩, s5),
      (⟨i0, .port .output .done⟩, s6),
      (⟨i0, .port .input .tryEntry⟩, s7),
      (⟨i0, .access .cell .enter⟩, s8),
      (⟨i1, .port .input .tryEntry⟩, s9),
      (⟨i1, .access .cell .enter⟩, s10),
      (⟨i1, .access .cell .test⟩, s11),
      (⟨i0, .port .output .grant⟩, s12),
      (⟨i0, .port .input .release⟩, s13),
      (⟨i0, .access .cell .reset⟩, s14),
      (⟨i1, .access .cell .test⟩, s15) ]
  let r : ClosedRun (cyclicUsers 2) := Path.ofList s0 evs
  have hrun : r.IsExecution (closed (machine 2 h2) (cyclicUsers 2)) := by
    refine ⟨⟨⟨fun j => by fin_cases j <;> rfl, fun x => by cases x; rfl⟩,
      fun j => by fin_cases j <;> rfl⟩, ?_⟩
    intro k a t hk
    have hfin : ∀ m, m < 15 →
        ∀ a t, evs[m]? = some (a, t) →
          (closed (machine 2 h2) (cyclicUsers 2)).step (r.stateAt m) a t := by
      intro m hm
      interval_cases m <;>
        (intro a t h; simp [evs] at h; obtain ⟨rfl, rfl⟩ := h;
         refine ⟨⟨?_, fun j hj => by fin_cases j <;> (first | rfl | simp_all [p2, mkCfg, i0, i1])⟩,
           ?_, fun j hj => by fin_cases j <;> (first | rfl | simp_all [u2, mkCfg, i0, i1])⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
      · exact ⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩
      · rfl
    by_cases hk15 : k < 15
    · exact hfin k hk15 a t hk
    · have : evs[k]? = none := List.getElem?_eq_none (by simp [evs]; omega)
      change evs[k]? = some (a, t) at hk
      rw [this] at hk
      cases hk
  exact ⟨r, hrun, rfl, rfl, rfl, rfl, rfl⟩

end DistributedAlgorithms.MutualExclusion.TicketME
