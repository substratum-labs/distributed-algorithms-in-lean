import DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound

/-! Fair FIFO continuations with controlled process participation. -/

namespace DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound

open AsyncSetAgreementLowerBound

variable {n : ℕ} {M V S : Type}

private def request (q : Fin n) (g : Finset (Fin n)) (t : ℕ) : NetStep n :=
  let k := (Nat.unpair t).1
  if h : k < n then
    if (⟨k, h⟩ : Fin n) ∈ g then .proc ⟨k, h⟩ else .proc q
  else
    let p := Nat.unpair (k - n)
    .deliver ⟨p.1 % n, Nat.mod_lt _ q.isLt.pos⟩ ⟨p.2 % n, Nat.mod_lt _ q.isLt.pos⟩

private theorem request_proc (q : Fin n) (g : Finset (Fin n)) {p : Fin n}
    (hp : p ∈ g) (t : ℕ) :
    ∃ k ≥ t, request q g k = .proc p :=
  ⟨Nat.pair p.val t, Nat.right_le_pair .., by simp [request, Nat.unpair_pair, p.isLt, hp]⟩

private theorem request_deliver (q : Fin n) (g : Finset (Fin n)) (i j : Fin n) (t : ℕ) :
    ∃ k ≥ t, request q g k = .deliver i j :=
  ⟨Nat.pair (n + Nat.pair i.val j.val) t, Nat.right_le_pair ..,
    by simp [request, Nat.unpair_pair, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]⟩

/-- Continuation steps never crash a process. Every local step belongs to the chosen group. -/
def Serving (g : Finset (Fin n)) : NetStep n → Prop
  | .proc p => p ∈ g
  | .deliver .. => True
  | .crash _ => False

private theorem request_serving {q : Fin n} {g : Finset (Fin n)} (hq : q ∈ g) (t : ℕ) :
    Serving g (request q g t) := by
  dsimp [request]
  split
  · split <;> simp_all [Serving]
  · trivial

private noncomputable def select (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) (steps : List (NetStep n)) (c : NetConfig n M S) (t : ℕ) :
    NetStep n := by
  classical
  exact match steps[t]? with
  | some s => s
  | none => if N.Enabled c (request q g t) then request q g t else .proc q

private noncomputable def timeline (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) (steps : List (NetStep n)) (u : Fin n → V) :
    ℕ → NetConfig n M S
  | 0 => N.initConfig u
  | t+1 =>
    let c := timeline N q g steps u t
    N.stepConfig c (select N q g steps c t)

noncomputable def extend (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) (steps : List (NetStep n)) (u : Fin n → V) (t : ℕ) :
    NetStep n :=
  select N q g steps (timeline N q g steps u t) t

private theorem extend_config (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) (steps : List (NetStep n)) (u : Fin n → V) (t : ℕ) :
    N.execConfig u (extend N q g steps u) t = timeline N q g steps u t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [AsyncNetProtocol.execConfig, ih]; rfl

theorem extend_before (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) {steps : List (NetStep n)} (u : Fin n → V) {t : ℕ}
    (ht : t < steps.length) :
    extend N q g steps u t = steps[t] := by
  simp [extend, select, List.getElem?_eq_getElem ht]

private theorem extend_after (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) {steps : List (NetStep n)} (u : Fin n → V) {t : ℕ}
    (ht : steps.length ≤ t) :
    extend N q g steps u t =
      @ite _ (N.Enabled (N.execConfig u (extend N q g steps u) t) (request q g t))
        (Classical.propDecidable _) (request q g t) (.proc q) := by
  rw [extend_config]
  simp [extend, select, List.getElem?_eq_none ht]

theorem runConfig_append_local (N : AsyncNetProtocol n M V S) (c : NetConfig n M S)
    (xs ys : List (NetStep n)) :
    N.runConfig c (xs ++ ys) = N.runConfig (N.runConfig c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons s xs ih => exact ih (N.stepConfig c s)

theorem allEnabled_append_local (N : AsyncNetProtocol n M V S) (c : NetConfig n M S)
    (xs ys : List (NetStep n)) :
    N.AllEnabled c (xs ++ ys) ↔ N.AllEnabled c xs ∧
      N.AllEnabled (N.runConfig c xs) ys := by
  induction xs generalizing c with
  | nil => simp [AsyncNetProtocol.AllEnabled, AsyncNetProtocol.runConfig]
  | cons s xs ih =>
    simp only [List.cons_append, AsyncNetProtocol.AllEnabled, AsyncNetProtocol.runConfig]
    rw [ih, and_assoc]

theorem extend_prefix_state (N : AsyncNetProtocol n M V S) (q : Fin n)
    (g : Finset (Fin n)) (steps : List (NetStep n)) (u : Fin n → V) {t : ℕ}
    (ht : t ≤ steps.length) :
    N.execConfig u (extend N q g steps u) t = N.runConfig (N.initConfig u) (steps.take t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < steps.length := ht
    rw [AsyncNetProtocol.execConfig, extend_before N q g u h, ih (by omega),
      ← List.take_concat_get h, List.concat_eq_append, runConfig_append_local]
    rfl

theorem extend_act (N : AsyncNetProtocol n M V S) {q : Fin n}
    {g : Finset (Fin n)} (hq : q ∈ g) (steps : List (NetStep n)) (u : Fin n → V) {t : ℕ}
    (ht : steps.length ≤ t) : Serving g (extend N q g steps u t) := by
  classical
  rw [extend_after N q g u ht]
  split
  · exact request_serving hq t
  · exact hq

private theorem crash_flag_of_no_crash (N : AsyncNetProtocol n M V S)
    (u : Fin n → V) (exec : ℕ → NetStep n) {p : Fin n} (h : ¬ CrashedIn exec p) (t : ℕ) :
    (N.execConfig u exec t).crashed p = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [AsyncNetProtocol.execConfig]
    cases hs : exec t with
    | proc i =>
      simp only [AsyncNetProtocol.stepConfig]
      split
      · exact ih
      · split <;> exact ih
    | deliver i j =>
      simp only [AsyncNetProtocol.stepConfig]
      split <;> exact ih
    | crash i =>
      have hne : p ≠ i := fun he => h ⟨t, he ▸ hs⟩
      simpa [AsyncNetProtocol.stepConfig, hne] using ih

private theorem queue_persists_without_delivery (N : AsyncNetProtocol n M V S)
    (c : NetConfig n M S) (s : NetStep n) (i j : Fin n)
    (notDelivery : s ≠ .deliver i j) (h : c.queues (i,j) ≠ []) :
    (N.stepConfig c s).queues (i,j) ≠ [] := by
  cases s with
  | crash p => exact h
  | proc p =>
    simp only [AsyncNetProtocol.stepConfig]
    split
    · exact h
    · split
      · rename_i msgs next hop
        by_cases he : i = p
        · subst i; simp [h]
        · simp [he, h]
      · exact h
  | deliver p q =>
    have hne : (i,j) ≠ (p,q) := fun he => by
      cases Prod.mk.inj he with
      | intro hi hj => subst p; subst q; exact notDelivery rfl
    simp only [AsyncNetProtocol.stepConfig]
    split
    · exact h
    · simpa [hne] using h

/-- Extend a finite legal steps, serving every live actor and every queued
FIFO occurrence, even when the recipient or the original sender has crashed. -/
theorem extend_fair (N : AsyncNetProtocol n M V S) {q : Fin n} {g : Finset (Fin n)}
    (hq : q ∈ g) (steps : List (NetStep n)) (u : Fin n → V)
    (legalPrefix : N.AllEnabled (N.initConfig u) steps)
    (live : ∀ p, ¬ CrashedIn (extend N q g steps u) p ↔ p ∈ g) :
    N.LegalExec u (extend N q g steps u) ∧ ProcessFair (extend N q g steps u) ∧
      N.DeliveryFair u (extend N q g steps u) := by
  classical
  let exec := extend N q g steps u
  have legal : N.LegalExec u exec := by
    intro t
    change N.Enabled (N.execConfig u (extend N q g steps u) t) (extend N q g steps u t)
    by_cases ht : t < steps.length
    · rw [extend_prefix_state N q g steps u (show t ≤ steps.length by omega),
        extend_before N q g u ht]
      have splitPrefix : steps = steps.take t ++ steps[t] :: steps.drop (t + 1) := by
        rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
      have hAll := (allEnabled_append_local N (N.initConfig u) (steps.take t)
        (steps[t] :: steps.drop (t+1))).mp (splitPrefix ▸ legalPrefix)
      exact hAll.2.1
    · rw [extend_after N q g u (Nat.le_of_not_gt ht)]
      split
      · assumption
      · exact crash_flag_of_no_crash N u exec ((live q).mpr hq) t
  refine ⟨legal, ?_, channelDeliveryFair_imp_deliveryFair N u exec legal ?_⟩
  · intro p hp t
    obtain ⟨k, hk, hr⟩ := request_proc q g ((live p).mp hp) (max t steps.length)
    refine ⟨k, by omega, ?_⟩
    rw [extend_after N q g u (show steps.length ≤ k by omega), hr]
    have flag := crash_flag_of_no_crash N u (extend N q g steps u) hp k
    simp [AsyncNetProtocol.Enabled, flag]
  · intro i j t h
    by_contra! absent
    have stays : ∀ k ≥ t, (N.execConfig u exec k).queues (i,j) ≠ [] := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact h
      | succ k hk ih =>
        exact queue_persists_without_delivery N _ _ i j (absent k hk) ih
    obtain ⟨k, hk, hr⟩ := request_deliver q g i j (max t steps.length)
    apply absent k (by omega)
    rw [show exec k = extend N q g steps u k from rfl,
      extend_after N q g u (show steps.length ≤ k by omega), hr]
    have pending : (N.execConfig u (extend N q g steps u) k).queues (i,j) ≠ [] :=
      stays k (by omega)
    simp [AsyncNetProtocol.Enabled, pending]

theorem extend_crashed_iff (N : AsyncNetProtocol n M V S) {q : Fin n}
    {g : Finset (Fin n)} (hq : q ∈ g) (steps : List (NetStep n)) (u : Fin n → V)
    (p : Fin n) :
    CrashedIn (extend N q g steps u) p ↔ .crash p ∈ steps := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases hb : t < steps.length
    · rw [extend_before N q g u hb] at ht
      rw [← ht]
      exact List.getElem_mem _
    · have serve := extend_act N hq steps u (Nat.le_of_not_gt hb)
      rw [ht] at serve
      exact serve.elim
  · intro hm
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨t, (extend_before N q g u ht).trans he⟩

private theorem crash_list_enabled (N : AsyncNetProtocol n M V S) (c : NetConfig n M S)
    (xs : List (Fin n)) (nodup : xs.Nodup) (ready : ∀ p ∈ xs, c.crashed p = false) :
    N.AllEnabled c (xs.map NetStep.crash) := by
  induction xs generalizing c with
  | nil => trivial
  | cons p xs ih =>
    refine ⟨ready p (by simp), ih _ (List.nodup_cons.mp nodup).2 ?_⟩
    intro j hj
    have hne : j ≠ p := by
      rintro rfl
      exact (List.nodup_cons.mp nodup).1 hj
    simpa [AsyncNetProtocol.stepConfig, hne] using ready j (by simp [hj])

/-- Crash every actor outside a nonempty group before taking any local steps.
The remaining actors and all FIFO queues are served fairly. -/
theorem solo_execution (N : AsyncNetProtocol n M V S) {q : Fin n}
    {g : Finset (Fin n)} (hq : q ∈ g) (u : Fin n → V) :
    ∃ exec, N.LegalExec u exec ∧ ProcessFair exec ∧ N.DeliveryFair u exec ∧
      (∀ p, CrashedIn exec p ↔ p ∉ g) ∧
      (∀ t p, exec t = .proc p → p ∈ g) := by
  classical
  let xs := (gᶜ : Finset (Fin n)).toList
  let steps := xs.map NetStep.crash
  let exec := extend N q g steps u
  have hc (p : Fin n) : CrashedIn exec p ↔ p ∉ g := by
    rw [extend_crashed_iff N hq]
    simp [steps, xs]
  have live (p : Fin n) : ¬ CrashedIn exec p ↔ p ∈ g := by simp [hc]
  obtain ⟨leg, pf, df⟩ :=
    extend_fair N hq steps u (crash_list_enabled N _ xs (Finset.nodup_toList _) (by simp [AsyncNetProtocol.initConfig])) live
  refine ⟨exec, leg, pf, df, hc, ?_⟩
  intro t p hp
  by_cases ht : t < steps.length
  · rw [show exec t = extend N q g steps u t from rfl, extend_before N q g u ht] at hp
    have hm := List.getElem_mem (l := steps) ht
    rw [hp] at hm
    simp [steps] at hm
  · have h := extend_act N hq steps u (Nat.le_of_not_gt ht)
    rw [show extend N q g steps u t = exec t from rfl, hp] at h
    exact h

/-- Legal finite crash-free prefixes can always be followed by a fair no-crash run. -/
theorem extend_all (N : AsyncNetProtocol n M V S) (q : Fin n)
    (steps : List (NetStep n)) (u : Fin n → V)
    (legal : N.AllEnabled (N.initConfig u) steps)
    (noCrash : ∀ p : Fin n, .crash p ∉ steps) :
    ∃ exec, N.LegalExec u exec ∧ ProcessFair exec ∧ N.DeliveryFair u exec ∧
      (∀ p, ¬ CrashedIn exec p) ∧
      (∀ t (ht : t < steps.length),
        exec t = steps[t] ∧ N.execConfig u exec t = N.runConfig (N.initConfig u) (steps.take t)) := by
  let g : Finset (Fin n) := Finset.univ
  have hq : q ∈ g := Finset.mem_univ _
  let exec := extend N q g steps u
  have hc (p : Fin n) : ¬ CrashedIn exec p :=
    fun h => noCrash p ((extend_crashed_iff N hq steps u p).mp h)
  have live (p : Fin n) : ¬ CrashedIn exec p ↔ p ∈ g := by simp [hc, g]
  obtain ⟨leg, pf, df⟩ := extend_fair N hq steps u legal live
  exact ⟨exec, leg, pf, df, hc, fun t ht =>
    ⟨extend_before N q g u ht, extend_prefix_state N q g steps u ht.le⟩⟩

end DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound
