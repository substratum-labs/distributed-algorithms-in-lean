import DistributedAlgorithms.IOA.AsyncCrashApproximationSchedules

/-!
# Local FIFO Projection and Solo-Prefix Replay for Lynch §21.6

This module provides group-local FIFO projection (`SameSide`), group-internal step
classification (`Internal`), one-step and multi-step observational equivalence,
disjoint-group noninterference, and finite replayable prefix extraction from solo
executions in the asynchronous point-to-point FIFO crash network model from
`AsyncSetAgreementLowerBound`.
-/

namespace DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound

open AsyncSetAgreementLowerBound

/-! ## Local FIFO Projection (`SameSide`) and Group-Internal Steps (`Internal`) -/

/-- Two configurations agree on side `g : Finset (Fin n)` iff every member of `g`
has the same local state and crash flag, and every intra-group FIFO channel `(src, dst)`
with `src ∈ g` and `dst ∈ g` has the same queue contents. Outbound and inbound channels
crossing the boundary of `g` are unconstrained. -/
structure SameSide {n : Nat} {M State : Type} (g : Finset (Fin n))
    (c d : NetConfig n M State) : Prop where
  locals_eq : ∀ i ∈ g, c.locals i = d.locals i
  crashed_eq : ∀ i ∈ g, c.crashed i = d.crashed i
  queues_eq : ∀ src ∈ g, ∀ dst ∈ g, c.queues (src, dst) = d.queues (src, dst)

namespace SameSide

lemma refl {n : Nat} {M State : Type} (g : Finset (Fin n)) (c : NetConfig n M State) :
    SameSide g c c where
  locals_eq _ _ := rfl
  crashed_eq _ _ := rfl
  queues_eq _ _ _ _ := rfl

lemma symm {n : Nat} {M State : Type} {g : Finset (Fin n)} {c d : NetConfig n M State}
    (h : SameSide g c d) : SameSide g d c where
  locals_eq i hi := (h.locals_eq i hi).symm
  crashed_eq i hi := (h.crashed_eq i hi).symm
  queues_eq src hsrc dst hdst := (h.queues_eq src hsrc dst hdst).symm

lemma trans {n : Nat} {M State : Type} {g : Finset (Fin n)} {c d e : NetConfig n M State}
    (h₁ : SameSide g c d) (h₂ : SameSide g d e) : SameSide g c e where
  locals_eq i hi := (h₁.locals_eq i hi).trans (h₂.locals_eq i hi)
  crashed_eq i hi := (h₁.crashed_eq i hi).trans (h₂.crashed_eq i hi)
  queues_eq src hsrc dst hdst :=
    (h₁.queues_eq src hsrc dst hdst).trans (h₂.queues_eq src hsrc dst hdst)

end SameSide

/-- Initial configurations on input vectors that agree on `g` are `SameSide g`. -/
lemma sameSide_initConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs₁ inputs₂ : Fin n → V}
    (hinputs : ∀ i ∈ g, inputs₁ i = inputs₂ i) :
    SameSide g (Net.initConfig inputs₁) (Net.initConfig inputs₂) where
  locals_eq i hi := by simp [AsyncNetProtocol.initConfig, hinputs i hi]
  crashed_eq _ _ := rfl
  queues_eq _ _ _ _ := rfl

/-- A network step is internal to group `g` iff it is either a local process step of a
member of `g` or a FIFO delivery whose source and destination both belong to `g`
(in particular, crash steps are never internal). -/
def Internal {n : Nat} (g : Finset (Fin n)) : NetStep n → Prop
  | .proc i => i ∈ g
  | .deliver src dst => src ∈ g ∧ dst ∈ g
  | .crash _ => False

lemma Internal.not_crash {n : Nat} {g : Finset (Fin n)} {s : NetStep n}
    (hs : Internal g s) (i : Fin n) : s ≠ .crash i := by
  intro h
  rw [h] at hs
  exact hs

/-! ## Observational Equivalence and Preservation Under Internal Steps -/

/-- Side-equivalent configurations agree on enabledness of every internal step. -/
private lemma enabled_iff_of_sameSide {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {c d : NetConfig n M State} (hcd : SameSide g c d)
    {s : NetStep n} (hs : Internal g s) :
    Net.Enabled c s ↔ Net.Enabled d s := by
  cases s with
  | proc i =>
    simp [AsyncNetProtocol.Enabled, hcd.crashed_eq i hs]
  | deliver src dst =>
    simp [AsyncNetProtocol.Enabled, hcd.queues_eq src hs.1 dst hs.2]
  | crash _ =>
    exact False.elim hs

/-- Side-equivalent configurations emit the same decision on every internal step. -/
private lemma stepDecision_eq_of_sameSide {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {c d : NetConfig n M State} (hcd : SameSide g c d)
    {s : NetStep n} (hs : Internal g s) :
    Net.stepDecision c s = Net.stepDecision d s := by
  cases s with
  | proc i =>
    simp [AsyncNetProtocol.stepDecision, hcd.crashed_eq i hs, hcd.locals_eq i hs]
  | deliver _ _ =>
    rfl
  | crash _ =>
    exact False.elim hs

/-- Executing one internal step preserves `SameSide g`. -/
private lemma sameSide_stepConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {c d : NetConfig n M State} (hcd : SameSide g c d)
    {s : NetStep n} (hs : Internal g s) :
    SameSide g (Net.stepConfig c s) (Net.stepConfig d s) := by
  cases s with
  | proc i =>
    have hi : i ∈ g := hs
    have hcr_eq : c.crashed i = d.crashed i := hcd.crashed_eq i hi
    have hloc_eq : c.locals i = d.locals i := hcd.locals_eq i hi
    cases hcr : c.crashed i with
    | true =>
      have hcrd : d.crashed i = true := hcr_eq.symm.trans hcr
      simpa [AsyncNetProtocol.stepConfig, hcr, hcrd] using hcd
    | false =>
      have hcrd : d.crashed i = false := hcr_eq.symm.trans hcr
      cases hop : Net.stepOp i (c.locals i) with
      | send msgs next =>
        have hopd : Net.stepOp i (d.locals i) = .send msgs next := by
          rw [← hloc_eq, hop]
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · subst hji
            simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, Function.update]
          · simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, Function.update, hji,
              hcd.locals_eq j hj]
        · intro j hj
          simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, hcd.crashed_eq j hj]
        · intro src hsrc dst hdst
          simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd,
            hcd.queues_eq src hsrc dst hdst]
      | decide val next =>
        have hopd : Net.stepOp i (d.locals i) = .decide val next := by
          rw [← hloc_eq, hop]
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · subst hji
            simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, Function.update]
          · simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, Function.update, hji,
              hcd.locals_eq j hj]
        · intro j hj
          simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd, hcd.crashed_eq j hj]
        · intro src hsrc dst hdst
          simp [AsyncNetProtocol.stepConfig, hcr, hcrd, hop, hopd,
            hcd.queues_eq src hsrc dst hdst]
  | deliver src dst =>
    have hsrc : src ∈ g := hs.1
    have hdst : dst ∈ g := hs.2
    have hq_eq : c.queues (src, dst) = d.queues (src, dst) := hcd.queues_eq src hsrc dst hdst
    cases hq : c.queues (src, dst) with
    | nil =>
      have hqd : d.queues (src, dst) = [] := hq_eq.symm.trans hq
      simpa [AsyncNetProtocol.stepConfig, hq, hqd] using hcd
    | cons m rest =>
      have hqd : d.queues (src, dst) = m :: rest := hq_eq.symm.trans hq
      have hcr_eq : c.crashed dst = d.crashed dst := hcd.crashed_eq dst hdst
      have hloc_eq : c.locals dst = d.locals dst := hcd.locals_eq dst hdst
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        cases hcr : c.crashed dst with
        | true =>
          have hcrd : d.crashed dst = true := hcr_eq.symm.trans hcr
          simp [AsyncNetProtocol.stepConfig, hq, hqd, hcr, hcrd, hcd.locals_eq j hj]
        | false =>
          have hcrd : d.crashed dst = false := hcr_eq.symm.trans hcr
          by_cases hjd : j = dst
          · subst hjd
            simp [AsyncNetProtocol.stepConfig, hq, hqd, hcr, hcrd, hloc_eq, Function.update]
          · simp [AsyncNetProtocol.stepConfig, hq, hqd, hcr, hcrd, Function.update, hjd,
              hcd.locals_eq j hj]
      · intro j hj
        simp [AsyncNetProtocol.stepConfig, hq, hqd, hcd.crashed_eq j hj]
      · intro u hu v hv
        by_cases huv : (u, v) = (src, dst)
        · rw [huv]
          simp [AsyncNetProtocol.stepConfig, hq, hqd, Function.update]
        · simp [AsyncNetProtocol.stepConfig, hq, hqd, Function.update, huv,
            hcd.queues_eq u hu v hv]
  | crash _ =>
    exact False.elim hs

/-! ## Noninterference of External Steps and Disjoint Groups -/

/-- A local step of a process outside `g` leaves the `g`-projection unchanged
(even though queues from `i` into `g` may grow). -/
private lemma sameSide_stepConfig_proc_out {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    (c : NetConfig n M State) {i : Fin n} (hi : i ∉ g) :
    SameSide g c (Net.stepConfig c (.proc i)) := by
  cases hcr : c.crashed i with
  | true =>
    simpa [AsyncNetProtocol.stepConfig, hcr] using SameSide.refl g c
  | false =>
    cases hop : Net.stepOp i (c.locals i) with
    | send msgs next =>
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := by intro h; subst h; exact hi hj
        simp [AsyncNetProtocol.stepConfig, hcr, hop, Function.update, hji]
      · intro j _
        simp [AsyncNetProtocol.stepConfig, hcr, hop]
      · intro src hsrc dst _
        have hsi : src ≠ i := by intro h; subst h; exact hi hsrc
        simp [AsyncNetProtocol.stepConfig, hcr, hop, hsi]
    | decide val next =>
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := by intro h; subst h; exact hi hj
        simp [AsyncNetProtocol.stepConfig, hcr, hop, Function.update, hji]
      · intro j _
        simp [AsyncNetProtocol.stepConfig, hcr, hop]
      · intro src _ dst _
        simp [AsyncNetProtocol.stepConfig, hcr, hop]

/-- Delivering a message to a destination outside `g` leaves the `g`-projection unchanged. -/
private lemma sameSide_stepConfig_deliver_out {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    (c : NetConfig n M State) (src : Fin n) {dst : Fin n} (hdst : dst ∉ g) :
    SameSide g c (Net.stepConfig c (.deliver src dst)) := by
  cases hq : c.queues (src, dst) with
  | nil =>
    simpa [AsyncNetProtocol.stepConfig, hq] using SameSide.refl g c
  | cons m rest =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hjd : j ≠ dst := by intro h; subst h; exact hdst hj
      cases hcr : c.crashed dst <;>
        simp [AsyncNetProtocol.stepConfig, hq, hcr, Function.update, hjd]
    · intro j _
      simp [AsyncNetProtocol.stepConfig, hq]
    · intro u _ v hv
      have huv : (u, v) ≠ (src, dst) := by intro h; cases h; exact hdst hv
      simp [AsyncNetProtocol.stepConfig, hq, Function.update, huv]

/-- Crashing a process outside `g` leaves the `g`-projection unchanged. -/
private lemma sameSide_stepConfig_crash_out {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    (c : NetConfig n M State) {i : Fin n} (hi : i ∉ g) :
    SameSide g c (Net.stepConfig c (.crash i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro j hj
    have hji : j ≠ i := by intro h; subst h; exact hi hj
    simp [AsyncNetProtocol.stepConfig, Function.update, hji]
  · intro _ _ _ _
    rfl

/-- An internal step of a disjoint group `g₂` does not alter the `g₁`-projection
(outbound queues from `g₂` to `g₁` may grow, but intra-`g₁` channels, local states,
and crash flags of `g₁` remain unchanged). -/
private lemma sameSide_stepConfig_of_disjoint {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g₁ g₂ : Finset (Fin n)}
    (hdisj : Disjoint g₁ g₂) (c : NetConfig n M State)
    {s : NetStep n} (hs : Internal g₂ s) :
    SameSide g₁ c (Net.stepConfig c s) := by
  cases s with
  | proc i =>
    exact sameSide_stepConfig_proc_out Net c (Finset.disjoint_right.mp hdisj hs)
  | deliver src dst =>
    exact sameSide_stepConfig_deliver_out Net c src (Finset.disjoint_right.mp hdisj hs.2)
  | crash _ =>
    exact False.elim hs

/-- Any finite sequence of internal steps of a disjoint group `g₂` leaves the
`g₁`-projection unchanged. -/
lemma sameSide_runConfig_of_disjoint {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g₁ g₂ : Finset (Fin n)}
    (hdisj : Disjoint g₁ g₂) (c : NetConfig n M State)
    {steps : List (NetStep n)} (hsteps : ∀ s ∈ steps, Internal g₂ s) :
    SameSide g₁ c (Net.runConfig c steps) := by
  induction steps generalizing c with
  | nil => exact SameSide.refl g₁ c
  | cons s rest ih =>
    have hs : Internal g₂ s := hsteps s (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ s' ∈ rest, Internal g₂ s' :=
      fun s' hs' => hsteps s' (List.mem_cons.mpr (Or.inr hs'))
    exact (sameSide_stepConfig_of_disjoint Net hdisj c hs).trans
      (ih (Net.stepConfig c s) hrest)

/-! ## Solo-Execution Queue Invariant and Finite Prefix Replay -/

/-- If no process outside `g` ever takes a `.proc` step, then every channel originating
outside `g` remains empty throughout the execution. -/
private lemma queues_from_outside_eq_nil {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs : Fin n → V} {exec : ℕ → NetStep n}
    (hnoProcOut : ∀ t i, exec t = .proc i → i ∈ g) :
    ∀ t : ℕ, ∀ src, src ∉ g → ∀ dst,
      (Net.execConfig inputs exec t).queues (src, dst) = [] := by
  intro t
  induction t with
  | zero =>
    intro _ _ _
    rfl
  | succ t ih =>
    intro src hsrc dst
    change (Net.stepConfig (Net.execConfig inputs exec t) (exec t)).queues (src, dst) = []
    cases hstep : exec t with
    | proc i =>
      have hi : i ∈ g := hnoProcOut t i hstep
      have hsi : src ≠ i := by intro h; subst h; exact hsrc hi
      cases hcr : (Net.execConfig inputs exec t).crashed i with
      | true =>
        simp [AsyncNetProtocol.stepConfig, hcr, ih src hsrc dst]
      | false =>
        cases hop : Net.stepOp i ((Net.execConfig inputs exec t).locals i) with
        | send msgs next =>
          simp [AsyncNetProtocol.stepConfig, hcr, hop, hsi, ih src hsrc dst]
        | decide val next =>
          simp [AsyncNetProtocol.stepConfig, hcr, hop, ih src hsrc dst]
    | deliver u v =>
      cases hq : (Net.execConfig inputs exec t).queues (u, v) with
      | nil =>
        simp [AsyncNetProtocol.stepConfig, hq, ih src hsrc dst]
      | cons m rest =>
        have huv : (src, dst) ≠ (u, v) := by
          intro h
          rw [← h, ih src hsrc dst] at hq
          simp at hq
        simp [AsyncNetProtocol.stepConfig, hq, Function.update, huv, ih src hsrc dst]
    | crash i =>
      simp [AsyncNetProtocol.stepConfig, ih src hsrc dst]

/-- In a legal execution with no `.proc` steps outside `g`, every delivery originates
inside `g` (deliveries from outside `g` are never enabled). -/
private lemma deliver_src_mem_of_noProcOut {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs : Fin n → V} {exec : ℕ → NetStep n}
    (hlegal : Net.LegalExec inputs exec)
    (hnoProcOut : ∀ t i, exec t = .proc i → i ∈ g)
    {t : ℕ} {src dst : Fin n} (hdel : exec t = .deliver src dst) :
    src ∈ g := by
  by_contra hsrc
  have hen : Net.Enabled (Net.execConfig inputs exec t) (.deliver src dst) := by
    simpa [hdel] using hlegal t
  exact hen (queues_from_outside_eq_nil Net hnoProcOut t src hsrc dst)

/-- Solo-prefix extraction and replay: given a legal execution with no `.proc` steps
outside `g` and no `.crash` steps inside `g`, and ANY configuration `d` that is
`SameSide g` to the solo initial configuration `Net.initConfig inputs`, every time `t`
admits a finite list of `g`-internal steps enabled from `d` whose final configuration
is `SameSide g` to `Net.execConfig inputs exec t`. -/
private theorem replay_solo_prefix {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs : Fin n → V} {exec : ℕ → NetStep n}
    (hlegal : Net.LegalExec inputs exec)
    (hnoProcOut : ∀ t i, exec t = .proc i → i ∈ g)
    (hnoCrashIn : ∀ t i, exec t = .crash i → i ∉ g)
    {d : NetConfig n M State}
    (hd : SameSide g (Net.initConfig inputs) d)
    (t : ℕ) :
    ∃ steps : List (NetStep n),
      Net.AllEnabled d steps ∧
      (∀ s ∈ steps, Internal g s) ∧
      SameSide g (Net.execConfig inputs exec t) (Net.runConfig d steps) := by
  induction t with
  | zero =>
    exact ⟨[], trivial, fun _ h => by simp at h, hd⟩
  | succ t ih =>
    rcases ih with ⟨steps, hall, hint, hsame⟩
    cases hstep : exec t with
    | proc i =>
      have hi : i ∈ g := hnoProcOut t i hstep
      have hIntStep : Internal g (.proc i) := hi
      have hen_c : Net.Enabled (Net.execConfig inputs exec t) (.proc i) := by
        simpa [hstep] using hlegal t
      have hen_d : Net.Enabled (Net.runConfig d steps) (.proc i) :=
        (enabled_iff_of_sameSide Net hsame hIntStep).mp hen_c
      refine ⟨steps ++ [.proc i], ?_, ?_, ?_⟩
      · exact (allEnabled_append_local Net d steps [.proc i]).mpr ⟨hall, ⟨hen_d, trivial⟩⟩
      · intro s hs
        rw [List.mem_append] at hs
        rcases hs with hs | hs
        · exact hint s hs
        · simp only [List.mem_singleton] at hs
          rw [hs]
          exact hIntStep
      · rw [runConfig_append_local]
        change SameSide g
          (Net.stepConfig (Net.execConfig inputs exec t) (exec t))
          (Net.stepConfig (Net.runConfig d steps) (.proc i))
        rw [hstep]
        exact sameSide_stepConfig Net hsame hIntStep
    | deliver src dst =>
      have hsrc : src ∈ g := deliver_src_mem_of_noProcOut Net hlegal hnoProcOut hstep
      by_cases hdst : dst ∈ g
      · have hIntStep : Internal g (.deliver src dst) := ⟨hsrc, hdst⟩
        have hen_c : Net.Enabled (Net.execConfig inputs exec t) (.deliver src dst) := by
          simpa [hstep] using hlegal t
        have hen_d : Net.Enabled (Net.runConfig d steps) (.deliver src dst) :=
          (enabled_iff_of_sameSide Net hsame hIntStep).mp hen_c
        refine ⟨steps ++ [.deliver src dst], ?_, ?_, ?_⟩
        · exact (allEnabled_append_local Net d steps [.deliver src dst]).mpr ⟨hall, ⟨hen_d, trivial⟩⟩
        · intro s hs
          rw [List.mem_append] at hs
          rcases hs with hs | hs
          · exact hint s hs
          · simp only [List.mem_singleton] at hs
            rw [hs]
            exact hIntStep
        · rw [runConfig_append_local]
          change SameSide g
            (Net.stepConfig (Net.execConfig inputs exec t) (exec t))
            (Net.stepConfig (Net.runConfig d steps) (.deliver src dst))
          rw [hstep]
          exact sameSide_stepConfig Net hsame hIntStep
      · refine ⟨steps, hall, hint, ?_⟩
        change SameSide g
          (Net.stepConfig (Net.execConfig inputs exec t) (exec t))
          (Net.runConfig d steps)
        rw [hstep]
        exact (sameSide_stepConfig_deliver_out Net (Net.execConfig inputs exec t) src hdst).symm.trans hsame
    | crash i =>
      have hi : i ∉ g := hnoCrashIn t i hstep
      refine ⟨steps, hall, hint, ?_⟩
      change SameSide g
        (Net.stepConfig (Net.execConfig inputs exec t) (exec t))
        (Net.runConfig d steps)
      rw [hstep]
      exact (sameSide_stepConfig_crash_out Net (Net.execConfig inputs exec t) hi).symm.trans hsame

/-- Only a `.proc i` step can emit a decision for actor `i`. -/
private lemma stepDecision_eq_some_imp_proc {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {c : NetConfig n M State}
    {s : NetStep n} {i : Fin n} {v : V}
    (h : Net.stepDecision c s = some (i, v)) :
    s = .proc i := by
  cases s with
  | proc j =>
    cases hcr : c.crashed j with
    | true =>
      simp [AsyncNetProtocol.stepDecision, hcr] at h
    | false =>
      cases hop : Net.stepOp j (c.locals j) with
      | send _ _ =>
        simp [AsyncNetProtocol.stepDecision, hcr, hop] at h
      | decide _ _ =>
        simp [AsyncNetProtocol.stepDecision, hcr, hop] at h
        exact congrArg NetStep.proc h.1
  | deliver _ _ =>
    simp [AsyncNetProtocol.stepDecision] at h
  | crash _ =>
    simp [AsyncNetProtocol.stepDecision] at h

/-- Decision replay corollary: if a solo execution of group `g` emits decision `some (i, v)`
at step `t`, then `i ∈ g` and from any configuration `d` side-equivalent to
`Net.initConfig inputs` there is a finite `g`-internal enabled prefix reaching a
configuration where `.proc i` is enabled and emits the same decision `some (i, v)`. -/
theorem replay_solo_decision {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs : Fin n → V} {exec : ℕ → NetStep n}
    (hlegal : Net.LegalExec inputs exec)
    (hnoProcOut : ∀ t j, exec t = .proc j → j ∈ g)
    (hnoCrashIn : ∀ t j, exec t = .crash j → j ∉ g)
    {d : NetConfig n M State}
    (hd : SameSide g (Net.initConfig inputs) d)
    {t : ℕ} {i : Fin n} {v : V}
    (hdec : Net.execDecisionAt inputs exec t = some (i, v)) :
    i ∈ g ∧
    ∃ steps : List (NetStep n),
      Net.AllEnabled d steps ∧
      (∀ s ∈ steps, Internal g s) ∧
      Net.Enabled (Net.runConfig d steps) (.proc i) ∧
      Net.stepDecision (Net.runConfig d steps) (.proc i) = some (i, v) ∧
      SameSide g (Net.execConfig inputs exec t) (Net.runConfig d steps) := by
  have hproc : exec t = .proc i := stepDecision_eq_some_imp_proc Net hdec
  have hi : i ∈ g := hnoProcOut t i hproc
  rcases replay_solo_prefix Net hlegal hnoProcOut hnoCrashIn hd t with
    ⟨steps, hall, hint, hsame⟩
  have hInt : Internal g (.proc i) := hi
  have hen_c : Net.Enabled (Net.execConfig inputs exec t) (.proc i) := by
    simpa [hproc] using hlegal t
  have hen_d : Net.Enabled (Net.runConfig d steps) (.proc i) :=
    (enabled_iff_of_sameSide Net hsame hInt).mp hen_c
  have hdec_d : Net.stepDecision (Net.runConfig d steps) (.proc i) = some (i, v) := by
    rw [← stepDecision_eq_of_sameSide Net hsame hInt]
    simpa [AsyncNetProtocol.execDecisionAt, hproc] using hdec
  exact ⟨hi, steps, hall, hint, hen_d, hdec_d, hsame⟩

end DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound
