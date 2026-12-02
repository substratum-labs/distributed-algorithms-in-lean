import DistributedAlgorithms.SharedMemory.BGSnapshotSimulation
import DistributedAlgorithms.SharedMemory.EnumerateOrderedEvents

namespace DistributedAlgorithms.SharedMemory.BGSnapshotReplay

open BGSnapshotSimulation SnapshotToWeaklySynchronous

/-! # BG Simulator Virtual Event Order and Legal Virtual Snapshot Replay

This module constructs the canonical virtual event order and proves legal
operational snapshot replay for the BG atomic-snapshot simulator (`bgSimProgram`),
supporting Lynch Theorem 12.13.
-/

/-! ## Elementary Helpers -/

private theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  classical
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hlt : ∃ m < n, P m
      · rcases hlt with ⟨m, hm, hPm⟩
        exact ih m hm hPm
      · refine ⟨n, hn, ?_⟩
        intro m hm hPm
        exact hlt ⟨m, hm, hPm⟩

private noncomputable def leastNat {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  (exists_least h).choose

private theorem leastNat_spec {P : Nat → Prop} (h : ∃ n, P n) :
    P (leastNat h) :=
  (exists_least h).choose_spec.1

private theorem leastNat_min {P : Nat → Prop} (h : ∃ n, P n) {m : Nat}
    (hm : m < leastNat h) : ¬ P m :=
  (exists_least h).choose_spec.2 m hm

private theorem leastNat_le {P : Nat → Prop} (h : ∃ n, P n) {m : Nat}
    (hm : P m) : leastNat h ≤ m := by
  by_contra hgt
  exact leastNat_min h (Nat.lt_of_not_ge hgt) hm

private theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by
  simp [upd]

private theorem upd_ne' {α β : Type} [DecidableEq α] (f : α → β) {a a' : α}
    (h : a' ≠ a) (b : β) :
    upd f a b a' = f a' := by
  simp [upd, h, h.symm]

private def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => max (maxUpTo f s) (f s)

private theorem le_maxUpTo (f : Nat → Nat) :
    ∀ {s bound : Nat}, s < bound → f s ≤ maxUpTo f bound
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | s, bound + 1, h => by
      by_cases heq : s = bound
      · subst heq
        exact Nat.le_max_right _ _
      · have hlt : s < bound := by omega
        exact Nat.le_trans (le_maxUpTo f hlt) (Nat.le_max_left _ _)

private theorem strictMono_nat_le {f : Nat → Nat} (hf : ∀ a b, a < b → f a < f b) :
    ∀ n, n ≤ f n
  | 0 => Nat.zero_le _
  | n + 1 =>
      have h1 : n ≤ f n := strictMono_nat_le hf n
      have h2 : f n < f (n + 1) := hf n (n + 1) (Nat.lt_succ_self n)
      by omega

/-! ## Physical Prefix Schedules and Run Configurations -/

/-- The first `t` steps of an infinite schedule `σ : Nat → α`. -/
def prefixSched {α : Type} (σ : Nat → α) : Nat → List α
  | 0 => []
  | t + 1 => prefixSched σ t ++ [σ t]

/-- The slice of length `d` starting at index `t` of `σ : Nat → α`. -/
def suffixSched {α : Type} (σ : Nat → α) (t : Nat) : Nat → List α
  | 0 => []
  | d + 1 => suffixSched σ t d ++ [σ (t + d)]

@[simp] theorem prefixSched_zero {α : Type} (σ : Nat → α) :
    prefixSched σ 0 = [] := rfl

@[simp] theorem prefixSched_succ {α : Type} (σ : Nat → α) (t : Nat) :
    prefixSched σ (t + 1) = prefixSched σ t ++ [σ t] := rfl

theorem prefixSched_length {α : Type} (σ : Nat → α) (t : Nat) :
    (prefixSched σ t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [prefixSched, ih]

theorem prefixSched_add {α : Type} (σ : Nat → α) (t d : Nat) :
    prefixSched σ (t + d) = prefixSched σ t ++ suffixSched σ t d := by
  induction d with
  | zero => simp [suffixSched]
  | succ d ih =>
      rw [Nat.add_succ, prefixSched, suffixSched, ih, List.append_assoc]

theorem prefixSched_take {α : Type} (σ : Nat → α) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (prefixSched σ t₂).take t₁ = prefixSched σ t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
      rw [Nat.add_zero]
      exact List.take_of_length_le (Nat.le_of_eq (prefixSched_length σ t₁))
  | succ d ih =>
      rw [Nat.add_succ, prefixSched, List.take_append, prefixSched_length]
      have hsub : t₁ - (t₁ + d) = 0 := by omega
      simp [hsub, ih]

theorem prefixSched_getElem {α : Type} (σ : Nat → α) (t i : Nat)
    (hi : i < (prefixSched σ t).length) :
    (prefixSched σ t)[i]'hi = σ i := by
  induction t with
  | zero => simp [prefixSched] at hi
  | succ t ih =>
      have hi' : i < t + 1 := by simpa [prefixSched_length] using hi
      by_cases hlt : i < t
      · have hlen : i < (prefixSched σ t).length := by
          rw [prefixSched_length]
          exact hlt
        simp only [prefixSched]
        rw [List.getElem_append_left hlen]
        exact ih hlen
      · have heq : i = t := by omega
        subst heq
        simp only [prefixSched]
        rw [List.getElem_append_right (Nat.le_of_eq (prefixSched_length σ i))]
        simp [prefixSched_length]

theorem prefixSched_map {α β : Type} (f : α → β) (σ : Nat → α) (t : Nat) :
    (prefixSched σ t).map f = prefixSched (fun i => f (σ i)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [prefixSched, ih]

/-- Physical BG simulator configuration after the first `t` steps of `σ`. -/
def runCfg {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    SimConfig n k Input Local Shared V :=
  simRun T hn (simInit T hn inputs) (prefixSched σ t)

theorem runCfg_zero {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    runCfg T hn inputs σ 0 = simInit T hn inputs := rfl

theorem runCfg_succ {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    runCfg T hn inputs σ (t + 1) = simStep T hn (runCfg T hn inputs σ t) (σ t) := by
  unfold runCfg
  rw [prefixSched_succ, simRun_append, simRun_singleton]

theorem runCfg_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    SimReachable T hn inputs (runCfg T hn inputs σ t) :=
  ⟨prefixSched σ t, rfl⟩

theorem runCfg_add {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t d : Nat) :
    runCfg T hn inputs σ (t + d) =
      simRun T hn (runCfg T hn inputs σ t) (suffixSched σ t d) := by
  unfold runCfg
  rw [prefixSched_add, simRun_append]

theorem configAt_prefixSched {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    configAt T hn inputs (prefixSched σ t₂) t₁ = runCfg T hn inputs σ t₁ := by
  unfold configAt runCfg
  rw [prefixSched_take σ hle]

/-! ## Monotonicity and Cross-Time Coherence -/

theorem projectInstance_reachableFrom_le {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (key : InstanceKey n) :
    SafeAgreement.ReachableFrom
      (projectInstance (runCfg T hn inputs σ t₁) key)
      (projectInstance (runCfg T hn inputs σ t₂) key) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runCfg_add]
  exact projectInstance_reachableFrom T hn
    (ownRowInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₁))
    (suffixSched σ t₁ d) key

theorem settled_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {key : InstanceKey n} {v : AgreementVal n k Input Shared}
    (hs : Settled (projectInstance (runCfg T hn inputs σ t₁) key) v)
    (hle : t₁ ≤ t₂) :
    Settled (projectInstance (runCfg T hn inputs σ t₂) key) v :=
  Settled.mono hs (projectInstance_reachableFrom_le T hn inputs σ hle key)

theorem settled_unique_across_time {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {key : InstanceKey n} {v₁ v₂ : AgreementVal n k Input Shared}
    (h₁ : Settled (projectInstance (runCfg T hn inputs σ t₁) key) v₁)
    (h₂ : Settled (projectInstance (runCfg T hn inputs σ t₂) key) v₂) :
    v₁ = v₂ :=
  Settled.unique
    (settled_mono T hn inputs σ h₁ (Nat.le_max_left t₁ t₂))
    (settled_mono T hn inputs σ h₂ (Nat.le_max_right t₁ t₂))

theorem virtReplay_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {j : Fin n} {stepIdx wc : Nat} {vlocal : Local}
    (hr : VirtReplay T (runCfg T hn inputs σ t₁) j stepIdx vlocal wc)
    (hle : t₁ ≤ t₂) :
    VirtReplay T (runCfg T hn inputs σ t₂) j stepIdx vlocal wc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runCfg_add]
  exact VirtReplay.mono T hn
    (ownRowInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₁))
    (suffixSched σ t₁ d) hr

theorem virtReplay_unique_across_time {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {j : Fin n} {stepIdx wc₁ wc₂ : Nat} {v₁ v₂ : Local}
    (h₁ : VirtReplay T (runCfg T hn inputs σ t₁) j stepIdx v₁ wc₁)
    (h₂ : VirtReplay T (runCfg T hn inputs σ t₂) j stepIdx v₂ wc₂) :
    v₁ = v₂ ∧ wc₁ = wc₂ :=
  VirtReplay.unique
    (virtReplay_mono T hn inputs σ h₁ (Nat.le_max_left t₁ t₂))
    (virtReplay_mono T hn inputs σ h₂ (Nat.le_max_right t₁ t₂))

theorem virtReplay_has_init {n k : Nat} {Input Local Shared V : Type}
    {T : SnapshotProgram n Input Local Shared V}
    {c : SimConfig n k Input Local Shared V} {j : Fin n}
    {s wc : Nat} {vlocal : Local}
    (hr : VirtReplay T c j s vlocal wc) :
    ∃ inp : Input, Settled (projectInstance c ⟨j, 0⟩) (.inputVal inp) := by
  induction hr with
  | init hs => exact ⟨_, hs⟩
  | put _ _ ih => exact ih
  | read _ _ _ ih => exact ih
  | decide _ _ ih => exact ih

/-- Virtual actor `j` reaches `(vlocal, wc)` at step `s` along `VirtReplay` in some prefix. -/
def EverVirtReplay {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (j : Fin n) (s : Nat) (vlocal : Local) (wc : Nat) : Prop :=
  ∃ t : Nat, VirtReplay T (runCfg T hn inputs σ t) j s vlocal wc

theorem everVirtReplay_unique {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s wc₁ wc₂ : Nat} {v₁ v₂ : Local}
    (h₁ : EverVirtReplay T hn inputs σ j s v₁ wc₁)
    (h₂ : EverVirtReplay T hn inputs σ j s v₂ wc₂) :
    v₁ = v₂ ∧ wc₁ = wc₂ := by
  rcases h₁ with ⟨t₁, hr₁⟩
  rcases h₂ with ⟨t₂, hr₂⟩
  exact virtReplay_unique_across_time T hn inputs σ hr₁ hr₂

theorem virtWriteAt_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {j : Fin n} {w : Nat} {val : Shared}
    (hw : VirtWriteAt T (runCfg T hn inputs σ t₁) j w val)
    (hle : t₁ ≤ t₂) :
    VirtWriteAt T (runCfg T hn inputs σ t₂) j w val := by
  cases hw with
  | zero => exact .zero
  | put hr hop => exact .put (virtReplay_mono T hn inputs σ hr hle) hop

theorem virtWriteAt_unique_across_time {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} {j : Fin n} {w : Nat} {val₁ val₂ : Shared}
    (h₁ : VirtWriteAt T (runCfg T hn inputs σ t₁) j w val₁)
    (h₂ : VirtWriteAt T (runCfg T hn inputs σ t₂) j w val₂) :
    val₁ = val₂ :=
  VirtWriteAt.unique
    (virtWriteAt_mono T hn inputs σ h₁ (Nat.le_max_left t₁ t₂))
    (virtWriteAt_mono T hn inputs σ h₂ (Nat.le_max_right t₁ t₂))

theorem writeVersion_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (q : Fin (k + 1)) (j : Fin n) :
    (((runCfg T hn inputs σ t₁).memory q).writes j).version ≤
      (((runCfg T hn inputs σ t₂).memory q).writes j).version := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runCfg_add]
  exact writeVersion_run_mono T hn
    (ownRowInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₁))
    (writeVersionInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₁))
    (suffixSched σ t₁ d) q j

theorem maxWriteVersion_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (j : Fin n) :
    (sampleWrites (runCfg T hn inputs σ t₁).memory j).version ≤
      (sampleWrites (runCfg T hn inputs σ t₂).memory j).version := by
  let q := (sampleWrites (runCfg T hn inputs σ t₁).memory j).source
  have hsrc := sampleWrites_source (runCfg T hn inputs σ t₁).memory j
  have hv : (((runCfg T hn inputs σ t₁).memory q).writes j).version =
      (sampleWrites (runCfg T hn inputs σ t₁).memory j).version :=
    congrArg WriteEntry.version hsrc
  rw [← hv]
  exact Nat.le_trans
    (writeVersion_mono T hn inputs σ hle q j)
    (sampleWrites_max (runCfg T hn inputs σ t₂).memory j q)

/-! ## Single-Step Operational Characterization of `simStep` -/

theorem vstate_step_cases {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p q : Fin (k + 1)) (j : Fin n) :
    ((simStep T hn c p).state q).vstate j = (c.state q).vstate j ∨
    (q = p ∧ (c.state p).mode = .dispatch ∧ (c.state p).cursor = j ∧
      (
        ((c.state p).vstate j = .uninitialized ∧
          ∃ (v : AgreementVal n k Input Shared) (inp : Input),
            (c.state p).saPhase ⟨j, 0⟩ = .finalized v ∧
            SafeAgreement.probeVal (projectInstance c ⟨j, 0⟩).slots = some (.inputVal inp) ∧
            ((simStep T hn c p).state p).vstate j = .running (T.initState j inp) 0 0) ∨
        (∃ (vlocal next : Local) (s wc : Nat) (val : Shared),
          (c.state p).vstate j = .running vlocal s wc ∧
          T.op j vlocal = .put val next ∧
          ((simStep T hn c p).state p).vstate j = .running next (s + 1) (wc + 1)) ∨
        (∃ (vlocal : Local) (s wc : Nat) (cont : (Fin n → Shared) → Local)
            (v : AgreementVal n k Input Shared) (snap : Fin n → SampledWrite k Shared),
          (c.state p).vstate j = .running vlocal s wc ∧
          T.op j vlocal = .read cont ∧
          (c.state p).saPhase ⟨j, s + 1⟩ = .finalized v ∧
          SafeAgreement.probeVal (projectInstance c ⟨j, s + 1⟩).slots = some (.scanVal snap) ∧
          ((simStep T hn c p).state p).vstate j =
            .running (cont (fun u => (snap u).value)) (s + 1) wc) ∨
        (∃ (vlocal next : Local) (s wc : Nat) (val : V),
          (c.state p).vstate j = .running vlocal s wc ∧
          T.op j vlocal = .decide val next ∧
          ((simStep T hn c p).state p).vstate j = .running next (s + 1) wc)
      )) := by
  by_cases hqp : q = p
  · subst hqp
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        cases hph : (c.state q).saPhase key with
        | idle =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph, setAt_self]
        | published _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
        | snapshotted _ _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
        | finalized _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
    | inPropose key =>
        cases hph : (c.state q).saPhase key with
        | idle =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
        | published _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph, setAt_self]
        | snapshotted _ _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph, setAt_self]
        | finalized _ =>
            left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
    | dispatch =>
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, setAt_self]
            | published _ =>
                left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
            | snapshotted _ _ =>
                left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
            | finalized v =>
                cases hpv : SafeAgreement.probeVal
                    (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none =>
                    left
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, hpv, setAt_self]
                | some aval =>
                    cases aval with
                    | scanVal _ =>
                        left
                        simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, hpv,
                          setAt_self]
                    | inputVal inp =>
                        by_cases hcur : (c.state q).cursor = j
                        · subst hcur
                          right
                          refine ⟨rfl, rfl, rfl, Or.inl ⟨hv, v, inp, hph, hpv, ?_⟩⟩
                          simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, hpv,
                            setAt_self, upd_self']
                        · left
                          simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, hpv,
                            setAt_self, upd_ne' _ (Ne.symm hcur)]
        | running vlocal s wc =>
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                by_cases hcur : (c.state q).cursor = j
                · subst hcur
                  right
                  refine ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨vlocal, next, s, wc, val, hv, hop, ?_⟩)⟩
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, setAt_self,
                    upd_self']
                · left
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, setAt_self,
                    upd_ne' _ (Ne.symm hcur)]
            | read cont =>
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, s + 1⟩ with
                | idle =>
                    left
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph, setAt_self]
                | published _ =>
                    left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
                | snapshotted _ _ =>
                    left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
                | finalized v =>
                    cases hpv : SafeAgreement.probeVal
                        (fun r => (c.memory r).slots ⟨(c.state q).cursor, s + 1⟩) with
                    | none =>
                        left
                        simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph, hpv,
                          setAt_self]
                    | some aval =>
                        cases aval with
                        | inputVal _ =>
                            left
                            simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph,
                              hpv, setAt_self]
                        | scanVal snap =>
                            by_cases hcur : (c.state q).cursor = j
                            · subst hcur
                              right
                              refine ⟨rfl, rfl, rfl,
                                Or.inr (Or.inr (Or.inl ⟨vlocal, s, wc, cont, v, snap,
                                  hv, hop, hph, hpv, ?_⟩))⟩
                              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop,
                                hph, hpv, setAt_self, upd_self']
                            · left
                              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop,
                                hph, hpv, setAt_self, upd_ne' _ (Ne.symm hcur)]
            | decide val next =>
                cases hem : (c.state q).emittedDecision with
                | false =>
                    by_cases hcur : (c.state q).cursor = j
                    · subst hcur
                      right
                      refine ⟨rfl, rfl, rfl,
                        Or.inr (Or.inr (Or.inr ⟨vlocal, next, s, wc, val, hv, hop, ?_⟩))⟩
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem,
                        setAt_self, upd_self']
                    · left
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem,
                        setAt_self, upd_ne' _ (Ne.symm hcur)]
                | true =>
                    by_cases hcur : (c.state q).cursor = j
                    · subst hcur
                      right
                      refine ⟨rfl, rfl, rfl,
                        Or.inr (Or.inr (Or.inr ⟨vlocal, next, s, wc, val, hv, hop, ?_⟩))⟩
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem,
                        setAt_self, upd_self']
                    · left
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem,
                        setAt_self, upd_ne' _ (Ne.symm hcur)]
            | noop =>
                left
                simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, setAt_self]
  · left
    rw [simStep, snapshotStep_state_ne _ _ hqp]

theorem simStep_decisions_cases {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1)) :
    (simStep T hn c p).decisions = c.decisions ∨
    ∃ (vlocal next : Local) (s wc : Nat) (val : V),
      (c.state p).mode = .dispatch ∧
      (c.state p).vstate (c.state p).cursor = .running vlocal s wc ∧
      T.op (c.state p).cursor vlocal = .decide val next ∧
      (c.state p).emittedDecision = false ∧
      ((simStep T hn c p).state p).vstate (c.state p).cursor = .running next (s + 1) wc ∧
      (simStep T hn c p).decisions = c.decisions ++ [⟨p, val⟩] := by
  cases hmode : (c.state p).mode with
  | readyToPublish key val =>
      cases hph : (c.state p).saPhase key with
      | idle => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | published _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | snapshotted _ _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | finalized _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
  | inPropose key =>
      cases hph : (c.state p).saPhase key with
      | idle => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | published _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | snapshotted _ _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
      | finalized _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph]
  | dispatch =>
      cases hv : (c.state p).vstate (c.state p).cursor with
      | uninitialized =>
          cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
          | idle => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
          | published _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
          | snapshotted _ _ =>
              left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
          | finalized _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph]
      | running vlocal s wc =>
          cases hop : T.op (c.state p).cursor vlocal with
          | put _ _ => left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop]
          | read _ =>
              cases hph : (c.state p).saPhase ⟨(c.state p).cursor, s + 1⟩ with
              | idle =>
                  left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
              | published _ =>
                  left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
              | snapshotted _ _ =>
                  left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
              | finalized _ =>
                  left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph]
          | decide val next =>
              cases hem : (c.state p).emittedDecision with
              | true =>
                  left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem]
              | false =>
                  right
                  refine ⟨vlocal, next, s, wc, val, rfl, rfl, hop, rfl, ?_, ?_⟩
                  · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem,
                      setAt_self, upd_self']
                  · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hem]
          | noop =>
              left; simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop]

theorem simStep_put_writes {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)} {j : Fin n}
    {vlocal next : Local} {s wc : Nat} {val : Shared}
    (hmode : (c.state p).mode = .dispatch)
    (hcur : (c.state p).cursor = j)
    (hv : (c.state p).vstate j = .running vlocal s wc)
    (hop : T.op j vlocal = .put val next) :
    ((simStep T hn c p).memory p).writes j = ⟨wc + 1, val⟩ ∧
    ((simStep T hn c p).state p).vstate j = .running next (s + 1) (wc + 1) := by
  constructor
  · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop,
      setAt_self, rowSetWrite_writes, upd_self']
  · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop,
      setAt_self, upd_self']

theorem simStep_read_idle_memory {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)} {j : Fin n}
    {vlocal : Local} {s wc : Nat} {cont : (Fin n → Shared) → Local}
    (hmode : (c.state p).mode = .dispatch)
    (hcur : (c.state p).cursor = j)
    (hv : (c.state p).vstate j = .running vlocal s wc)
    (hop : T.op j vlocal = .read cont)
    (hph : (c.state p).saPhase ⟨j, s + 1⟩ = .idle) :
    (simStep T hn c p).memory = c.memory := by
  simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hph]

theorem simStep_decide_effect {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)} {j : Fin n}
    {vlocal next : Local} {s wc : Nat} {val : V}
    (hmode : (c.state p).mode = .dispatch)
    (hcur : (c.state p).cursor = j)
    (hv : (c.state p).vstate j = .running vlocal s wc)
    (hop : T.op j vlocal = .decide val next) :
    ((simStep T hn c p).state p).vstate j = .running next (s + 1) wc ∧
    (simStep T hn c p).memory = c.memory ∧
    ((simStep T hn c p).state p).emittedDecision = true ∧
    ((c.state p).emittedDecision = false →
      (simStep T hn c p).decisions = c.decisions ++ [⟨p, val⟩]) := by
  cases hem : (c.state p).emittedDecision with
  | false =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem,
          setAt_self, upd_self']
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem]
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem, setAt_self]
      · intro _
        simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem]
  | true =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem,
          setAt_self, upd_self']
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem]
      · simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hcur, hv, hop, hem, setAt_self]
      · intro hfalse
        cases hfalse

/-! ## SafeAgreement Winner-Slot Interface and Virtual Inputs -/

/-- Minimal `SafeAgreement` interface: when `leastCommitted` returns `(w, v)`,
port `w`'s slot carries value `v`. -/
def LeastCommittedSlotVal (m : Nat) (α : Type) : Prop :=
  ∀ (slots : Fin m → SafeAgreement.Slot α) (w : Fin m) (v : α),
    SafeAgreement.leastCommitted slots = some (w, v) →
    (slots w).val? = some v

theorem leastCommittedSlotVal (m : Nat) (α : Type) : LeastCommittedSlotVal m α := by
  intro slots w v winner
  rw [(SafeAgreement.leastCommitted_eq_some_iff slots w v).mp winner |>.1]
  rfl

/-- Virtual actor `j` has a settled input in some physical prefix of `σ`. -/
def HasSettledInput {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (j : Fin n) : Prop :=
  ∃ (t : Nat) (inp : Input),
    Settled (projectInstance (runCfg T hn inputs σ t) ⟨j, 0⟩) (.inputVal inp)

/-- Chosen virtual replay input for virtual actor `j`: its unique settled input
if initialized in some prefix, and physical input `inputs 0` otherwise. -/
noncomputable def virtInput {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (j : Fin n) : Input :=
  open Classical in
  if h : HasSettledInput T hn inputs σ j then
    h.choose_spec.choose
  else
    inputs ⟨0, Nat.zero_lt_succ k⟩

theorem virtInput_eq_of_settled {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t : Nat} {j : Fin n} {inp : Input}
    (hs : Settled (projectInstance (runCfg T hn inputs σ t) ⟨j, 0⟩) (.inputVal inp)) :
    virtInput T hn inputs σ j = inp := by
  classical
  have h : HasSettledInput T hn inputs σ j := ⟨t, inp, hs⟩
  unfold virtInput
  rw [dif_pos h]
  have hs' := h.choose_spec.choose_spec
  have heq := settled_unique_across_time T hn inputs σ hs' hs
  injection heq

/-- Every chosen virtual replay input comes from an actual physical input. -/
theorem virtInput_mem_physical {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (j : Fin n) :
    ∃ p : Fin (k + 1), virtInput T hn inputs σ j = inputs p := by
  classical
  by_cases h : HasSettledInput T hn inputs σ j
  · rcases h with ⟨t, inp, hs⟩
    have hvi : virtInput T hn inputs σ j = inp := virtInput_eq_of_settled T hn inputs σ hs
    rcases Settled.leastCommitted hs with ⟨w, hw⟩
    have hslot : (((runCfg T hn inputs σ t).memory w).slots ⟨j, 0⟩).val? = some (.inputVal inp) :=
      hlc _ w (.inputVal inp) hw
    have hinp := input_slot_eq_physical_input T hn inputs
      (runCfg_reachable T hn inputs σ t) hslot
    injection hinp with hinp'
    exact ⟨w, hvi.trans hinp'⟩
  · refine ⟨⟨0, Nat.zero_lt_succ k⟩, ?_⟩
    unfold virtInput
    rw [dif_neg h]

/-! ## Completed Virtual Operations, Prefix Closure, and Coherence -/

/-- Simulator `p` at physical time `t` has virtual actor `j` in `.running` state
at step index at least `s`. -/
def HasReachedStep {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (p : Fin (k + 1)) (j : Fin n) (s : Nat) : Prop :=
  ∃ (vlocal : Local) (stepIdx wc : Nat),
    ((runCfg T hn inputs σ t).state p).vstate j = .running vlocal stepIdx wc ∧
    s ≤ stepIdx

/-- Simulator `p` has completed virtual operation `(j, s)` by physical time `t`
(i.e. `p` is running `j` at `stepIdx ≥ s + 1`). -/
def CompletedByAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (p : Fin (k + 1)) (j : Fin n) (s : Nat) : Prop :=
  HasReachedStep T hn inputs σ t p j (s + 1)

/-- Virtual operation `(j, s)` is actually completed in some physical prefix. -/
def IsCompleted {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (j : Fin n) (s : Nat) : Prop :=
  ∃ (t : Nat) (p : Fin (k + 1)), CompletedByAt T hn inputs σ t p j s

/-- The type of completed virtual operations `(actor, stepIdx)` in run `σ`. -/
@[ext] structure CompletedEvent {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) where
  key : Fin n × Nat
  completed : IsCompleted T hn inputs σ key.1 key.2

/-- Completed virtual operations of every virtual actor are prefix-closed. -/
theorem isCompleted_prefix_closed {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s₁ s₂ : Nat}
    (hc : IsCompleted T hn inputs σ j s₂) (hle : s₁ ≤ s₂) :
    IsCompleted T hn inputs σ j s₁ := by
  rcases hc with ⟨t, p, vlocal, stepIdx, wc, hv, hs⟩
  exact ⟨t, p, vlocal, stepIdx, wc, hv, Nat.le_trans (Nat.succ_le_succ hle) hs⟩

/-- Any simulator completing `(j, s)` by time `T_time` must first advance `j` from
exact step `s` to `s + 1` at some earlier physical step `t_adv < T_time`. -/
theorem exists_advance_step_of_completedByAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {T_time : Nat} {q : Fin (k + 1)} {j : Fin n} {s : Nat}
    (hc : CompletedByAt T hn inputs σ T_time q j s) :
    ∃ (t_adv : Nat) (vlocal next : Local) (wc wc' : Nat),
      t_adv < T_time ∧
      σ t_adv = q ∧
      ((runCfg T hn inputs σ t_adv).state q).mode = .dispatch ∧
      ((runCfg T hn inputs σ t_adv).state q).cursor = j ∧
      ((runCfg T hn inputs σ t_adv).state q).vstate j = .running vlocal s wc ∧
      ((runCfg T hn inputs σ (t_adv + 1)).state q).vstate j = .running next (s + 1) wc' ∧
      (
        (∃ val : Shared, T.op j vlocal = .put val next ∧ wc' = wc + 1) ∨
        (∃ (cont : (Fin n → Shared) → Local) (v : AgreementVal n k Input Shared)
            (snap : Fin n → SampledWrite k Shared),
          T.op j vlocal = .read cont ∧
          ((runCfg T hn inputs σ t_adv).state q).saPhase ⟨j, s + 1⟩ = .finalized v ∧
          SafeAgreement.probeVal
            (projectInstance (runCfg T hn inputs σ t_adv) ⟨j, s + 1⟩).slots =
              some (.scanVal snap) ∧
          next = cont (fun u => (snap u).value) ∧
          wc' = wc) ∨
        (∃ val : V, T.op j vlocal = .decide val next ∧ wc' = wc)
      ) := by
  have hex : ∃ t, CompletedByAt T hn inputs σ t q j s := ⟨T_time, hc⟩
  let t₁ := leastNat hex
  have ht₁_spec : CompletedByAt T hn inputs σ t₁ q j s := leastNat_spec hex
  have ht₁_le : t₁ ≤ T_time := leastNat_le hex hc
  have ht₁_ne_zero : t₁ ≠ 0 := by
    intro h0
    rw [h0] at ht₁_spec
    rcases ht₁_spec with ⟨vl, si, wc, hv, _⟩
    simp [runCfg_zero, simInit, SnapshotConfig.init, bgSimProgram, initSimLocal] at hv
  obtain ⟨t_adv, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht₁_ne_zero
  have hlt : t_adv < T_time := by omega
  have hnot : ¬ CompletedByAt T hn inputs σ t_adv q j s :=
    leastNat_min hex (by omega)
  have hspec' : CompletedByAt T hn inputs σ (t_adv + 1) q j s := by
    change CompletedByAt T hn inputs σ (Nat.succ t_adv) q j s
    rwa [← ht_eq]
  rcases hspec' with ⟨vl₁, si₁, wc₁, hv₁, hsi₁⟩
  rw [runCfg_succ] at hv₁
  rcases vstate_step_cases T hn (runCfg T hn inputs σ t_adv) (σ t_adv) q j with
    heq | ⟨hqp, hmode, hcur, hbranch⟩
  · exfalso
    apply hnot
    exact ⟨vl₁, si₁, wc₁, heq.symm.trans hv₁, hsi₁⟩
  · subst hqp
    rcases hbranch with
      ⟨_, _, _, _, _, hv_next⟩ |
      ⟨vlocal, next, s', wc, val, hv, hop, hv_next⟩ |
      ⟨vlocal, s', wc, cont, v, snap, hv, hop, hph, hpv, hv_next⟩ |
      ⟨vlocal, next, s', wc, val, hv, hop, hv_next⟩
    · rw [hv_next] at hv₁
      injection hv₁ with _ hsi0 _
      omega
    · rw [hv_next] at hv₁
      injection hv₁ with hnext hsi_eq hwc_eq
      have hs' : s' = s := by
        have hns : ¬ (s + 1 ≤ s') := fun hle => hnot ⟨vlocal, s', wc, hv, hle⟩
        omega
      subst hs'
      refine ⟨t_adv, vlocal, next, wc, wc + 1, hlt, rfl, hmode, hcur, hv, ?_,
        Or.inl ⟨val, hop, rfl⟩⟩
      rw [runCfg_succ]
      exact hv_next
    · rw [hv_next] at hv₁
      injection hv₁ with hnext hsi_eq hwc_eq
      have hs' : s' = s := by
        have hns : ¬ (s + 1 ≤ s') := fun hle => hnot ⟨vlocal, s', wc, hv, hle⟩
        omega
      subst hs'
      refine ⟨t_adv, vlocal, cont (fun u => (snap u).value), wc, wc, hlt, rfl, hmode, hcur, hv,
        ?_, Or.inr (Or.inl ⟨cont, v, snap, hop, hph, hpv, rfl, rfl⟩)⟩
      rw [runCfg_succ]
      exact hv_next
    · rw [hv_next] at hv₁
      injection hv₁ with hnext hsi_eq hwc_eq
      have hs' : s' = s := by
        have hns : ¬ (s + 1 ≤ s') := fun hle => hnot ⟨vlocal, s', wc, hv, hle⟩
        omega
      subst hs'
      refine ⟨t_adv, vlocal, next, wc, wc, hlt, rfl, hmode, hcur, hv, ?_,
        Or.inr (Or.inr ⟨val, hop, rfl⟩)⟩
      rw [runCfg_succ]
      exact hv_next

/-- Every completed virtual operation `(j, s)` has a unique `(vlocal, wc)` and
unique post-step `(nextLocal, nextWc)` via `VirtReplay` coherence across simulators
and physical prefixes. -/
theorem completed_coherence {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s : Nat} (hc : IsCompleted T hn inputs σ j s) :
    (∃ vlocal wc, EverVirtReplay T hn inputs σ j s vlocal wc) ∧
    (∃ nextLocal nextWc, EverVirtReplay T hn inputs σ j (s + 1) nextLocal nextWc) ∧
    (∀ t₁ t₂ p₁ p₂ vl₁ vl₂ wc₁ wc₂,
      ((runCfg T hn inputs σ t₁).state p₁).vstate j = .running vl₁ s wc₁ →
      ((runCfg T hn inputs σ t₂).state p₂).vstate j = .running vl₂ s wc₂ →
      vl₁ = vl₂ ∧ wc₁ = wc₂ ∧ T.op j vl₁ = T.op j vl₂) ∧
    (∀ t₁ t₂ p₁ p₂ nl₁ nl₂ wc₁ wc₂,
      ((runCfg T hn inputs σ t₁).state p₁).vstate j = .running nl₁ (s + 1) wc₁ →
      ((runCfg T hn inputs σ t₂).state p₂).vstate j = .running nl₂ (s + 1) wc₂ →
      nl₁ = nl₂ ∧ wc₁ = wc₂) := by
  rcases hc with ⟨T_time, q, hcomp⟩
  rcases exists_advance_step_of_completedByAt T hn inputs σ hcomp with
    ⟨t_adv, vlocal, next, wc, wc', _, _, _, _, hv, hv_next, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨vlocal, wc, t_adv,
      virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t_adv)
        q j vlocal s wc hv⟩
  · exact ⟨next, wc', t_adv + 1,
      virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ (t_adv + 1))
        q j next (s + 1) wc' hv_next⟩
  · intro t₁ t₂ p₁ p₂ vl₁ vl₂ wc₁ wc₂ hv₁ hv₂
    have hr₁ := virtReplayInvariant_reachable T hn inputs
      (runCfg_reachable T hn inputs σ t₁) p₁ j vl₁ s wc₁ hv₁
    have hr₂ := virtReplayInvariant_reachable T hn inputs
      (runCfg_reachable T hn inputs σ t₂) p₂ j vl₂ s wc₂ hv₂
    obtain ⟨hvl, hwc⟩ := virtReplay_unique_across_time T hn inputs σ hr₁ hr₂
    exact ⟨hvl, hwc, congrArg (T.op j) hvl⟩
  · intro t₁ t₂ p₁ p₂ nl₁ nl₂ wc₁ wc₂ hv₁ hv₂
    have hr₁ := virtReplayInvariant_reachable T hn inputs
      (runCfg_reachable T hn inputs σ t₁) p₁ j nl₁ (s + 1) wc₁ hv₁
    have hr₂ := virtReplayInvariant_reachable T hn inputs
      (runCfg_reachable T hn inputs σ t₂) p₂ j nl₂ (s + 1) wc₂ hv₂
    exact virtReplay_unique_across_time T hn inputs σ hr₁ hr₂

/-! ## Canonical Physical Step Times -/

/-- Physical step `t` (executed by `σ t`) qualifies as the canonical physical step
for virtual operation `(j, s)`:
- For `.put`: `σ t` executes the `.put` step of `(j, s)`, publishing version `wc + 1`.
- For `.decide`: `σ t` advances virtual actor `j` across `(j, s)`.
- For `.read`: `σ t` takes a physical memory sample at key `⟨j, s + 1⟩` (while `idle`)
  whose `sampleWrites` vector matches the unique settled `SampledWrite` vector. -/
def QualifiesAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (j : Fin n) (s : Nat) (t : Nat) : Prop :=
  let c := runCfg T hn inputs σ t
  let p := σ t
  ∃ (vlocal : Local) (wc : Nat),
    (c.state p).mode = .dispatch ∧
    (c.state p).cursor = j ∧
    (c.state p).vstate j = .running vlocal s wc ∧
    match T.op j vlocal with
    | .put _ _ => True
    | .decide _ _ => True
    | .read _ =>
        (c.state p).saPhase ⟨j, s + 1⟩ = .idle ∧
        ∃ t_set : Nat,
          Settled (projectInstance (runCfg T hn inputs σ t_set) ⟨j, s + 1⟩)
            (.scanVal (sampleWrites c.memory))
    | .noop => False

/-- Every local completion of `(j, s)` at time `T_time` is strictly preceded by a
qualifying physical step `t < T_time`. -/
theorem exists_qualifies_lt_of_completedByAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {T_time : Nat} {q : Fin (k + 1)} {j : Fin n} {s : Nat}
    (hc : CompletedByAt T hn inputs σ T_time q j s) :
    ∃ t < T_time, QualifiesAt T hn inputs σ j s t := by
  rcases exists_advance_step_of_completedByAt T hn inputs σ hc with
    ⟨t_adv, vlocal, next, wc, wc', hlt, hσ, hmode, hcur, hv, _, hbranch⟩
  rcases hbranch with
    ⟨val, hop, _⟩ |
    ⟨cont, v, snap, hop, _, hpv, _, _⟩ |
    ⟨val, hop, _⟩
  · refine ⟨t_adv, hlt, vlocal, wc, ?_, ?_, ?_, ?_⟩
    · simpa [hσ] using hmode
    · simpa [hσ] using hcur
    · simpa [hσ] using hv
    · simp [hop]
  · have hwf := projectInstance_wellFormed T hn inputs
      (runCfg_reachable T hn inputs σ t_adv) ⟨j, s + 1⟩
    have hset : Settled (projectInstance (runCfg T hn inputs σ t_adv) ⟨j, s + 1⟩)
        (.scanVal snap) :=
      Settled.of_probeVal hwf hpv
    rcases Settled.leastCommitted hset with ⟨w, hw⟩
    have hslot :
        (((simRun T hn (simInit T hn inputs) (prefixSched σ t_adv)).memory w).slots
          ⟨j, s + 1⟩).val? = some (.scanVal snap) :=
      hlc _ w (.scanVal snap) hw
    rcases slot_scan_provenance T hn inputs (prefixSched σ t_adv) hslot with
      ⟨t, ht, vlocal', stepIdx', wc', cont', hget, hmode', hcur', hv', hopIdx, hop', hph', hsnap⟩
    have ht_lt : t < t_adv := by simpa [prefixSched_length] using ht
    have hσt : σ t = w := (prefixSched_getElem σ t_adv t ht).symm.trans hget
    have hcfg : configAt T hn inputs (prefixSched σ t_adv) t = runCfg T hn inputs σ t :=
      configAt_prefixSched T hn inputs σ (Nat.le_of_lt ht_lt)
    have hs_eq : stepIdx' = s := by
      have : s + 1 = stepIdx' + 1 := hopIdx
      omega
    subst hs_eq
    rw [hcfg] at hmode' hcur' hv' hph' hsnap
    refine ⟨t, Nat.lt_trans ht_lt hlt, vlocal', wc', ?_, ?_, ?_, ?_⟩
    · simpa [hσt] using hmode'
    · simpa [hσt] using hcur'
    · simpa [hσt] using hv'
    · rw [hop']
      refine ⟨?_, t_adv, ?_⟩
      · simpa [hσt] using hph'
      · rwa [← hsnap]
  · refine ⟨t_adv, hlt, vlocal, wc, ?_, ?_, ?_, ?_⟩
    · simpa [hσ] using hmode
    · simpa [hσ] using hcur
    · simpa [hσ] using hv
    · simp [hop]

theorem qualifies_exists {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s : Nat} (hc : IsCompleted T hn inputs σ j s) :
    ∃ t : Nat, QualifiesAt T hn inputs σ j s t := by
  rcases hc with ⟨T_time, q, hcomp⟩
  rcases exists_qualifies_lt_of_completedByAt T hn hlc inputs σ hcomp with ⟨t, _, hq⟩
  exact ⟨t, hq⟩

/-- Canonical physical step time assigned to each completed virtual operation. -/
noncomputable def canonTime {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (e : CompletedEvent T hn inputs σ) : Nat :=
  leastNat (qualifies_exists T hn hlc inputs σ e.2)

theorem canonTime_spec {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (e : CompletedEvent T hn inputs σ) :
    QualifiesAt T hn inputs σ e.1.1 e.1.2 (canonTime T hn hlc inputs σ e) :=
  leastNat_spec (qualifies_exists T hn hlc inputs σ e.2)

theorem canonTime_min {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (e : CompletedEvent T hn inputs σ) {t : Nat}
    (ht : t < canonTime T hn hlc inputs σ e) :
    ¬ QualifiesAt T hn inputs σ e.1.1 e.1.2 t :=
  leastNat_min (qualifies_exists T hn hlc inputs σ e.2) ht

theorem canonTime_le {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (e : CompletedEvent T hn inputs σ) {t : Nat}
    (hq : QualifiesAt T hn inputs σ e.1.1 e.1.2 t) :
    canonTime T hn hlc inputs σ e ≤ t :=
  leastNat_le (qualifies_exists T hn hlc inputs σ e.2) hq

/-- Every local completion of `(j, s)` at time `T_time` occurs strictly after `canonTime (j, s)`. -/
theorem canonTime_lt_of_completedByAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {T_time : Nat} {q : Fin (k + 1)} {j : Fin n} {s : Nat}
    (hc : CompletedByAt T hn inputs σ T_time q j s)
    (h : IsCompleted T hn inputs σ j s) :
    canonTime T hn hlc inputs σ ⟨(j, s), h⟩ < T_time := by
  rcases exists_qualifies_lt_of_completedByAt T hn hlc inputs σ hc with ⟨t, hlt, hq⟩
  exact Nat.lt_of_le_of_lt (canonTime_le T hn hlc inputs σ ⟨(j, s), h⟩ hq) hlt

/-- Canonical physical times strictly increase along each virtual actor's operations. -/
theorem canonTime_strictMono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s₁ s₂ : Nat}
    (h₁ : IsCompleted T hn inputs σ j s₁) (h₂ : IsCompleted T hn inputs σ j s₂)
    (hlt : s₁ < s₂) :
    canonTime T hn hlc inputs σ ⟨(j, s₁), h₁⟩ <
      canonTime T hn hlc inputs σ ⟨(j, s₂), h₂⟩ := by
  rcases canonTime_spec T hn hlc inputs σ ⟨(j, s₂), h₂⟩ with ⟨vlocal, wc, _, _, hv, _⟩
  have hcomp : CompletedByAt T hn inputs σ
      (canonTime T hn hlc inputs σ ⟨(j, s₂), h₂⟩)
      (σ (canonTime T hn hlc inputs σ ⟨(j, s₂), h₂⟩)) j s₁ :=
    ⟨vlocal, s₂, wc, hv, hlt⟩
  exact canonTime_lt_of_completedByAt T hn hlc inputs σ hcomp h₁

/-- One physical step time cannot host two distinct canonical virtual operations. -/
theorem canonTime_injective {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    Function.Injective (canonTime T hn hlc inputs σ) := by
  intro e₁ e₂ heq
  rcases canonTime_spec T hn hlc inputs σ e₁ with ⟨vl₁, wc₁, _, hcur₁, hv₁, _⟩
  rcases canonTime_spec T hn hlc inputs σ e₂ with ⟨vl₂, wc₂, _, hcur₂, hv₂, _⟩
  rw [heq] at hcur₁ hv₁
  have hj : e₁.1.1 = e₂.1.1 := hcur₁.symm.trans hcur₂
  rw [hj] at hv₁
  have hv_eq : VirtState.running vl₁ e₁.1.2 wc₁ = VirtState.running vl₂ e₂.1.2 wc₂ :=
    hv₁.symm.trans hv₂
  injection hv_eq with _ hs _
  exact CompletedEvent.ext (Prod.ext hj hs)

/-! ## Canonically Ordered Event Prefixes and Maximum Write-Version Consistency -/

/-- The unique completed virtual operation with canonical time `t`, if any. -/
noncomputable def eventAtTime {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    Option (CompletedEvent T hn inputs σ) :=
  open Classical in
  if h : ∃ e : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e = t then
    some h.choose
  else
    none

theorem eventAtTime_eq_some_iff {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (e : CompletedEvent T hn inputs σ) :
    eventAtTime T hn hlc inputs σ t = some e ↔ canonTime T hn hlc inputs σ e = t := by
  classical
  unfold eventAtTime
  constructor
  · intro h
    by_cases hex : ∃ e' : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e' = t
    · rw [dif_pos hex] at h
      injection h with hchoose
      rw [← hchoose]
      exact hex.choose_spec
    · rw [dif_neg hex] at h
      cases h
  · intro ht
    have hex : ∃ e' : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e' = t := ⟨e, ht⟩
    rw [dif_pos hex]
    exact congrArg some (canonTime_injective T hn hlc inputs σ (hex.choose_spec.trans ht.symm))

theorem eventAtTime_eq_none_iff {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    eventAtTime T hn hlc inputs σ t = none ↔
      ∀ e : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e ≠ t := by
  classical
  unfold eventAtTime
  by_cases hex : ∃ e : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e = t
  · rw [dif_pos hex]
    constructor
    · intro h; cases h
    · intro hall
      rcases hex with ⟨e, he⟩
      exact absurd he (hall e)
  · rw [dif_neg hex]
    constructor
    · intro _ e he
      exact hex ⟨e, he⟩
    · intro _; rfl

/-- Sorted list of completed virtual operations with canonical time strictly less than `t`. -/
noncomputable def eventsBefore {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    Nat → List (CompletedEvent T hn inputs σ)
  | 0 => []
  | t + 1 =>
      match eventAtTime T hn hlc inputs σ t with
      | none => eventsBefore T hn hlc inputs σ t
      | some e => eventsBefore T hn hlc inputs σ t ++ [e]

/-- Virtual actor schedule extracted from `eventsBefore`. -/
noncomputable def schedBefore {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) : List (Fin n) :=
  (eventsBefore T hn hlc inputs σ t).map (fun e => e.1.1)

/-- Virtual snapshot configuration obtained by replaying `schedBefore t` on `virtInput`. -/
noncomputable def virtCfgAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    SnapshotConfig n Local Shared V :=
  snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
    (schedBefore T hn hlc inputs σ t)

/-- Number of completed virtual operations of actor `j` with canonical time `< t`. -/
noncomputable def countBefore {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    Nat → Fin n → Nat
  | 0, _ => 0
  | t + 1, j =>
      match eventAtTime T hn hlc inputs σ t with
      | none => countBefore T hn hlc inputs σ t j
      | some e =>
          if e.1.1 = j then countBefore T hn hlc inputs σ t j + 1
          else countBefore T hn hlc inputs σ t j

theorem eventsBefore_mem_iff {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (e : CompletedEvent T hn inputs σ) :
    e ∈ eventsBefore T hn hlc inputs σ t ↔ canonTime T hn hlc inputs σ e < t := by
  induction t with
  | zero => simp [eventsBefore]
  | succ t ih =>
      simp only [eventsBefore]
      cases h : eventAtTime T hn hlc inputs σ t with
      | none =>
          have hne := (eventAtTime_eq_none_iff T hn hlc inputs σ t).mp h e
          rw [ih]
          omega
      | some e' =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e').mp h
          rw [List.mem_append, List.mem_singleton, ih]
          constructor
          · rintro (hlt | rfl)
            · exact Nat.lt_succ_of_lt hlt
            · rw [ht]; exact Nat.lt_succ_self t
          · intro hlt
            by_cases heq : canonTime T hn hlc inputs σ e = t
            · exact Or.inr (canonTime_injective T hn hlc inputs σ (heq.trans ht.symm))
            · exact Or.inl (by omega)

theorem eventsBefore_pairwise_lt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    (eventsBefore T hn hlc inputs σ t).Pairwise
      (fun a b => canonTime T hn hlc inputs σ a < canonTime T hn hlc inputs σ b) := by
  induction t with
  | zero => simp [eventsBefore]
  | succ t ih =>
      simp only [eventsBefore]
      cases h : eventAtTime T hn hlc inputs σ t with
      | none => exact ih
      | some e =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp h
          rw [List.pairwise_append]
          refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          rw [ht]
          exact (eventsBefore_mem_iff T hn hlc inputs σ t a).mp ha

theorem countBefore_spec {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (j : Fin n) (s : Nat) :
    s < countBefore T hn hlc inputs σ t j ↔
      ∃ h : IsCompleted T hn inputs σ j s,
        canonTime T hn hlc inputs σ ⟨(j, s), h⟩ < t := by
  induction t generalizing s with
  | zero =>
      simp [countBefore]
  | succ t ih =>
      simp only [countBefore]
      cases h : eventAtTime T hn hlc inputs σ t with
      | none =>
          have hne := (eventAtTime_eq_none_iff T hn hlc inputs σ t).mp h
          rw [ih]
          constructor
          · rintro ⟨hc, hlt⟩
            exact ⟨hc, Nat.lt_succ_of_lt hlt⟩
          · rintro ⟨hc, hlt⟩
            have hne' := hne ⟨(j, s), hc⟩
            exact ⟨hc, by omega⟩
      | some e =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp h
          by_cases hj : e.1.1 = j
          · simp only [hj, ↓reduceIte]
            rcases e with ⟨⟨j', s₀⟩, h₀⟩
            dsimp only at hj ht
            subst hj
            have hs₀_eq : s₀ = countBefore T hn hlc inputs σ t j' := by
              by_cases hlt : s₀ < countBefore T hn hlc inputs σ t j'
              · rcases (ih s₀).mp hlt with ⟨h₀', hct⟩
                have : canonTime T hn hlc inputs σ ⟨(j', s₀), h₀⟩ =
                    canonTime T hn hlc inputs σ ⟨(j', s₀), h₀'⟩ := rfl
                omega
              · by_cases hgt : countBefore T hn hlc inputs σ t j' < s₀
                · have h₁ : IsCompleted T hn inputs σ j' (countBefore T hn hlc inputs σ t j') :=
                    isCompleted_prefix_closed T hn inputs σ h₀ (Nat.le_of_lt hgt)
                  have hct := canonTime_strictMono T hn hlc inputs σ h₁ h₀ hgt
                  rw [ht] at hct
                  have := (ih (countBefore T hn hlc inputs σ t j')).mpr ⟨h₁, hct⟩
                  omega
                · omega
            constructor
            · intro hlt
              by_cases heq : s = countBefore T hn hlc inputs σ t j'
              · subst heq
                rw [← hs₀_eq]
                exact ⟨h₀, by rw [ht]; exact Nat.lt_succ_self t⟩
              · rcases (ih s).mp (by omega) with ⟨hc, hct⟩
                exact ⟨hc, Nat.lt_succ_of_lt hct⟩
            · rintro ⟨hc, hct⟩
              by_cases heq : canonTime T hn hlc inputs σ ⟨(j', s), hc⟩ = t
              · have hinj := canonTime_injective T hn hlc inputs σ (heq.trans ht.symm)
                have hs_eq : s = s₀ := congrArg (fun x => x.1.2) hinj
                omega
              · have := (ih s).mpr ⟨hc, by omega⟩
                omega
          · simp only [hj, ↓reduceIte]
            rw [ih]
            constructor
            · rintro ⟨hc, hlt⟩
              exact ⟨hc, Nat.lt_succ_of_lt hlt⟩
            · rintro ⟨hc, hlt⟩
              have hne : canonTime T hn hlc inputs σ ⟨(j, s), hc⟩ ≠ t := by
                intro heq
                have hinj := canonTime_injective T hn hlc inputs σ (heq.trans ht.symm)
                exact hj (congrArg (fun x => x.1.1) hinj).symm
              exact ⟨hc, by omega⟩

theorem eventAtTime_step_eq_countBefore {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t : Nat} {e : CompletedEvent T hn inputs σ}
    (he : eventAtTime T hn hlc inputs σ t = some e) :
    e.1.2 = countBefore T hn hlc inputs σ t e.1.1 := by
  have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp he
  rcases e with ⟨⟨j, s₀⟩, h₀⟩
  dsimp only at ht ⊢
  by_cases hlt : s₀ < countBefore T hn hlc inputs σ t j
  · rcases (countBefore_spec T hn hlc inputs σ t j s₀).mp hlt with ⟨h₀', hct⟩
    have : canonTime T hn hlc inputs σ ⟨(j, s₀), h₀⟩ =
        canonTime T hn hlc inputs σ ⟨(j, s₀), h₀'⟩ := rfl
    omega
  · by_cases hgt : countBefore T hn hlc inputs σ t j < s₀
    · have h₁ := isCompleted_prefix_closed T hn inputs σ h₀ (Nat.le_of_lt hgt)
      have hct := canonTime_strictMono T hn hlc inputs σ h₁ h₀ hgt
      rw [ht] at hct
      have := (countBefore_spec T hn hlc inputs σ t j
        (countBefore T hn hlc inputs σ t j)).mpr ⟨h₁, hct⟩
      omega
    · omega

/-- At each physical step `t`, the maximum published write version for virtual actor `j`
either remains unchanged (with the same value by `VirtWriteAt.unique`), or increases by `1`
precisely because `t` is the canonical physical step of a virtual `.put` operation of `j`. -/
theorem maxVersion_step_unchanged_or_canonPut {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) (j : Fin n) :
    ((sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version =
        (sampleWrites (runCfg T hn inputs σ t).memory j).version ∧
      (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value =
        (sampleWrites (runCfg T hn inputs σ t).memory j).value) ∨
    ∃ (s : Nat) (h : IsCompleted T hn inputs σ j s)
      (vlocal next : Local) (wc : Nat) (val : Shared),
      canonTime T hn hlc inputs σ ⟨(j, s), h⟩ = t ∧
      ((runCfg T hn inputs σ t).state (σ t)).mode = .dispatch ∧
      ((runCfg T hn inputs σ t).state (σ t)).cursor = j ∧
      ((runCfg T hn inputs σ t).state (σ t)).vstate j = .running vlocal s wc ∧
      T.op j vlocal = .put val next ∧
      (sampleWrites (runCfg T hn inputs σ t).memory j).version = wc ∧
      (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version = wc + 1 ∧
      (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value = val := by
  have hmono := maxWriteVersion_mono T hn inputs σ (Nat.le_succ t) j
  by_cases heq :
      (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version =
        (sampleWrites (runCfg T hn inputs σ t).memory j).version
  · left
    refine ⟨heq, ?_⟩
    let q₀ := (sampleWrites (runCfg T hn inputs σ t).memory j).source
    let q₁ := (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).source
    have hsrc₀ := sampleWrites_source (runCfg T hn inputs σ t).memory j
    have hsrc₁ := sampleWrites_source (runCfg T hn inputs σ (t + 1)).memory j
    have hw₀ : VirtWriteAt T (runCfg T hn inputs σ t) j
        (sampleWrites (runCfg T hn inputs σ t).memory j).version
        (sampleWrites (runCfg T hn inputs σ t).memory j).value := by
      have h := writeAt_reachable T hn inputs (runCfg_reachable T hn inputs σ t) q₀ j
      rwa [hsrc₀] at h
    have hw₁ : VirtWriteAt T (runCfg T hn inputs σ (t + 1)) j
        (sampleWrites (runCfg T hn inputs σ t).memory j).version
        (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value := by
      have h := writeAt_reachable T hn inputs (runCfg_reachable T hn inputs σ (t + 1)) q₁ j
      rwa [hsrc₁, heq] at h
    exact virtWriteAt_unique_across_time T hn inputs σ hw₁ hw₀
  · right
    have hlt : (sampleWrites (runCfg T hn inputs σ t).memory j).version <
        (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version := lt_of_le_of_ne hmono (Ne.symm heq)
    let p := σ t
    let q := (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).source
    have hsrc₁ := sampleWrites_source (runCfg T hn inputs σ (t + 1)).memory j
    have hq₁_ver : (((runCfg T hn inputs σ (t + 1)).memory q).writes j).version =
        (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version :=
      congrArg WriteEntry.version hsrc₁
    have hq₀_le : (((runCfg T hn inputs σ t).memory q).writes j).version ≤
        (sampleWrites (runCfg T hn inputs σ t).memory j).version :=
      sampleWrites_max (runCfg T hn inputs σ t).memory j q
    have hown := ownRowInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t)
    have hw0 := writeVersionInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t)
    have hw1 := writeVersionInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ (t + 1))
    have hnoskip := writeVersion_step_no_skip T hn hown hw0 p q j
    rw [← runCfg_succ] at hnoskip
    rcases hnoskip with hsame | ⟨hqp, hinc⟩
    · have : (((runCfg T hn inputs σ (t + 1)).memory q).writes j).version =
          (((runCfg T hn inputs σ t).memory q).writes j).version :=
        congrArg WriteEntry.version hsame
      omega
    · change ((runCfg T hn inputs σ (t+1)).memory q).writes j = _ at hsrc₁
      rw [hqp] at hsrc₁ hq₁_ver hq₀_le
      have hp₀_eq : (((runCfg T hn inputs σ t).memory p).writes j).version =
          (sampleWrites (runCfg T hn inputs σ t).memory j).version := by omega
      have hv₁_eq : (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version =
          (sampleWrites (runCfg T hn inputs σ t).memory j).version + 1 := by omega
      have hvs_ne :
          ((runCfg T hn inputs σ (t + 1)).state p).vstate j ≠
            ((runCfg T hn inputs σ t).state p).vstate j := by
        intro hsame
        have hi0 := hw0 p j
        have hi1 := hw1 p j
        rw [hsame] at hi1
        cases hvs : ((runCfg T hn inputs σ t).state p).vstate j with
        | uninitialized =>
            rw [hvs] at hi0 hi1
            rw [hi0, hi1] at hinc
            simp at hinc
        | running vl s wc =>
            rw [hvs] at hi0 hi1
            omega
      have hcases := vstate_step_cases T hn (runCfg T hn inputs σ t) p p j
      rw [← runCfg_succ] at hcases
      rcases hcases with hsame | ⟨_, hmode, hcur, hbranch⟩
      · exact absurd hsame hvs_ne
      · rcases hbranch with
          ⟨_, _, _, _, _, hv_next⟩ |
          ⟨vlocal, next, s, wc, val, hv, hop, hv_next⟩ |
          ⟨vlocal, s, wc, _, _, _, hv, _, _, _, hv_next⟩ |
          ⟨vlocal, next, s, wc, _, hv, _, hv_next⟩
        · have hi1 := hw1 p j
          rw [hv_next] at hi1
          omega
        · have hi0 := hw0 p j
          rw [hv] at hi0
          have hwc_eq : (sampleWrites (runCfg T hn inputs σ t).memory j).version = wc := by
            rw [← hp₀_eq, hi0.1]
          have hcomp : IsCompleted T hn inputs σ j s :=
            ⟨t + 1, p, next, s + 1, wc + 1, hv_next, Nat.le_refl _⟩
          have hqual : QualifiesAt T hn inputs σ j s t :=
            ⟨vlocal, wc, hmode, hcur, hv, by simp [hop]⟩
          have hct_eq : canonTime T hn hlc inputs σ ⟨(j, s), hcomp⟩ = t := by
            have hle := canonTime_le T hn hlc inputs σ ⟨(j, s), hcomp⟩ hqual
            by_contra hne
            have hlt' : canonTime T hn hlc inputs σ ⟨(j, s), hcomp⟩ < t := by omega
            set t' := canonTime T hn hlc inputs σ ⟨(j, s), hcomp⟩
            rcases canonTime_spec T hn hlc inputs σ ⟨(j, s), hcomp⟩ with
              ⟨vl', wc', hmode', hcur', hv', _⟩
            have hr' := virtReplayInvariant_reachable T hn inputs
              (runCfg_reachable T hn inputs σ t') (σ t') j vl' s wc' hv'
            have hr := virtReplayInvariant_reachable T hn inputs
              (runCfg_reachable T hn inputs σ t) p j vlocal s wc hv
            obtain ⟨hvl_eq, hwc'_eq⟩ := virtReplay_unique_across_time T hn inputs σ hr' hr
            subst vl'; subst wc'
            have hput' := simStep_put_writes T hn hmode' hcur' hv' hop
            rw [← runCfg_succ] at hput'
            have hver' : (((runCfg T hn inputs σ (t' + 1)).memory (σ t')).writes j).version =
                wc + 1 := congrArg WriteEntry.version hput'.1
            have hle_t : wc + 1 ≤ (((runCfg T hn inputs σ t).memory (σ t')).writes j).version := by
              rw [← hver']
              exact writeVersion_mono T hn inputs σ hlt' (σ t') j
            have hmax := sampleWrites_max (runCfg T hn inputs σ t).memory j (σ t')
            omega
          have hval_eq : (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value = val := by
            have h1 : VirtWriteAt T (runCfg T hn inputs σ (t + 1)) j (wc + 1)
                (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value := by
              have h := writeAt_reachable T hn inputs (runCfg_reachable T hn inputs σ (t + 1)) p j
              rw [hsrc₁, hv₁_eq, hwc_eq] at h
              exact h
            have h2 : VirtWriteAt T (runCfg T hn inputs σ (t + 1)) j (wc + 1) val := by
              have hr := virtReplayInvariant_reachable T hn inputs
                (runCfg_reachable T hn inputs σ t) p j vlocal s wc hv
              exact .put (virtReplay_mono T hn inputs σ hr (Nat.le_succ t)) hop
            exact VirtWriteAt.unique h1 h2
          refine ⟨s, hcomp, vlocal, next, wc, val, hct_eq, hmode, hcur, hv, hop,
            hwc_eq, by rw [hv₁_eq, hwc_eq], hval_eq⟩
        · have hi0 := hw0 p j
          have hi1 := hw1 p j
          rw [hv] at hi0
          rw [hv_next] at hi1
          omega
        · have hi0 := hw0 p j
          have hi1 := hw1 p j
          rw [hv] at hi0
          rw [hv_next] at hi1
          omega

/-! ## Operational Snapshot Replay Correctness -/

/-- Inductive invariant linking the virtual snapshot replay `virtCfgAt t` to the
physical BG simulator execution `runCfg t`. -/
def ReplayInv {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) : Prop :=
  (∀ j : Fin n,
    (virtCfgAt T hn hlc inputs σ t).memory j =
      (sampleWrites (runCfg T hn inputs σ t).memory j).value) ∧
  (∀ j : Fin n,
    countBefore T hn hlc inputs σ t j = 0 →
      (virtCfgAt T hn hlc inputs σ t).state j = T.initState j (virtInput T hn inputs σ j) ∧
      (sampleWrites (runCfg T hn inputs σ t).memory j).version = 0) ∧
  (∀ (j : Fin n) (t_init : Nat) (inp : Input),
    Settled (projectInstance (runCfg T hn inputs σ t_init) ⟨j, 0⟩) (.inputVal inp) →
      EverVirtReplay T hn inputs σ j
        (countBefore T hn hlc inputs σ t j)
        ((virtCfgAt T hn hlc inputs σ t).state j)
        (sampleWrites (runCfg T hn inputs σ t).memory j).version)

theorem virtCfgAt_succ_none {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) {t : Nat}
    (hnone : eventAtTime T hn hlc inputs σ t = none) :
    virtCfgAt T hn hlc inputs σ (t + 1) = virtCfgAt T hn hlc inputs σ t := by
  unfold virtCfgAt schedBefore
  simp [eventsBefore, hnone]

theorem virtCfgAt_succ_some {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) {t : Nat}
    {e : CompletedEvent T hn inputs σ}
    (hsome : eventAtTime T hn hlc inputs σ t = some e) :
    virtCfgAt T hn hlc inputs σ (t + 1) =
      snapshotStep T (virtCfgAt T hn hlc inputs σ t) e.1.1 := by
  unfold virtCfgAt schedBefore
  simp [eventsBefore, hsome, snapshotRun_append]

/-- Main operational replay theorem: for every physical time `t`, the sorted prefix of
canonically timed completed events through `t` replays legally on `virtInput` and its
memory matches `sampleWrites (runCfg t).memory` (including version 0). -/
theorem virtCfgAt_invariant {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    ReplayInv T hn hlc inputs σ t := by
  induction t with
  | zero =>
      have hver0 : ∀ j : Fin n, (sampleWrites (runCfg T hn inputs σ 0).memory j).version = 0 := by
        intro j
        have hsrc := sampleWrites_source (runCfg T hn inputs σ 0).memory j
        have hinit : ((runCfg T hn inputs σ 0).memory
            (sampleWrites (runCfg T hn inputs σ 0).memory j).source).writes j =
              ⟨0, T.initMemory j⟩ := rfl
        rw [hinit] at hsrc
        exact (congrArg WriteEntry.version hsrc).symm
      refine ⟨?_, ?_, ?_⟩
      · intro j
        have hw0 := writeVersionInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ 0)
        have hval := sampleWrites_zero_eq_init T hw0 j (hver0 j)
        simpa [virtCfgAt, schedBefore, eventsBefore, SnapshotConfig.init] using hval.symm
      · intro j _
        exact ⟨rfl, hver0 j⟩
      · intro j t_init inp hs
        have hvi := virtInput_eq_of_settled T hn inputs σ hs
        refine ⟨t_init, ?_⟩
        rw [hver0 j]
        simpa [countBefore, virtCfgAt, schedBefore, eventsBefore, SnapshotConfig.init, hvi] using
          VirtReplay.init hs
  | succ t ih =>
      rcases ih with ⟨hmem, hzero, hrep⟩
      unfold ReplayInv
      cases hev : eventAtTime T hn hlc inputs σ t with
      | none =>
          have hnone := (eventAtTime_eq_none_iff T hn hlc inputs σ t).mp hev
          have hsw : ∀ j : Fin n,
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version =
                (sampleWrites (runCfg T hn inputs σ t).memory j).version ∧
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value =
                (sampleWrites (runCfg T hn inputs σ t).memory j).value := by
            intro j
            rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t j with
              hsame | ⟨s, hc, _, _, _, _, hct, _⟩
            · exact hsame
            · exact absurd hct (hnone ⟨(j, s), hc⟩)
          rw [virtCfgAt_succ_none T hn hlc inputs σ hev]
          refine ⟨?_, ?_, ?_⟩
          · intro j
            rw [(hsw j).2]
            exact hmem j
          · intro j hcnt
            simp only [countBefore, hev] at hcnt
            rw [(hsw j).1]
            exact hzero j hcnt
          · intro j t_init inp hs
            simp only [countBefore, hev]
            rw [(hsw j).1]
            exact hrep j t_init inp hs
      | some e =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp hev
          have hs_eq := eventAtTime_step_eq_countBefore T hn hlc inputs σ hev
          rcases e with ⟨⟨j, s⟩, hcomp⟩
          dsimp only at ht hs_eq
          have hqual := canonTime_spec T hn hlc inputs σ ⟨(j, s), hcomp⟩
          dsimp only at hqual
          rw [ht] at hqual
          rcases hqual with ⟨vlocal, wc, hmode, hcur, hv, hop_qual⟩
          have hr_t : VirtReplay T (runCfg T hn inputs σ t) j s vlocal wc :=
            virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t)
              (σ t) j vlocal s wc hv
          rcases virtReplay_has_init hr_t with ⟨inp₀, hs₀⟩
          have hrep_j := hrep j t inp₀ hs₀
          rw [← hs_eq] at hrep_j
          obtain ⟨hstate_j, hwc_j⟩ :=
            everVirtReplay_unique T hn inputs σ hrep_j ⟨t, hr_t⟩
          have hsw_ne : ∀ u : Fin n, u ≠ j →
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory u).version =
                (sampleWrites (runCfg T hn inputs σ t).memory u).version ∧
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory u).value =
                (sampleWrites (runCfg T hn inputs σ t).memory u).value := by
            intro u hne
            rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t u with
              hsame | ⟨s', hc', _, _, _, _, hct', _⟩
            · exact hsame
            · have hinj := canonTime_injective T hn hlc inputs σ (hct'.trans ht.symm)
              exact absurd (congrArg (fun x => x.1.1) hinj) hne
          rw [virtCfgAt_succ_some T hn hlc inputs σ hev]
          dsimp only
          cases hop : T.op j vlocal with
          | put val next =>
              have hput_mem :
                  (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version = wc + 1 ∧
                  (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value = val := by
                have hput := simStep_put_writes T hn hmode hcur hv hop
                rw [← runCfg_succ] at hput
                have hver_p :
                    (((runCfg T hn inputs σ (t + 1)).memory (σ t)).writes j).version = wc + 1 :=
                  congrArg WriteEntry.version hput.1
                have hge : wc + 1 ≤ (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version := by
                  rw [← hver_p]
                  exact sampleWrites_max (runCfg T hn inputs σ (t + 1)).memory j (σ t)
                rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t j with
                  ⟨hsame_v, _⟩ | ⟨s', hc', vl', next', wc', val', hct', _, _, hv', hop', hwc', hv1', hval1'⟩
                · omega
                · have hinj := canonTime_injective T hn hlc inputs σ (hct'.trans ht.symm)
                  have hs' : s' = s := congrArg (fun x => x.1.2) hinj
                  subst s'
                  have hr' := virtReplayInvariant_reachable T hn inputs
                    (runCfg_reachable T hn inputs σ t) (σ t) j vl' s wc' hv'
                  obtain ⟨hvl_eq, hwc_eq⟩ := virtReplay_unique_across_time T hn inputs σ hr' hr_t
                  subst vl'
                  rw [hwc_eq] at hv1'
                  rw [hop] at hop'
                  injection hop' with hval_eq _
                  exact ⟨hv1', hval1'.trans hval_eq.symm⟩
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j next
                      memory := setAt (virtCfgAt T hn hlc inputs σ t).memory j val
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                by_cases huj : u = j
                · subst huj
                  simp [setAt_self, hput_mem.2]
                · simp [setAt_ne _ huj, (hsw_ne u huj).2, hmem u]
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj, (hsw_ne u huj).1]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, hput_mem.1, ← hs_eq]
                  exact ⟨t, VirtReplay.put hr_t hop⟩
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj, (hsw_ne u huj).1]
                  exact hrep u t_init inp hs
          | read cont =>
              rw [hop] at hop_qual
              rcases hop_qual with ⟨hph_idle, t_set, hset⟩
              have hmem_eq :
                  (runCfg T hn inputs σ (t + 1)).memory = (runCfg T hn inputs σ t).memory := by
                rw [runCfg_succ]
                exact simStep_read_idle_memory T hn hmode hcur hv hop hph_idle
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j
                        (cont (virtCfgAt T hn hlc inputs σ t).memory)
                      memory := (virtCfgAt T hn hlc inputs σ t).memory
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg, hmem_eq]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                exact hmem u
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, ← hs_eq, hwc_j]
                  have hmem_fn : (virtCfgAt T hn hlc inputs σ t).memory =
                      fun w => (sampleWrites (runCfg T hn inputs σ t).memory w).value :=
                    funext hmem
                  rw [hmem_fn]
                  refine ⟨max t t_set, ?_⟩
                  exact VirtReplay.read
                    (virtReplay_mono T hn inputs σ hr_t (Nat.le_max_left t t_set))
                    hop
                    (settled_mono T hn inputs σ hset (Nat.le_max_right t t_set))
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj]
                  exact hrep u t_init inp hs
          | decide val next =>
              have hdec := simStep_decide_effect T hn hmode hcur hv hop
              have hmem_eq :
                  (runCfg T hn inputs σ (t + 1)).memory = (runCfg T hn inputs σ t).memory := by
                rw [runCfg_succ]
                exact hdec.2.1
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j next
                      memory := (virtCfgAt T hn hlc inputs σ t).memory
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions ++ [⟨j, val⟩] } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg, hmem_eq]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                exact hmem u
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, ← hs_eq, hwc_j]
                  exact ⟨t, VirtReplay.decide hr_t hop⟩
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj]
                  exact hrep u t_init inp hs
          | noop =>
              rw [hop] at hop_qual
              exact False.elim hop_qual

/-! ## Explicit Canonical-Time Characterizations -/

/-- For a completed virtual `.put` operation publishing version `wc + 1`, its canonical time
is the first physical step that publishes version `wc + 1` for its virtual owner `j`. -/
theorem canonTime_put_is_first_publication {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s wc : Nat} {vlocal next : Local} {val : Shared}
    (h : IsCompleted T hn inputs σ j s)
    (hrep : EverVirtReplay T hn inputs σ j s vlocal wc)
    (hop : T.op j vlocal = .put val next) :
    let t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
    (((runCfg T hn inputs σ (t₀ + 1)).memory (σ t₀)).writes j = ⟨wc + 1, val⟩) ∧
    (∀ q : Fin (k + 1), (((runCfg T hn inputs σ t₀).memory q).writes j).version ≤ wc) ∧
    (∀ t < t₀, ∀ q : Fin (k + 1),
      (((runCfg T hn inputs σ (t + 1)).memory q).writes j).version ≤ wc) := by
  set t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
  rcases canonTime_spec T hn hlc inputs σ ⟨(j, s), h⟩ with ⟨vl', wc', hmode, hcur, hv, _⟩
  have hr' : VirtReplay T (runCfg T hn inputs σ t₀) j s vl' wc' :=
    virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₀)
      (σ t₀) j vl' s wc' hv
  obtain ⟨hvl_eq, hwc_eq⟩ := everVirtReplay_unique T hn inputs σ ⟨t₀, hr'⟩ hrep
  subst vl'; subst wc'
  have hput := simStep_put_writes T hn hmode hcur hv hop
  rw [← runCfg_succ] at hput
  have hinv := virtCfgAt_invariant T hn hlc inputs σ t₀
  rcases virtReplay_has_init hr' with ⟨inp, hs⟩
  have hev : eventAtTime T hn hlc inputs σ t₀ = some ⟨(j, s), h⟩ :=
    (eventAtTime_eq_some_iff T hn hlc inputs σ t₀ ⟨(j, s), h⟩).mpr rfl
  have hs_cnt := eventAtTime_step_eq_countBefore T hn hlc inputs σ hev
  dsimp only at hs_cnt
  have hrep_cfg := hinv.2.2 j t₀ inp hs
  rw [← hs_cnt] at hrep_cfg
  obtain ⟨_, hmax_wc⟩ := everVirtReplay_unique T hn inputs σ hrep_cfg hrep
  have hle_t₀ : ∀ q : Fin (k + 1), (((runCfg T hn inputs σ t₀).memory q).writes j).version ≤ wc := by
    intro q
    rw [← hmax_wc]
    exact sampleWrites_max (runCfg T hn inputs σ t₀).memory j q
  refine ⟨hput.1, hle_t₀, ?_⟩
  intro t hlt q
  exact Nat.le_trans (writeVersion_mono T hn inputs σ hlt q j) (hle_t₀ q)

/-- For a completed virtual `.decide` operation, its canonical time is the first physical
step at which any simulator advances virtual actor `j` from `s` to `s + 1`. -/
theorem canonTime_decide_is_first_advance {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s wc : Nat} {vlocal next : Local} {val : V}
    (h : IsCompleted T hn inputs σ j s)
    (hrep : EverVirtReplay T hn inputs σ j s vlocal wc)
    (hop : T.op j vlocal = .decide val next) :
    let t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
    ((runCfg T hn inputs σ t₀).state (σ t₀)).vstate j = .running vlocal s wc ∧
    ((runCfg T hn inputs σ (t₀ + 1)).state (σ t₀)).vstate j = .running next (s + 1) wc ∧
    (∀ t ≤ t₀, ∀ q : Fin (k + 1), ¬ CompletedByAt T hn inputs σ t q j s) := by
  set t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
  rcases canonTime_spec T hn hlc inputs σ ⟨(j, s), h⟩ with ⟨vl', wc', hmode, hcur, hv, _⟩
  have hr' : VirtReplay T (runCfg T hn inputs σ t₀) j s vl' wc' :=
    virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₀)
      (σ t₀) j vl' s wc' hv
  obtain ⟨hvl_eq, hwc_eq⟩ := everVirtReplay_unique T hn inputs σ ⟨t₀, hr'⟩ hrep
  subst hvl_eq; subst hwc_eq
  have hdec := simStep_decide_effect T hn hmode hcur hv hop
  rw [← runCfg_succ] at hdec
  refine ⟨hv, hdec.1, ?_⟩
  intro t hle q hcomp
  have hlt := canonTime_lt_of_completedByAt T hn hlc inputs σ hcomp h
  omega

/-- For a completed virtual `.read` operation with settled scan `snap`, its canonical time
is the earliest physical step at which a simulator sampling `⟨j, s + 1⟩` captures `snap`. -/
theorem canonTime_read_is_first_agreed_sample {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {j : Fin n} {s wc t_set : Nat} {vlocal : Local} {cont : (Fin n → Shared) → Local}
    {snap : Fin n → SampledWrite k Shared}
    (h : IsCompleted T hn inputs σ j s)
    (hrep : EverVirtReplay T hn inputs σ j s vlocal wc)
    (hop : T.op j vlocal = .read cont)
    (hset : Settled (projectInstance (runCfg T hn inputs σ t_set) ⟨j, s + 1⟩) (.scanVal snap)) :
    let t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
    ((runCfg T hn inputs σ t₀).state (σ t₀)).mode = .dispatch ∧
    ((runCfg T hn inputs σ t₀).state (σ t₀)).cursor = j ∧
    ((runCfg T hn inputs σ t₀).state (σ t₀)).vstate j = .running vlocal s wc ∧
    ((runCfg T hn inputs σ t₀).state (σ t₀)).saPhase ⟨j, s + 1⟩ = .idle ∧
    sampleWrites (runCfg T hn inputs σ t₀).memory = snap ∧
    (∀ t < t₀, ¬ QualifiesAt T hn inputs σ j s t) := by
  set t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
  rcases canonTime_spec T hn hlc inputs σ ⟨(j, s), h⟩ with ⟨vl', wc', hmode, hcur, hv, hq⟩
  have hr' : VirtReplay T (runCfg T hn inputs σ t₀) j s vl' wc' :=
    virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₀)
      (σ t₀) j vl' s wc' hv
  obtain ⟨hvl_eq, hwc_eq⟩ := everVirtReplay_unique T hn inputs σ ⟨t₀, hr'⟩ hrep
  subst hvl_eq; subst hwc_eq
  rw [hop] at hq
  rcases hq with ⟨hph, t_set', hset'⟩
  have heq := settled_unique_across_time T hn inputs σ hset' hset
  injection heq with hsnap_eq
  exact ⟨hmode, hcur, hv, hph, hsnap_eq,
    fun t hlt => canonTime_min T hn hlc inputs σ ⟨(j, s), h⟩ hlt⟩

/-! ## Decision Correspondence -/

/-- Exact characterization of the virtual decisions emitted in `virtCfgAt t`. -/
theorem virtCfgAt_decisions_mem {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (t : Nat) (d : EmittedDecision n V) :
    d ∈ (virtCfgAt T hn hlc inputs σ t).decisions ↔
    ∃ (s : Nat) (h : IsCompleted T hn inputs σ d.actor s),
      canonTime T hn hlc inputs σ ⟨(d.actor, s), h⟩ < t ∧
      ∃ (vl next : Local) (wc : Nat),
        EverVirtReplay T hn inputs σ d.actor s vl wc ∧
        T.op d.actor vl = .decide d.value next := by
  induction t with
  | zero =>
      simp [virtCfgAt, schedBefore, eventsBefore, SnapshotConfig.init]
  | succ t ih =>
      cases hev : eventAtTime T hn hlc inputs σ t with
      | none =>
          rw [virtCfgAt_succ_none T hn hlc inputs σ hev, ih]
          have hnone := (eventAtTime_eq_none_iff T hn hlc inputs σ t).mp hev
          constructor
          · rintro ⟨s, h, hlt, vl, next, wc, hrep, hop⟩
            exact ⟨s, h, Nat.lt_succ_of_lt hlt, vl, next, wc, hrep, hop⟩
          · rintro ⟨s, h, hlt, vl, next, wc, hrep, hop⟩
            have hne := hnone ⟨(d.actor, s), h⟩
            exact ⟨s, h, by omega, vl, next, wc, hrep, hop⟩
      | some e =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp hev
          have hs_eq := eventAtTime_step_eq_countBefore T hn hlc inputs σ hev
          rcases e with ⟨⟨j, s₀⟩, h₀⟩
          dsimp only at ht hs_eq
          have hqual := canonTime_spec T hn hlc inputs σ ⟨(j, s₀), h₀⟩
          dsimp only at hqual
          rw [ht] at hqual
          rcases hqual with ⟨vl₀, wc₀, _, _, hv₀, hq₀⟩
          have hr₀ := virtReplayInvariant_reachable T hn inputs
            (runCfg_reachable T hn inputs σ t) (σ t) j vl₀ s₀ wc₀ hv₀
          rcases virtReplay_has_init hr₀ with ⟨inp₀, hs_init⟩
          have hinv := virtCfgAt_invariant T hn hlc inputs σ t
          have hrep_j := hinv.2.2 j t inp₀ hs_init
          rw [← hs_eq] at hrep_j
          obtain ⟨hstate_j, _⟩ := everVirtReplay_unique T hn inputs σ hrep_j ⟨t, hr₀⟩
          rw [virtCfgAt_succ_some T hn hlc inputs σ hev]
          dsimp only
          cases hop₀ : T.op j vl₀ with
          | put val next =>
              have hdec_eq :
                  (snapshotStep T (virtCfgAt T hn hlc inputs σ t) j).decisions =
                    (virtCfgAt T hn hlc inputs σ t).decisions := by
                simp [snapshotStep, hstate_j, hop₀]
              rw [hdec_eq, ih]
              constructor
              · rintro ⟨s, h, hlt, vl, next', wc, hrep, hop⟩
                exact ⟨s, h, Nat.lt_succ_of_lt hlt, vl, next', wc, hrep, hop⟩
              · rintro ⟨s, h, hlt, vl, next', wc, hrep, hop⟩
                by_cases hct : canonTime T hn hlc inputs σ ⟨(d.actor, s), h⟩ = t
                · have hinj := canonTime_injective T hn hlc inputs σ (hct.trans ht.symm)
                  have hj : d.actor = j := congrArg (fun x => x.1.1) hinj
                  have hs : s = s₀ := congrArg (fun x => x.1.2) hinj
                  subst hs
                  rw [hj] at hrep hop
                  obtain ⟨hvl, _⟩ := everVirtReplay_unique T hn inputs σ hrep ⟨t, hr₀⟩
                  rw [hvl, hop₀] at hop
                  cases hop
                · exact ⟨s, h, by omega, vl, next', wc, hrep, hop⟩
          | read cont =>
              have hdec_eq :
                  (snapshotStep T (virtCfgAt T hn hlc inputs σ t) j).decisions =
                    (virtCfgAt T hn hlc inputs σ t).decisions := by
                simp [snapshotStep, hstate_j, hop₀]
              rw [hdec_eq, ih]
              constructor
              · rintro ⟨s, h, hlt, vl, next', wc, hrep, hop⟩
                exact ⟨s, h, Nat.lt_succ_of_lt hlt, vl, next', wc, hrep, hop⟩
              · rintro ⟨s, h, hlt, vl, next', wc, hrep, hop⟩
                by_cases hct : canonTime T hn hlc inputs σ ⟨(d.actor, s), h⟩ = t
                · have hinj := canonTime_injective T hn hlc inputs σ (hct.trans ht.symm)
                  have hj : d.actor = j := congrArg (fun x => x.1.1) hinj
                  have hs : s = s₀ := congrArg (fun x => x.1.2) hinj
                  subst hs
                  rw [hj] at hrep hop
                  obtain ⟨hvl, _⟩ := everVirtReplay_unique T hn inputs σ hrep ⟨t, hr₀⟩
                  rw [hvl, hop₀] at hop
                  cases hop
                · exact ⟨s, h, by omega, vl, next', wc, hrep, hop⟩
          | decide val₀ next₀ =>
              have hdec_eq :
                  (snapshotStep T (virtCfgAt T hn hlc inputs σ t) j).decisions =
                    (virtCfgAt T hn hlc inputs σ t).decisions ++ [⟨j, val₀⟩] := by
                simp [snapshotStep, hstate_j, hop₀]
              rw [hdec_eq, List.mem_append, List.mem_singleton, ih]
              constructor
              · rintro (⟨s, h, hlt, vl, next', wc, hrep, hop⟩ | rfl)
                · exact ⟨s, h, Nat.lt_succ_of_lt hlt, vl, next', wc, hrep, hop⟩
                · exact ⟨s₀, h₀, by rw [ht]; exact Nat.lt_succ_self t, vl₀, next₀, wc₀,
                    ⟨t, hr₀⟩, hop₀⟩
              · rintro ⟨s, h, hlt, vl, next', wc, hrep, hop⟩
                by_cases hct : canonTime T hn hlc inputs σ ⟨(d.actor, s), h⟩ = t
                · right
                  have hinj := canonTime_injective T hn hlc inputs σ (hct.trans ht.symm)
                  have hj : d.actor = j := congrArg (fun x => x.1.1) hinj
                  have hs : s = s₀ := congrArg (fun x => x.1.2) hinj
                  subst hs
                  have hrep' : EverVirtReplay T hn inputs σ j s vl wc := by rwa [← hj]
                  obtain ⟨hvl, _⟩ := everVirtReplay_unique T hn inputs σ hrep' ⟨t, hr₀⟩
                  have hop' : T.op j vl = .decide d.value next' := by rwa [← hj]
                  rw [hvl, hop₀] at hop'
                  injection hop' with hval_eq _
                  exact EmittedDecision.ext hj hval_eq.symm
                · left
                  exact ⟨s, h, by omega, vl, next', wc, hrep, hop⟩
          | noop =>
              rw [hop₀] at hq₀
              exact False.elim hq₀

/-- Any physical decision emitted in the first `T_time` physical steps appears among the
actual virtual decisions of `virtCfgAt T_time` with its virtual owner and value. -/
theorem physical_decision_in_virtCfgAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (T_time : Nat)
    {d : EmittedDecision (k + 1) V}
    (hd : d ∈ (runCfg T hn inputs σ T_time).decisions) :
    ∃ j : Fin n, ⟨j, d.value⟩ ∈ (virtCfgAt T hn hlc inputs σ T_time).decisions := by
  induction T_time with
  | zero =>
      simp [runCfg_zero, simInit, SnapshotConfig.init] at hd
  | succ t ih =>
      rw [runCfg_succ] at hd
      rcases simStep_decisions_cases T hn (runCfg T hn inputs σ t) (σ t) with
        hsame | ⟨vlocal, next, s, wc, val, hmode, hv, hop, _, hv_next, hdec⟩
      · rw [hsame] at hd
        rcases ih hd with ⟨j, hj⟩
        refine ⟨j, (virtCfgAt_decisions_mem T hn hlc inputs σ (t + 1) ⟨j, d.value⟩).mpr ?_⟩
        rcases (virtCfgAt_decisions_mem T hn hlc inputs σ t ⟨j, d.value⟩).mp hj with
          ⟨s, h, hlt, vl, nxt, wc', hrep, hop'⟩
        exact ⟨s, h, Nat.lt_succ_of_lt hlt, vl, nxt, wc', hrep, hop'⟩
      · rw [hdec, List.mem_append, List.mem_singleton] at hd
        rcases hd with hprev | rfl
        · rcases ih hprev with ⟨j, hj⟩
          refine ⟨j, (virtCfgAt_decisions_mem T hn hlc inputs σ (t + 1) ⟨j, d.value⟩).mpr ?_⟩
          rcases (virtCfgAt_decisions_mem T hn hlc inputs σ t ⟨j, d.value⟩).mp hj with
            ⟨s', h', hlt, vl, nxt, wc', hrep, hop'⟩
          exact ⟨s', h', Nat.lt_succ_of_lt hlt, vl, nxt, wc', hrep, hop'⟩
        · let j := ((runCfg T hn inputs σ t).state (σ t)).cursor
          have hcomp : IsCompleted T hn inputs σ j s := by
            refine ⟨t + 1, σ t, next, s + 1, wc, ?_, Nat.le_refl _⟩
            rw [runCfg_succ]
            exact hv_next
          have hqual : QualifiesAt T hn inputs σ j s t :=
            ⟨vlocal, wc, hmode, rfl, hv, by have hop' : T.op j vlocal = _ := hop; rw [hop']; trivial⟩
          have hlt : canonTime T hn hlc inputs σ ⟨(j, s), hcomp⟩ < t + 1 :=
            Nat.lt_succ_of_le (canonTime_le T hn hlc inputs σ ⟨(j, s), hcomp⟩ hqual)
          have hr := virtReplayInvariant_reachable T hn inputs
            (runCfg_reachable T hn inputs σ t) (σ t) j vlocal s wc hv
          refine ⟨j, (virtCfgAt_decisions_mem T hn hlc inputs σ (t + 1) ⟨j, val⟩).mpr ?_⟩
          exact ⟨s, hcomp, hlt, vlocal, next, wc, ⟨t, hr⟩, hop⟩

/-! ## Finite Legal Prefix Extraction (for `SnapshotSolution.safety`) -/

/-- For any finite physical prefix `T_time`, `schedBefore T_time` is a legal finite
virtual schedule on `virtInput` (whose inputs all come from physical inputs) capturing
every physical decision emitted in that prefix. -/
theorem prefix_replay_safety {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (T_time : Nat) :
    (∀ j : Fin n, ∃ p : Fin (k + 1), virtInput T hn inputs σ j = inputs p) ∧
    (∀ d ∈ (runCfg T hn inputs σ T_time).decisions,
      ∃ j : Fin n,
        ⟨j, d.value⟩ ∈
          (snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
            (schedBefore T hn hlc inputs σ T_time)).decisions) :=
  ⟨virtInput_mem_physical T hn hlc inputs σ,
   fun _ hd => physical_decision_in_virtCfgAt T hn hlc inputs σ T_time hd⟩

/-- When the set of completed virtual operations is finite, there is a single legal
finite virtual schedule `sched : List (Fin n)` on `virtInput` containing every
completed virtual operation and every physical decision emitted at any time along `σ`. -/
theorem finite_replay_prefix {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hfin : Finite (CompletedEvent T hn inputs σ)) :
    ∃ (T_end : Nat),
      (∀ e : CompletedEvent T hn inputs σ, e ∈ eventsBefore T hn hlc inputs σ T_end) ∧
      (∀ j : Fin n, ∃ p : Fin (k + 1), virtInput T hn inputs σ j = inputs p) ∧
      (∀ (t : Nat) (d : EmittedDecision (k + 1) V),
        d ∈ (runCfg T hn inputs σ t).decisions →
        ∃ j : Fin n,
          ⟨j, d.value⟩ ∈
            (snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
              (schedBefore T hn hlc inputs σ T_end)).decisions) := by
  classical
  have huniv : (Set.univ : Set (CompletedEvent T hn inputs σ)).Finite := Set.toFinite _
  let S : Finset (CompletedEvent T hn inputs σ) := huniv.toFinset
  have hbound : ∀ (F : Finset (CompletedEvent T hn inputs σ)),
      ∃ M : Nat, ∀ e ∈ F, canonTime T hn hlc inputs σ e < M := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a F _ ih =>
        rcases ih with ⟨M, hM⟩
        refine ⟨max (canonTime T hn hlc inputs σ a + 1) M, ?_⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heF
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
        · exact Nat.lt_of_lt_of_le (hM e heF) (Nat.le_max_right _ _)
  rcases hbound S with ⟨T_end, hT⟩
  have hall : ∀ e : CompletedEvent T hn inputs σ, canonTime T hn hlc inputs σ e < T_end := by
    intro e
    exact hT e (huniv.mem_toFinset.mpr trivial)
  refine ⟨T_end, ?_, virtInput_mem_physical T hn hlc inputs σ, ?_⟩
  · intro e
    exact (eventsBefore_mem_iff T hn hlc inputs σ T_end e).mpr (hall e)
  · intro t d hd
    rcases physical_decision_in_virtCfgAt T hn hlc inputs σ t hd with ⟨j, hj⟩
    rcases (virtCfgAt_decisions_mem T hn hlc inputs σ t ⟨j, d.value⟩).mp hj with
      ⟨s, h, _, vl, next, wc, hrep, hop⟩
    exact ⟨j, (virtCfgAt_decisions_mem T hn hlc inputs σ T_end ⟨j, d.value⟩).mpr
      ⟨s, h, hall ⟨(j, s), h⟩, vl, next, wc, hrep, hop⟩⟩

/-! ## Infinite Event Enumeration, Cofinality, and Local Decision Representation -/

/-- Linear order on completed virtual operations induced by their injective canonical
physical step times. -/
@[instance_reducible] noncomputable def completedEventLinearOrder {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    LinearOrder (CompletedEvent T hn inputs σ) :=
  LinearOrder.lift' (canonTime T hn hlc inputs σ) (canonTime_injective T hn hlc inputs σ)

/-- Every completed virtual operation has only finitely many predecessors in canonical order. -/
theorem completedEvent_finitePast {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) :
    letI := completedEventLinearOrder T hn hlc inputs σ
    ∀ e : CompletedEvent T hn inputs σ, (Set.Iio e).Finite := by
  letI := completedEventLinearOrder T hn hlc inputs σ
  intro e
  let f : Set.Iio e → Fin (canonTime T hn hlc inputs σ e) :=
    fun x => ⟨canonTime T hn hlc inputs σ x.1, x.2⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (canonTime_injective T hn hlc inputs σ (congrArg Fin.val h))
  haveI : Finite (Set.Iio e) := Finite.of_injective f hf
  exact Set.toFinite (Set.Iio e)

/-- Order-preserving enumeration of all completed virtual operations when infinitely many occur. -/
noncomputable def eventEnum {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) :
    letI := completedEventLinearOrder T hn hlc inputs σ
    ℕ ≃o CompletedEvent T hn inputs σ :=
  letI := completedEventLinearOrder T hn hlc inputs σ
  letI := hinf
  enumerateOrderedEvents (completedEvent_finitePast T hn hlc inputs σ)

/-- Enumerated infinite virtual schedule extracted when infinitely many virtual operations complete. -/
noncomputable def virtSchedule {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) : Nat → Fin n :=
  fun m => (eventEnum T hn hlc inputs σ hinf m).1.1

private theorem eventsBefore_eq_of_none_between {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hnone : ∀ t, t₁ ≤ t → t < t₂ → eventAtTime T hn hlc inputs σ t = none) :
    eventsBefore T hn hlc inputs σ t₂ = eventsBefore T hn hlc inputs σ t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Nat.add_succ, eventsBefore]
      rw [hnone (t₁ + d) (Nat.le_add_right _ _) (Nat.lt_succ_self _)]
      exact ih (Nat.le_add_right _ _) (fun t h1 h2 => hnone t h1 (Nat.lt_trans h2 (Nat.lt_succ_self _)))

/-- The sorted list of canonically timed events strictly before `canonTime (eventEnum m)`
is identically the `m`-element prefix of `eventEnum`. -/
theorem eventsBefore_enum_eq {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) (m : Nat) :
    eventsBefore T hn hlc inputs σ
        (canonTime T hn hlc inputs σ (eventEnum T hn hlc inputs σ hinf m)) =
      prefixSched (fun i => eventEnum T hn hlc inputs σ hinf i) m := by
  letI := completedEventLinearOrder T hn hlc inputs σ
  let enum := eventEnum T hn hlc inputs σ hinf
  induction m with
  | zero =>
      change eventsBefore T hn hlc inputs σ (canonTime T hn hlc inputs σ (enum 0)) =
        eventsBefore T hn hlc inputs σ 0
      refine eventsBefore_eq_of_none_between T hn hlc inputs σ (Nat.zero_le _) ?_
      intro t _ hlt
      refine (eventAtTime_eq_none_iff T hn hlc inputs σ t).mpr ?_
      intro e he
      have h0le : enum 0 ≤ e := by
        rw [← enum.apply_symm_apply e]
        exact enum.le_iff_le.mpr (Nat.zero_le _)
      have hct : canonTime T hn hlc inputs σ (enum 0) ≤ canonTime T hn hlc inputs σ e := h0le
      omega
  | succ m ih =>
      set t₀ := canonTime T hn hlc inputs σ (enum m)
      set t₁ := canonTime T hn hlc inputs σ (enum (m + 1))
      have hlt01 : t₀ < t₁ := enum.lt_iff_lt.mpr (Nat.lt_succ_self m)
      have hgap :
          eventsBefore T hn hlc inputs σ t₁ = eventsBefore T hn hlc inputs σ (t₀ + 1) := by
        refine eventsBefore_eq_of_none_between T hn hlc inputs σ hlt01 ?_
        intro t h1 h2
        refine (eventAtTime_eq_none_iff T hn hlc inputs σ t).mpr ?_
        intro e he
        let i := enum.symm e
        have hi_eq : enum i = e := enum.apply_symm_apply e
        have hlt_l : enum m < enum i := by
          change canonTime T hn hlc inputs σ (enum m) < canonTime T hn hlc inputs σ (enum i)
          rw [hi_eq, he]; omega
        have hlt_r : enum i < enum (m + 1) := by
          change canonTime T hn hlc inputs σ (enum i) < canonTime T hn hlc inputs σ (enum (m + 1))
          rw [hi_eq, he]; omega
        have hm_lt : m < i := enum.lt_iff_lt.mp hlt_l
        have hi_lt : i < m + 1 := enum.lt_iff_lt.mp hlt_r
        omega
      have hev : eventAtTime T hn hlc inputs σ t₀ = some (enum m) :=
        (eventAtTime_eq_some_iff T hn hlc inputs σ t₀ (enum m)).mpr rfl
      rw [hgap, eventsBefore, hev, ih, prefixSched_succ]

/-- Replaying the first `m` steps of `virtSchedule` yields the exact legal snapshot
configuration `virtCfgAt (canonTime (eventEnum m))`. -/
theorem virtSchedule_replay_eq {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) (m : Nat) :
    snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
        (prefixSched (virtSchedule T hn hlc inputs σ hinf) m) =
      virtCfgAt T hn hlc inputs σ
        (canonTime T hn hlc inputs σ (eventEnum T hn hlc inputs σ hinf m)) := by
  unfold virtCfgAt schedBefore virtSchedule
  rw [eventsBefore_enum_eq T hn hlc inputs σ hinf m, prefixSched_map]

/-- Every physical decision emitted in any prefix of `σ` occurs in some finite prefix of
the infinite virtual schedule `virtSchedule`, with its virtual owner and value. -/
theorem physical_decision_in_virtSchedule {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ))
    (t : Nat) {d : EmittedDecision (k + 1) V}
    (hd : d ∈ (runCfg T hn inputs σ t).decisions) :
    ∃ (m : Nat) (j : Fin n),
      ⟨j, d.value⟩ ∈
        (snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
          (prefixSched (virtSchedule T hn hlc inputs σ hinf) m)).decisions := by
  letI := completedEventLinearOrder T hn hlc inputs σ
  let enum := eventEnum T hn hlc inputs σ hinf
  rcases physical_decision_in_virtCfgAt T hn hlc inputs σ t hd with ⟨j, hj⟩
  rcases (virtCfgAt_decisions_mem T hn hlc inputs σ t ⟨j, d.value⟩).mp hj with
    ⟨s, h, _, vl, next, wc, hrep, hop⟩
  let e : CompletedEvent T hn inputs σ := ⟨(j, s), h⟩
  let i := enum.symm e
  refine ⟨i + 1, j, ?_⟩
  rw [virtSchedule_replay_eq T hn hlc inputs σ hinf (i + 1)]
  refine (virtCfgAt_decisions_mem T hn hlc inputs σ _ ⟨j, d.value⟩).mpr ?_
  have hlt : canonTime T hn hlc inputs σ e < canonTime T hn hlc inputs σ (enum (i + 1)) := by
    have : e < enum (i + 1) := by
      rw [← enum.apply_symm_apply e]
      exact enum.lt_iff_lt.mpr (Nat.lt_succ_self i)
    exact this
  exact ⟨s, h, hlt, vl, next, wc, hrep, hop⟩

/-- Cofinality of virtual actor `j` in the enumerated infinite schedule is equivalent to
`j` completing every virtual step index `S : Nat`. -/
theorem virtSchedule_cofinal_iff_unbounded {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) (j : Fin n) :
    (∀ M : Nat, ∃ m ≥ M, virtSchedule T hn hlc inputs σ hinf m = j) ↔
    (∀ S : Nat, IsCompleted T hn inputs σ j S) := by
  letI := completedEventLinearOrder T hn hlc inputs σ
  let enum := eventEnum T hn hlc inputs σ hinf
  constructor
  · intro hcof S
    by_contra hnot
    classical
    let idxOf : Nat → Nat := fun s =>
      if h : IsCompleted T hn inputs σ j s then enum.symm ⟨(j, s), h⟩ else 0
    let M := maxUpTo idxOf S + 1
    rcases hcof M with ⟨m, hm, hact⟩
    let s := (enum m).1.2
    have hcomp : IsCompleted T hn inputs σ j s := by
      have := (enum m).2
      rwa [show (enum m).1.1 = j from hact] at this
    have hs_lt : s < S := by
      by_contra hge
      exact hnot (isCompleted_prefix_closed T hn inputs σ hcomp (Nat.le_of_not_lt hge))
    have heq_e : (⟨(j, s), hcomp⟩ : CompletedEvent T hn inputs σ) = enum m := by
      apply CompletedEvent.ext
      exact Prod.ext hact.symm rfl
    have hidx : idxOf s = m := by
      simp only [idxOf, dif_pos hcomp, heq_e, enum.symm_apply_apply]
    have hle : m ≤ maxUpTo idxOf S := by
      rw [← hidx]
      exact le_maxUpTo idxOf hs_lt
    omega
  · intro hall M
    let f : Nat → Nat := fun s => enum.symm ⟨(j, s), hall s⟩
    have hf : ∀ a b, a < b → f a < f b := by
      intro a b hab
      have hct : canonTime T hn hlc inputs σ ⟨(j, a), hall a⟩ <
          canonTime T hn hlc inputs σ ⟨(j, b), hall b⟩ :=
        canonTime_strictMono T hn hlc inputs σ (hall a) (hall b) hab
      exact enum.symm.lt_iff_lt.mpr hct
    refine ⟨f M, strictMono_nat_le hf M, ?_⟩
    unfold virtSchedule
    change (enum (enum.symm ⟨(j, M), hall M⟩)).1.1 = j
    rw [enum.apply_symm_apply]

/-- Equivalent unboundedness form of cofinality: `∀ S, ∃ s ≥ S, IsCompleted ... j s`. -/
theorem virtSchedule_cofinal_iff_exists_ge {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ)) (j : Fin n) :
    (∀ M : Nat, ∃ m ≥ M, virtSchedule T hn hlc inputs σ hinf m = j) ↔
    (∀ S : Nat, ∃ s ≥ S, IsCompleted T hn inputs σ j s) := by
  rw [virtSchedule_cofinal_iff_unbounded T hn hlc inputs σ hinf j]
  constructor
  · intro hall S
    exact ⟨S, Nat.le_refl S, hall S⟩
  · intro hex S
    rcases hex S with ⟨s, hle, hs⟩
    exact isCompleted_prefix_closed T hn inputs σ hs hle

/-- Every virtual decision emitted in the enumerated infinite replay is witnessed by a
completed virtual step `(j, s)` whose local simulator execution at `canonTime` executes
that exact `.decide` operation, and every physical simulator reaching virtual step `(j, s)`
executes that same `.decide` operation (emitting `⟨q, val⟩` if it has not yet decided). -/
theorem virtSchedule_decision_represented {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1))
    (hinf : Infinite (CompletedEvent T hn inputs σ))
    {m : Nat} {j : Fin n} {val : V}
    (hd : ⟨j, val⟩ ∈
      (snapshotRun T (SnapshotConfig.init T (virtInput T hn inputs σ))
        (prefixSched (virtSchedule T hn hlc inputs σ hinf) m)).decisions) :
    ∃ (s : Nat) (h : IsCompleted T hn inputs σ j s) (vl next : Local) (wc : Nat),
      EverVirtReplay T hn inputs σ j s vl wc ∧
      T.op j vl = .decide val next ∧
      (let t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
       let p := σ t₀
       ((runCfg T hn inputs σ t₀).state p).mode = .dispatch ∧
       ((runCfg T hn inputs σ t₀).state p).cursor = j ∧
       ((runCfg T hn inputs σ t₀).state p).vstate j = .running vl s wc ∧
       ((runCfg T hn inputs σ (t₀ + 1)).state p).vstate j = .running next (s + 1) wc ∧
       ((runCfg T hn inputs σ (t₀ + 1)).state p).emittedDecision = true ∧
       (((runCfg T hn inputs σ t₀).state p).emittedDecision = false →
         (runCfg T hn inputs σ (t₀ + 1)).decisions =
           (runCfg T hn inputs σ t₀).decisions ++ [⟨p, val⟩])) ∧
      (∀ (t_q : Nat) (q : Fin (k + 1)) (vl_q : Local) (wc_q : Nat),
        ((runCfg T hn inputs σ t_q).state q).vstate j = .running vl_q s wc_q →
        vl_q = vl ∧ wc_q = wc ∧ T.op j vl_q = .decide val next ∧
        (σ t_q = q →
          ((runCfg T hn inputs σ t_q).state q).mode = .dispatch →
          ((runCfg T hn inputs σ t_q).state q).cursor = j →
          ((runCfg T hn inputs σ (t_q + 1)).state q).vstate j = .running next (s + 1) wc ∧
          ((runCfg T hn inputs σ (t_q + 1)).state q).emittedDecision = true ∧
          (((runCfg T hn inputs σ t_q).state q).emittedDecision = false →
            (runCfg T hn inputs σ (t_q + 1)).decisions =
              (runCfg T hn inputs σ t_q).decisions ++ [⟨q, val⟩]))) := by
  rw [virtSchedule_replay_eq T hn hlc inputs σ hinf m] at hd
  rcases (virtCfgAt_decisions_mem T hn hlc inputs σ _ ⟨j, val⟩).mp hd with
    ⟨s, h, _, vl, next, wc, hrep, hop⟩
  set t₀ := canonTime T hn hlc inputs σ ⟨(j, s), h⟩
  rcases canonTime_spec T hn hlc inputs σ ⟨(j, s), h⟩ with ⟨vl', wc', hmode, hcur, hv, _⟩
  have hr' : VirtReplay T (runCfg T hn inputs σ t₀) j s vl' wc' :=
    virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t₀)
      (σ t₀) j vl' s wc' hv
  obtain ⟨hvl_eq, hwc_eq⟩ := everVirtReplay_unique T hn inputs σ ⟨t₀, hr'⟩ hrep
  subst hvl_eq; subst hwc_eq
  have hdec := simStep_decide_effect T hn hmode hcur hv hop
  rw [← runCfg_succ] at hdec
  refine ⟨s, h, vl', next, wc', hrep, hop,
    ⟨hmode, hcur, hv, hdec.1, hdec.2.2.1, hdec.2.2.2⟩, ?_⟩
  intro t_q q vl_q wc_q hv_q
  have hr_q := virtReplayInvariant_reachable T hn inputs
    (runCfg_reachable T hn inputs σ t_q) q j vl_q s wc_q hv_q
  obtain ⟨hvl_q, hwc_q⟩ := everVirtReplay_unique T hn inputs σ ⟨t_q, hr_q⟩ hrep
  subst hvl_q; subst hwc_q
  refine ⟨rfl, rfl, hop, ?_⟩
  intro hσ hmode_q hcur_q
  have hdec_q := simStep_decide_effect T hn hmode_q hcur_q hv_q hop
  rw [← hσ, ← runCfg_succ] at hdec_q
  simpa only [hσ] using And.intro hdec_q.1 (And.intro hdec_q.2.2.1 hdec_q.2.2.2)

end DistributedAlgorithms.SharedMemory.BGSnapshotReplay
