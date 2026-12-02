import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

namespace DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure

open DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

universe u v w

/-!
# Single-Failure Binary Agreement Impossibility for Atomic Read/Write Registers

Formalization of Nancy Lynch, *Distributed Algorithms* (1996), §12.2.5, pp. 383–387:
- **Lemma 12.7**: From any bivalent, initialized, failure-free finite prefix `π` and any
  chosen process `i`, there is a finite extension `τ` such that `π ++ τ ++ [i]` remains
  bivalent.
- **Theorem 12.8**: No deterministic atomic read/write register algorithm solves binary
  agreement for `n ≥ 2` processes with termination under at most one stopping failure
  (`FFailureTermination 1`).
-/

/-! ## Elementary Helpers -/

private theorem exists_transition {Q : ℕ → Prop} :
    ∀ m : ℕ, Q 0 → ¬ Q m → ∃ k : ℕ, k < m ∧ Q k ∧ ¬ Q (k + 1)
  | 0, h0, hnot => False.elim (hnot h0)
  | m + 1, h0, hnot => by
      by_cases hm : Q m
      · exact ⟨m, Nat.lt_succ_self m, hm, hnot⟩
      · obtain ⟨k, hkm, hqk, hqnext⟩ := exists_transition m h0 hm
        exact ⟨k, Nat.lt_succ_of_lt hkm, hqk, hqnext⟩

private def otherActor {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : { j : Fin n // j ≠ i } :=
  if h0 : i.val = 0 then
    ⟨⟨1, hn⟩, by
      intro heq
      have hval : 1 = i.val := congrArg Fin.val heq
      rw [h0] at hval
      exact Nat.one_ne_zero hval⟩
  else
    ⟨⟨0, Nat.le_of_succ_le hn⟩, by
      intro heq
      exact h0 (congrArg Fin.val heq).symm⟩

/-! ## 1-Stop Agreement Specification and Configuration Helpers -/

/-- Schedule-level binary agreement specification tolerating at most one stopping failure:
agreement and unanimity on all finite prefixes, plus termination for every cofinal actor
whenever all actors except at most one optional `stopped` port are scheduled cofinally. -/
structure OneStopAgreementSpec
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) : Prop where
  agreement :
    ∀ (inputs : Fin n → Bool) (π : List (Fin n)) (b₁ b₂ : Bool),
      P.PrefixDecided inputs π b₁ →
      P.PrefixDecided inputs π b₂ →
      b₁ = b₂
  unanimity :
    ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i : Fin n, inputs i = v) →
      P.PrefixDecided inputs π b →
      b = v
  termination :
    ∀ stopped : Option (Fin n), P.TerminationWith stopped

theorem configAgreeExcept_refl
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    {i : Fin n} (c : Config n Addr Val State) :
    ConfigAgreeExcept i c c :=
  ⟨rfl, fun _ _ => rfl⟩

theorem configAgreeExcept_symm
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    {i : Fin n} {c₁ c₂ : Config n Addr Val State}
    (h : ConfigAgreeExcept i c₁ c₂) :
    ConfigAgreeExcept i c₂ c₁ :=
  ⟨h.1.symm, fun k hk => (h.2 k hk).symm⟩

theorem configAgreeExcept_trans
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    {i : Fin n} {c₁ c₂ c₃ : Config n Addr Val State}
    (h₁₂ : ConfigAgreeExcept i c₁ c₂) (h₂₃ : ConfigAgreeExcept i c₂ c₃) :
    ConfigAgreeExcept i c₁ c₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k hk => (h₁₂.2 k hk).trans (h₂₃.2 k hk)⟩

theorem stepConfig_locals_ne
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (c : Config n Addr Val State)
    {k m : Fin n} (h : m ≠ k) :
    (P.stepConfig c k).locals m = c.locals m := by
  unfold Program.stepConfig
  cases P.stepOp k (c.locals k) <;> simp [Function.update_of_ne h]

/-- If actor `i`'s next operation is a non-write, then executing `i` then `j` and executing
`j` then `i` (for `i ≠ j`) produce configurations that agree everywhere except `i`'s local state. -/
theorem stepConfig_nonWrite_agreeExcept_comm
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (c : Config n Addr Val State)
    {i j : Fin n} (hne : i ≠ j)
    (hnonwrite : (P.stepOp i (c.locals i)).isWrite = false) :
    ConfigAgreeExcept i (P.stepConfig (P.stepConfig c i) j) (P.stepConfig (P.stepConfig c j) i) := by
  have h1 : ConfigAgreeExcept i c (P.stepConfig c i) :=
    P.stepConfig_nonWrite_agreeExcept c i hnonwrite
  have h2 : ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c i) j) :=
    P.stepConfig_agreeExcept hne.symm h1
  have hloc : (P.stepConfig c j).locals i = c.locals i :=
    stepConfig_locals_ne P c hne
  have h3 : ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c j) i) :=
    P.stepConfig_nonWrite_agreeExcept (P.stepConfig c j) i (by rw [hloc]; exact hnonwrite)
  exact configAgreeExcept_trans (configAgreeExcept_symm h2) h3

theorem not_prefixDecided_append_nonDecide
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool) (π : List (Fin n)) (k : Fin n)
    (hnodec : ∀ b : Bool, ¬ P.PrefixDecided inputs π b)
    (hnd : (P.stepOp k ((P.runConfig (P.initConfig inputs) π).locals k)).decision? = none) :
    ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [k]) b := by
  intro b hdec
  rcases hdec with ⟨e, he, hval⟩
  rw [P.runEvents_append] at he
  rcases List.mem_append.mp he with hleft | hright
  · exact hnodec b ⟨e, hleft, hval⟩
  · rw [P.runEvents_singleton, List.mem_singleton] at hright
    subst hright
    have hsd : P.stepDecision (P.runConfig (P.initConfig inputs) π) k = some b := hval
    rw [P.stepDecision_eq_op_decision, hnd] at hsd
    cases hsd

theorem valent_of_prefixDecided
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π : List (Fin n)} {v : Bool}
    (hdec : P.PrefixDecided inputs π v) :
    P.Valent inputs π v := by
  constructor
  · refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact hdec
  · rintro b ⟨τ, hb⟩
    have hv : P.PrefixDecided inputs (π ++ τ) v :=
      P.prefixDecided_append_right inputs π τ v hdec
    exact spec.agreement inputs (π ++ τ) b v hb hv

theorem not_prefixDecided_of_bivalent
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π) (b : Bool) :
    ¬ P.PrefixDecided inputs π b := by
  intro hdec
  have hval : P.Valent inputs π b := valent_of_prefixDecided spec hdec
  have hf : false = b := hval.2 false hbiv.1
  have ht : true = b := hval.2 true hbiv.2
  rw [← hf] at ht
  cases ht

theorem valent_append
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 0 < n) (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π τ : List (Fin n)} {v : Bool}
    (hval : P.Valent inputs π v) :
    P.Valent inputs (π ++ τ) v := by
  have huniq : ∀ b : Bool, P.CanDecide inputs (π ++ τ) b → b = v := by
    rintro b ⟨ρ, hρ⟩
    exact hval.2 b ⟨τ ++ ρ, by rwa [← List.append_assoc]⟩
  obtain ⟨b, hb⟩ := P.exists_canDecide hn (spec.termination none) inputs (π ++ τ)
  have hbv : b = v := huniq b hb
  subst hbv
  exact ⟨hb, huniq⟩

/-! ## Omit-One Distinguishing Lemma and Lynch Lemma 12.7 -/

/-- Omit-one distinguishing lemma: if two prefixes reach configurations agreeing on the heap
and on every actor other than `i`, have opposite valences, and the first prefix contains no
decision event, then running the cycle of all actors `≠ i` yields a contradiction. -/
theorem contra_of_agreeExcept_noDec
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π₁ π₂ : List (Fin n)} {i : Fin n}
    {v₁ v₂ : Bool} (hv : v₁ ≠ v₂)
    (h1 : P.Valent inputs π₁ v₁)
    (h2 : P.Valent inputs π₂ v₂)
    (hagree : ConfigAgreeExcept i
      (P.runConfig (P.initConfig inputs) π₁)
      (P.runConfig (P.initConfig inputs) π₂))
    (hnodec₁ : ∀ b : Bool, ¬ P.PrefixDecided inputs π₁ b) :
    False := by
  obtain ⟨j, hji⟩ := otherActor hn i
  let actors := (List.finRange n).filter (· ≠ i)
  have hmem : ∀ r : Fin n, r ∈ actors ↔ r ≠ i := by
    intro r
    simp [actors]
  have hlen : 0 < actors.length := List.length_pos_of_mem ((hmem j).2 hji)
  let cycle := Schedule.cycle actors hlen
  have hfair : ∀ r : Fin n, some r ≠ some i → Cofinal (Schedule.prepend π₁ cycle) r := by
    intro r hr
    apply cofinal_prepend π₁
    apply Schedule.cycle_cofinal hlen
    exact (hmem r).2 (fun h => hr (congrArg some h))
  obtain ⟨t, b, hdec_of⟩ :=
    spec.termination (some i) inputs (Schedule.prepend π₁ cycle) hfair j (hfair j (by simpa using hji))
  obtain ⟨m, hdec₁⟩ := P.exists_suffix_decision inputs π₁ cycle hnodec₁ hdec_of
  let suffix := Schedule.take cycle (m + 1)
  have hne_suffix : ∀ r ∈ suffix, r ≠ i := by
    intro r hr
    obtain ⟨s, rfl⟩ := Schedule.take_mem hr
    exact (hmem _).1 (Schedule.cycle_mem actors hlen s)
  have hdec₂ : P.DecidedInList (P.runConfig (P.initConfig inputs) π₂) suffix b := by
    rcases hdec₁ with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← P.runEvents_agreeExcept hagree hne_suffix]
    exact he
  have hpref₁ : P.PrefixDecided inputs (π₁ ++ suffix) b :=
    P.prefixDecided_of_suffix inputs π₁ suffix b hdec₁
  have hpref₂ : P.PrefixDecided inputs (π₂ ++ suffix) b :=
    P.prefixDecided_of_suffix inputs π₂ suffix b hdec₂
  have hb₁ : b = v₁ := h1.2 b ⟨suffix, hpref₁⟩
  have hb₂ : b = v₂ := h2.2 b ⟨suffix, hpref₂⟩
  exact hv (hb₁.symm.trans hb₂)

/-- **Lemma 12.7** (Lynch 1996, pp. 383–386): from any bivalent, initialized, failure-free
finite prefix `π` and any process `i`, there exists a finite extension `τ` such that
`π ++ τ ++ [i]` remains bivalent. -/
theorem lemma_12_7
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π) (i : Fin n) :
    ∃ τ : List (Fin n), P.Bivalent inputs (π ++ τ ++ [i]) := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  by_contra hno
  have huniv : ∀ τ : List (Fin n), P.Univalent inputs (π ++ τ ++ [i]) := by
    intro τ
    rcases lemma_12_2 hn0 (spec.termination none) inputs (π ++ τ ++ [i]) with h | hb
    · exact h
    · exact False.elim (hno ⟨τ, hb⟩)
  obtain ⟨v₀, hv₀⟩ := huniv []
  have h_base : P.Valent inputs (π ++ [i]) v₀ := by
    simpa using hv₀
  have hcan_opp : P.CanDecide inputs π (!v₀) := by
    cases v₀ with
    | false => exact hbiv.2
    | true => exact hbiv.1
  obtain ⟨ρ, hρ⟩ := hcan_opp
  have h_end_opp : P.Valent inputs (π ++ ρ ++ [i]) (!v₀) := by
    apply valent_of_prefixDecided spec
    exact P.prefixDecided_append_right inputs (π ++ ρ) [i] (!v₀) hρ
  have h_not_end : ¬ P.Valent inputs (π ++ ρ.take ρ.length ++ [i]) v₀ := by
    rw [List.take_length]
    intro hv
    have hcontra : v₀ = !v₀ := h_end_opp.2 v₀ hv.1
    cases v₀ <;> cases hcontra
  have h_start : P.Valent inputs (π ++ ρ.take 0 ++ [i]) v₀ := by
    simpa using h_base
  obtain ⟨k, hk, hqk, hqnext⟩ :=
    exists_transition (Q := fun m => P.Valent inputs (π ++ ρ.take m ++ [i]) v₀)
      ρ.length h_start h_not_end
  let π' : List (Fin n) := π ++ ρ.take k
  let j : Fin n := ρ[k]'hk
  have h_i : P.Valent inputs (π' ++ [i]) v₀ := hqk
  have htake_eq : π ++ ρ.take (k + 1) = π' ++ [j] := by
    rw [List.take_succ_eq_append_getElem hk, ← List.append_assoc]
  have h_ji : P.Valent inputs (π' ++ [j] ++ [i]) (!v₀) := by
    obtain ⟨w, hw⟩ := huniv (ρ.take (k + 1))
    have hne : w ≠ v₀ := by
      intro heq
      subst heq
      exact hqnext hw
    have hw_eq : w = !v₀ := by
      cases w <;> cases v₀ <;> first | rfl | exact False.elim (hne rfl)
    subst hw_eq
    rwa [htake_eq] at hw
  have hv_ne : v₀ ≠ !v₀ := by
    cases v₀ <;> simp
  -- Case 1: intervening step is by `i` itself (contradicted by monotonicity of valence).
  by_cases hji : i = j
  · rw [← hji] at h_ji
    have hcan : P.CanDecide inputs (π' ++ [i]) (!v₀) := by
      rcases h_ji.1 with ⟨τ, hτ⟩
      exact ⟨[i] ++ τ, by rwa [← List.append_assoc]⟩
    exact hv_ne (h_i.2 (!v₀) hcan).symm
  -- Case 2: `i ≠ j`.
  -- The common prefix `π'` cannot contain a decision since it extends to opposite valences.
  have hnodec_π' : ∀ b : Bool, ¬ P.PrefixDecided inputs π' b := by
    intro b hdec
    have h1 : b = v₀ := h_i.2 b ⟨[], by
      rw [List.append_nil]
      exact P.prefixDecided_append_right inputs π' [i] b hdec⟩
    have h2 : b = !v₀ := h_ji.2 b ⟨[], by
      rw [List.append_nil, List.append_assoc]
      exact P.prefixDecided_append_right inputs π' ([j] ++ [i]) b hdec⟩
    exact hv_ne (h1.symm.trans h2)
  let c : Config n Addr Val State := P.runConfig (P.initConfig inputs) π'
  have h_ij : P.Valent inputs (π' ++ [i] ++ [j]) v₀ :=
    valent_append hn0 spec h_i
  have hci_eq : P.runConfig (P.initConfig inputs) (π' ++ [i]) = P.stepConfig c i := by
    rw [P.runConfig_append]; rfl
  have hcj_eq : P.runConfig (P.initConfig inputs) (π' ++ [j]) = P.stepConfig c j := by
    rw [P.runConfig_append]; rfl
  have hcij_eq : P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]) =
      P.stepConfig (P.stepConfig c i) j := by
    rw [P.runConfig_append, hci_eq]; rfl
  have hcji_eq : P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]) =
      P.stepConfig (P.stepConfig c j) i := by
    rw [P.runConfig_append, hcj_eq]; rfl
  -- Neither `i` nor `j` can immediately decide from `c`, since decision steps are local and
  -- would emit the same decision value in both opposite-valent extensions.
  have hnd_i : (P.stepOp i (c.locals i)).decision? = none := by
    cases hopi : P.stepOp i (c.locals i) with
    | read _ _ => rfl
    | write _ _ _ => rfl
    | noop _ => rfl
    | decide b next =>
        have hdec_i : P.PrefixDecided inputs (π' ++ [i]) b := by
          apply P.prefixDecided_of_suffix inputs π' [i] b
          refine ⟨P.stepEvent c i,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision c i = some b
          rw [P.stepDecision_eq_op_decision, hopi]
          rfl
        have hdec_ji : P.PrefixDecided inputs (π' ++ [j] ++ [i]) b := by
          apply P.prefixDecided_of_suffix inputs (π' ++ [j]) [i] b
          rw [hcj_eq]
          refine ⟨P.stepEvent (P.stepConfig c j) i,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision (P.stepConfig c j) i = some b
          rw [P.stepDecision_eq_op_decision, stepConfig_locals_ne P c hji, hopi]
          rfl
        have hb1 : b = v₀ := h_i.2 b ⟨[], by rwa [List.append_nil]⟩
        have hb2 : b = !v₀ := h_ji.2 b ⟨[], by rwa [List.append_nil]⟩
        exact False.elim (hv_ne (hb1.symm.trans hb2))
  have hnd_j : (P.stepOp j (c.locals j)).decision? = none := by
    cases hopj : P.stepOp j (c.locals j) with
    | read _ _ => rfl
    | write _ _ _ => rfl
    | noop _ => rfl
    | decide b next =>
        have hdec_j : P.PrefixDecided inputs (π' ++ [j]) b := by
          apply P.prefixDecided_of_suffix inputs π' [j] b
          refine ⟨P.stepEvent c j,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision c j = some b
          rw [P.stepDecision_eq_op_decision, hopj]
          rfl
        have hdec_ji : P.PrefixDecided inputs (π' ++ [j] ++ [i]) b :=
          P.prefixDecided_append_right inputs (π' ++ [j]) [i] b hdec_j
        have hdec_ij : P.PrefixDecided inputs (π' ++ [i] ++ [j]) b := by
          apply P.prefixDecided_of_suffix inputs (π' ++ [i]) [j] b
          rw [hci_eq]
          refine ⟨P.stepEvent (P.stepConfig c i) j,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision (P.stepConfig c i) j = some b
          rw [P.stepDecision_eq_op_decision, stepConfig_locals_ne P c (Ne.symm hji), hopj]
          rfl
        have hb1 : b = v₀ := h_ij.2 b ⟨[], by rwa [List.append_nil]⟩
        have hb2 : b = !v₀ := h_ji.2 b ⟨[], by rwa [List.append_nil]⟩
        exact False.elim (hv_ne (hb1.symm.trans hb2))
  have hnodec_i : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [i]) b :=
    not_prefixDecided_append_nonDecide P inputs π' i hnodec_π' hnd_i
  have hnodec_j : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [j]) b :=
    not_prefixDecided_append_nonDecide P inputs π' j hnodec_π' hnd_j
  have hnodec_ij : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [i] ++ [j]) b :=
    not_prefixDecided_append_nonDecide P inputs (π' ++ [i]) j hnodec_i (by
      rw [hci_eq, stepConfig_locals_ne P c (Ne.symm hji)]
      exact hnd_j)
  have hnodec_ji : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [j] ++ [i]) b :=
    not_prefixDecided_append_nonDecide P inputs (π' ++ [j]) i hnodec_j (by
      rw [hcj_eq, stepConfig_locals_ne P c hji]
      exact hnd_i)
  -- Case analysis on `op_i` and `op_j`: non-write (read/noop), distinct writes, or overwrite.
  cases hopi : P.stepOp i (c.locals i) with
  | read _ _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij
  | noop _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij
  | decide _ _ =>
      rw [hopi] at hnd_i
      cases hnd_i
  | write aᵢ vᵢ nextᵢ =>
      cases hopj : P.stepOp j (c.locals j) with
      | read _ _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_agreeExcept_noDec hn spec hv_ne.symm h_ji h_ij hagree hnodec_ji
      | noop _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_agreeExcept_noDec hn spec hv_ne.symm h_ji h_ij hagree hnodec_ji
      | decide _ _ =>
          rw [hopj] at hnd_j
          cases hnd_j
      | write aⱼ vⱼ nextⱼ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            have hagree : ConfigAgreeExcept j
                (P.runConfig (P.initConfig inputs) (π' ++ [i]))
                (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
              rw [hci_eq, hcji_eq]
              exact P.stepConfig_write_overwrite c (Ne.symm hji) hopj hopi
            exact contra_of_agreeExcept_noDec hn spec hv_ne h_i h_ji hagree hnodec_i
          · have hcomm : P.stepConfig (P.stepConfig c i) j = P.stepConfig (P.stepConfig c j) i :=
              P.stepConfig_write_comm c hji ha hopi hopj
            have hagree : ConfigAgreeExcept i
                (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
                (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
              rw [hcij_eq, hcji_eq, hcomm]
              exact configAgreeExcept_refl _
            exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij

/-! ## Round-Robin Bivalent Chain and Core Theorem 12.8 -/

private def roundRobin {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k hn⟩

private noncomputable def bivalentChain
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) :
    ℕ → { π : List (Fin n) // P.Bivalent inputs π }
  | 0 => ⟨[], hinit⟩
  | k + 1 =>
      let prev := bivalentChain hn spec inputs hinit k
      let req := roundRobin (Nat.le_of_succ_le hn) k
      let h := lemma_12_7 hn spec prev.2 req
      ⟨prev.1 ++ Classical.choose h ++ [req], Classical.choose_spec h⟩

private theorem bivalentChain_succ
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) (k : ℕ) :
    ∃ τ : List (Fin n),
      (bivalentChain hn spec inputs hinit (k + 1)).1 =
        (bivalentChain hn spec inputs hinit k).1 ++ τ ++ [roundRobin (Nat.le_of_succ_le hn) k] :=
  ⟨Classical.choose (lemma_12_7 hn spec (bivalentChain hn spec inputs hinit k).2
    (roundRobin (Nat.le_of_succ_le hn) k)), rfl⟩

private theorem bivalentChain_length_lt_succ
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) (k : ℕ) :
    (bivalentChain hn spec inputs hinit k).1.length <
      (bivalentChain hn spec inputs hinit (k + 1)).1.length := by
  obtain ⟨τ, hτ⟩ := bivalentChain_succ hn spec inputs hinit k
  rw [hτ, List.length_append, List.length_append]
  simp only [List.length_singleton]
  omega

private theorem bivalentChain_length_mono
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs [])
    {k m : ℕ} (hkm : k ≤ m) :
    (bivalentChain hn spec inputs hinit k).1.length ≤
      (bivalentChain hn spec inputs hinit m).1.length := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      exact Nat.le_refl _
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h
        exact Nat.le_refl _
      · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm h)
        exact Nat.le_trans (ih hle)
          (Nat.le_of_lt (bivalentChain_length_lt_succ hn spec inputs hinit m))

private theorem le_bivalentChain_length
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) (k : ℕ) :
    k ≤ (bivalentChain hn spec inputs hinit k).1.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hlt := bivalentChain_length_lt_succ hn spec inputs hinit k
      omega

private theorem bivalentChain_getElem_succ
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs [])
    (k t : ℕ)
    (ht : t < (bivalentChain hn spec inputs hinit k).1.length)
    (ht' : t < (bivalentChain hn spec inputs hinit (k + 1)).1.length) :
    (bivalentChain hn spec inputs hinit (k + 1)).1[t]'ht' =
      (bivalentChain hn spec inputs hinit k).1[t]'ht := by
  obtain ⟨τ, hτ⟩ := bivalentChain_succ hn spec inputs hinit k
  have h1 : (bivalentChain hn spec inputs hinit (k + 1)).1 =
      (bivalentChain hn spec inputs hinit k).1 ++
        (τ ++ [roundRobin (Nat.le_of_succ_le hn) k]) := by
    rw [hτ, List.append_assoc]
  exact (List.getElem_of_eq h1 ht').trans (List.getElem_append_left ht)

private theorem bivalentChain_getElem_le
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs [])
    {k m t : ℕ} (hkm : k ≤ m)
    (ht : t < (bivalentChain hn spec inputs hinit k).1.length)
    (ht' : t < (bivalentChain hn spec inputs hinit m).1.length) :
    (bivalentChain hn spec inputs hinit m).1[t]'ht' =
      (bivalentChain hn spec inputs hinit k).1[t]'ht := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      rfl
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h
        rfl
      · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm h)
        have htm : t < (bivalentChain hn spec inputs hinit m).1.length :=
          Nat.lt_of_lt_of_le ht (bivalentChain_length_mono hn spec inputs hinit hle)
        exact (bivalentChain_getElem_succ hn spec inputs hinit m t htm ht').trans (ih hle htm)

/-- **Core Theorem 12.8** (Lynch 1996, pp. 386–387): for any `n ≥ 2` and any deterministic
atomic read/write register program `P`, `P` cannot satisfy binary agreement with termination
under at most one stopping failure. -/
theorem core_theorem_12_8
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (hn : 2 ≤ n)
    (P : Program n Addr Val State) :
    ¬ OneStopAgreementSpec P := by
  intro spec
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  obtain ⟨inputs, hinit⟩ := lemma_12_3 hn spec.unanimity spec.termination
  let σ : Schedule n := fun t =>
    (bivalentChain hn spec inputs hinit (t + 1)).1[t]'(
      Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
        (le_bivalentChain_length hn spec inputs hinit (t + 1)))
  have hσ_get : ∀ (k t : ℕ) (ht : t < (bivalentChain hn spec inputs hinit k).1.length),
      σ t = (bivalentChain hn spec inputs hinit k).1[t]'ht := by
    intro k t ht
    have ht1 : t < (bivalentChain hn spec inputs hinit (t + 1)).1.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
        (le_bivalentChain_length hn spec inputs hinit (t + 1))
    rcases Nat.le_total (t + 1) k with hle | hle
    · exact (bivalentChain_getElem_le hn spec inputs hinit hle ht1 ht).symm
    · exact bivalentChain_getElem_le hn spec inputs hinit hle ht ht1
  have hσ_take_le : ∀ (k r : ℕ) (hr : r ≤ (bivalentChain hn spec inputs hinit k).1.length),
      Schedule.take σ r = (bivalentChain hn spec inputs hinit k).1.take r := by
    intro k r
    induction r with
    | zero =>
        intro _
        rfl
    | succ r ih =>
        intro hr
        have hlt : r < (bivalentChain hn spec inputs hinit k).1.length := hr
        change Schedule.take σ r ++ [σ r] =
          (bivalentChain hn spec inputs hinit k).1.take (r + 1)
        rw [ih (Nat.le_of_succ_le hr), hσ_get k r hlt]
        exact (List.take_succ_eq_append_getElem hlt).symm
  have hσ_take : ∀ k : ℕ,
      Schedule.take σ (bivalentChain hn spec inputs hinit k).1.length =
        (bivalentChain hn spec inputs hinit k).1 := by
    intro k
    rw [hσ_take_le k _ (Nat.le_refl _), List.take_length]
  have hfair : ∀ j : Fin n, Cofinal σ j := by
    intro j m
    let k : ℕ := j.val + m * n
    obtain ⟨τ, hτ⟩ := bivalentChain_succ hn spec inputs hinit k
    let t : ℕ := ((bivalentChain hn spec inputs hinit k).1 ++ τ).length
    have hreq : roundRobin hn0 k = j := by
      apply Fin.ext
      change (j.val + m * n) % n = j.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have ht_ge : t ≥ m := by
      have hmk : m ≤ k := by
        have hmul : m ≤ m * n := Nat.le_mul_of_pos_right m hn0
        omega
      have hklen : k ≤ (bivalentChain hn spec inputs hinit k).1.length :=
        le_bivalentChain_length hn spec inputs hinit k
      have hlen_le : (bivalentChain hn spec inputs hinit k).1.length ≤ t := by
        change (bivalentChain hn spec inputs hinit k).1.length ≤
          ((bivalentChain hn spec inputs hinit k).1 ++ τ).length
        rw [List.length_append]
        exact Nat.le_add_right _ _
      exact Nat.le_trans (Nat.le_trans hmk hklen) hlen_le
    have ht_lt : t < (bivalentChain hn spec inputs hinit (k + 1)).1.length := by
      rw [hτ, List.length_append]
      simp only [List.length_singleton]
      exact Nat.lt_succ_self t
    refine ⟨t, ht_ge, ?_⟩
    rw [hσ_get (k + 1) t ht_lt]
    have ht_lt' :
        t < (((bivalentChain hn spec inputs hinit k).1 ++ τ) ++ [roundRobin hn0 k]).length := by
      rw [← hτ]
      exact ht_lt
    rw [List.getElem_of_eq hτ ht_lt, List.getElem_concat_length rfl ht_lt', hreq]
  let i₀ : Fin n := ⟨0, hn0⟩
  obtain ⟨t, b, hdec_of⟩ :=
    spec.termination none inputs σ (fun j _ => hfair j) i₀ (hfair i₀)
  have hdec_val : (P.execEvent inputs σ t).decisionVal? = some b :=
    Event.decisionVal?_of_decisionOf? hdec_of
  have ht_lt : t < (bivalentChain hn spec inputs hinit (t + 1)).1.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      (le_bivalentChain_length hn spec inputs hinit (t + 1))
  have hmem : P.execEvent inputs σ t ∈
      P.runEvents (P.initConfig inputs)
        (Schedule.take σ (bivalentChain hn spec inputs hinit (t + 1)).1.length) :=
    P.execEvent_mem_runEvents_take inputs σ ht_lt
  rw [hσ_take (t + 1)] at hmem
  exact not_prefixDecided_of_bivalent spec (bivalentChain hn spec inputs hinit (t + 1)).2 b
    ⟨P.execEvent inputs σ t, hmem, hdec_val⟩

/-! ## Connection to the §12.1 Stopping Agreement Trace Contract -/

open IOA

/-- A solution satisfies §12.1 safety on ordinary traces and 1-failure termination
(`FFailureTermination 1`) on fair traces, for users who submit at most one input per port. -/
def SolvesOneStopAgreement {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (P : Program n Addr Val Local) : Prop :=
  (∀ w, IsTrace P.stoppingMachine.system w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.TraceSafety w) ∧
  (∀ w, IsFairTrace P.stoppingMachine.tasks w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.FFailureTermination 1 w)

private theorem prefix_to_schedule {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (P : Program n Addr Val Local)
    (u : Fin n → Bool) (π : List (Fin n)) (i : Fin n) (b : Bool)
    (h : P.PrefixDecided u π b) :
    ∃ r, P.execDecision u (Schedule.prepend π (Schedule.const i)) r = some b := by
  let σ := Schedule.prepend π (Schedule.const i)
  obtain ⟨e, hm, he⟩ := h
  have hs : e ∈ P.runEvents (P.initConfig u) (Schedule.take σ π.length) := by
    rwa [Schedule.take_prepend_length]
  obtain ⟨k, _, rfl⟩ := (P.mem_runEvents_take_iff u σ e π.length).1 hs
  exact ⟨k, he⟩

/-- The trace-level 1-failure agreement contract implies the schedule-level
`OneStopAgreementSpec` via `StoppingSchedule.Machine.schedule_contract_one_stop`. -/
theorem oneStopAgreementSpec_of_solvesOneStopAgreement
    {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (P : Program n Addr Val Local) (hn : 0 < n) (h : SolvesOneStopAgreement P) :
    OneStopAgreementSpec P := by
  have contract (u : Fin n → Bool) (σ : Schedule n) :=
    P.stoppingMachine.schedule_contract_one_stop h.1 h.2 u σ
  let i₀ : Fin n := ⟨0, hn⟩
  constructor
  · intro u π b₁ b₂ h₁ h₂
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule P u π i₀ b₁ h₁
    obtain ⟨q, hq⟩ := prefix_to_schedule P u π i₀ b₂ h₂
    apply (contract u σ).1 (r := r) (q := q)
    · rw [P.stoppingMachine_config]
      exact hr
    · rw [P.stoppingMachine_config]
      exact hq
  · intro u b π v hu hv
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule P u π i₀ v hv
    apply (contract u σ).2.1 (r := r) hu
    rw [P.stoppingMachine_config]
    exact hr
  · intro stopped u σ hσ i hi
    obtain ⟨r, he, v, hv⟩ := (contract u σ).2.2 stopped hσ i hi
    rw [P.stoppingMachine_config] at hv
    refine ⟨r, v, (Event.decisionOf?_eq_some_iff ..).2 ?_⟩
    have hd : (P.execEvent u σ r).decisionVal? = some v := by
      change P.stepDecision (P.execConfig u σ r) (σ r) = some v
      rwa [he]
    obtain ⟨j, hj⟩ := (Event.decisionVal?_eq_some_iff ..).1 hd
    have ha := P.execEvent_actor u σ r
    rw [hj, he] at ha
    exact ha ▸ hj

/-- **Theorem 12.8** (Lynch 1996, pp. 386–387), expressed using the §12.1 trace contract.
For any population of at least two, binary agreement with termination under at most one
stopping failure (`FFailureTermination 1`) has no atomic read/write implementation in the
deterministic, total-step normal form of §12.2.1. -/
theorem theorem_12_8 {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (hn : 2 ≤ n) :
    ¬ ∃ P : Program n Addr Val Local, SolvesOneStopAgreement P := by
  rintro ⟨P, hP⟩
  exact core_theorem_12_8 hn P
    (oneStopAgreementSpec_of_solvesOneStopAgreement P (by omega) hP)

end DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure
