import DistributedAlgorithms.MutualExclusion.BufferMainME.Effects

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

/-!
# BufferMainME Phase Invariant and Unique Token Carrier (Lynch §10.9.2, Theorem 10.42)

This module defines the control-mode predicates, token presence, unique token
carrier invariants (`RestorerUnique`, `RestorerCell`, bundled as `TokenCarrierInv`),
region alignment (`RegionAligned`), and the four-mode global ownership invariant
(`PhaseInv`), and proves their step preservation from `step_effect`, `rmw_effect`,
and the non-actor frame lemmas (`step_pc_ne`, `step_main_ne`, `step_region_ne`).

Note on `PhaseInv.idle`:
The two cohort-emptiness premises `(∀ p, pcAt s p ≠ .buf)` and
`(∀ p, pcAt s p ≠ .main)` from the earlier draft are omitted from `PhaseInv.idle`.
Those premises are not needed to maintain `PhaseInv`, `TokenCarrierInv`, or mutual
exclusion, and establishing them at `supCheckIdle` depends on global count
conservation (`buf`/`main` counting). Keeping `PhaseInv` self-contained decouples
phase/carrier safety from count conservation so downstream count conservation can
assume `PhaseInv` and derive idle cohort emptiness as a corollary.
-/

/-! ### Control-Mode Predicates and Token Model -/

def PC.isSup : PC → Bool
  | .emitCrit | .inCrit | .supCheck | .supDrain
  | .supWaitAckMain | .supWaitAckCrit | .supSend | .supWaitAckXfer => true
  | _ => false

def PC.isRecv : PC → Bool
  | .recvState => true
  | _ => false

def PC.isRestore : PC → Bool
  | .restore _ => true
  | _ => false

def PC.isPostEnterTry : PC → Bool
  | .restore _ | .buf | .main | .recvState | .emitCrit => true
  | _ => false

def cellCount {n : Nat} {U : Collection (signature n)} (s : Config U) : Nat :=
  match cellAt s with
  | .count c => c.val
  | _ => 0

def hasToken {n : Nat} {U : Collection (signature n)} (s : Config U) (m : Msg) : Prop :=
  cellAt s = .msg m ∨ ∃ i : Fin n, pcAt s i = .restore m

noncomputable def tokenInd {n : Nat} {U : Collection (signature n)}
    (s : Config U) (m : Msg) : Nat :=
  @ite _ (hasToken s m) (Classical.propDecidable _) 1 0

/-- Exact token discipline for the `soloSup` mode. -/
def SoloSupToken {n : Nat} {U : Collection (signature n)}
    (s : Config U) (sup : Fin n) : Prop :=
  match pcAt s sup with
  | .emitCrit | .inCrit | .supCheck => ∀ m, ¬ hasToken s m
  | .supDrain => mainAt s sup ≥ 1 ∧ ∀ m, ¬ hasToken s m
  | .supWaitAckMain =>
      ∃ m, (m = .enterMain ∨ m = .ackMain) ∧ ∀ m', hasToken s m' ↔ m' = m
  | .supWaitAckCrit => ∀ m', hasToken s m' ↔ m' = .enterCrit
  | _ => False

/-- Exact token discipline for the `handoffPair` mode. -/
def HandoffToken {n : Nat} {U : Collection (signature n)}
    (s : Config U) (sup : Fin n) : Prop :=
  match pcAt s sup with
  | .supWaitAckCrit => ∀ m', hasToken s m' ↔ m' = .ackCrit
  | .supSend => ∀ m', ¬ hasToken s m'
  | .supWaitAckXfer =>
      ∃ m, (m = .incMain ∨ m = .incBuf ∨ m = .ackXfer) ∧ ∀ m', hasToken s m' ↔ m' = m
  | _ => False

/-- Four mutually exclusive global ownership and handoff phases.
Cohort-emptiness (`≠ .buf`, `≠ .main`) at `idle` is intentionally omitted here
so phase preservation is self-contained without global count conservation. -/
inductive PhaseInv {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop where
  | idle :
      cellAt s = .idle →
      (∀ p, (pcAt s p).isSup = false) →
      (∀ p, pcAt s p ≠ .recvState) →
      (∀ p, (pcAt s p).isRestore = false) →
      PhaseInv s
  | soloSup (sup : Fin n) :
      (pcAt s sup).isSup = true →
      (∀ p, (pcAt s p).isSup = true → p = sup) →
      (∀ p, pcAt s p ≠ .recvState) →
      cellAt s ≠ .idle →
      SoloSupToken s sup →
      PhaseInv s
  | handoffPair (sup recv : Fin n) :
      sup ≠ recv →
      (pcAt s sup).isSup = true →
      (∀ p, (pcAt s p).isSup = true → p = sup) →
      pcAt s recv = .recvState →
      (∀ p, pcAt s p = .recvState → p = recv) →
      cellAt s ≠ .idle →
      HandoffToken s sup →
      PhaseInv s
  | soloRecv (recv : Fin n) :
      (∀ p, (pcAt s p).isSup = false) →
      pcAt s recv = .recvState →
      (∀ p, pcAt s p = .recvState → p = recv) →
      cellAt s ≠ .idle →
      (∀ m', hasToken s m' ↔ m' = .handoffDone) →
      PhaseInv s

/-- At most one process holds a captured token in a `restore` mode. -/
def RestorerUnique {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop :=
  ∀ p q : Fin n, ∀ m₁ m₂ : Msg,
    pcAt s p = .restore m₁ → pcAt s q = .restore m₂ → p = q

/-- A `restore` process never coexists with a message in the shared cell. -/
def RestorerCell {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop :=
  ∀ p : Fin n, ∀ m m' : Msg,
    pcAt s p = .restore m → cellAt s ≠ .msg m'

/-- Bundled unique token carrier invariant. -/
structure TokenCarrierInv {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop where
  restorerUnique : RestorerUnique s
  restorerCell   : RestorerCell s

/-- Every process's user-interface region agrees with its control mode. -/
def RegionAligned {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop :=
  ∀ p : Fin n, regionAt U s p = (pcAt s p).region

/-- Combined inductive invariant maintained by this module. -/
structure PhaseBundle {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop where
  region  : RegionAligned s
  phase   : PhaseInv s
  carrier : TokenCarrierInv s

/-! ### Basic PC, Cell, and TokenCarrierInv Adapters -/

theorem tokenCarrierInv_iff {n : Nat} {U : Collection (signature n)} (s : Config U) :
    TokenCarrierInv s ↔ RestorerUnique s ∧ RestorerCell s :=
  ⟨fun h => ⟨h.restorerUnique, h.restorerCell⟩, fun h => ⟨h.1, h.2⟩⟩

theorem pc_ne_restore_of_isRestore_false {pc : PC} (h : pc.isRestore = false) :
    ∀ m : Msg, pc ≠ .restore m := by
  intro m hm
  rw [hm] at h
  cases h

theorem isRestore_false_of_ne_restore {pc : PC} (h : ∀ m : Msg, pc ≠ .restore m) :
    pc.isRestore = false := by
  cases pc with
  | restore m => exact False.elim (h m rfl)
  | _ => rfl

theorem pc_ne_restore_of_eq {n : Nat} {U : Collection (signature n)}
    {s : Config U} {i : Fin n} {pc : PC}
    (hpc : pcAt s i = pc) (h : pc.isRestore = false) :
    ∀ m : Msg, pcAt s i ≠ .restore m := by
  rw [hpc]
  exact pc_ne_restore_of_isRestore_false h

theorem pc_ne_recvState_of_isSup {pc : PC} (h : pc.isSup = true) :
    pc ≠ .recvState := by
  intro hm
  rw [hm] at h
  cases h

theorem pc_ne_restore_of_isSup {pc : PC} (h : pc.isSup = true) :
    ∀ m : Msg, pc ≠ .restore m := by
  intro m hm
  rw [hm] at h
  cases h

theorem cell_ne_msg_of_count {n : Nat} {U : Collection (signature n)}
    {s : Config U} {c : Fin (n + 1)} (h : cellAt s = .count c) :
    ∀ m : Msg, cellAt s ≠ .msg m := by
  intro m hm
  rw [h] at hm
  cases hm

theorem cell_ne_msg_of_idle {n : Nat} {U : Collection (signature n)}
    {s : Config U} (h : cellAt s = .idle) :
    ∀ m : Msg, cellAt s ≠ .msg m := by
  intro m hm
  rw [h] at hm
  cases hm

theorem cell_ne_idle_of_count {n : Nat} {U : Collection (signature n)}
    {s : Config U} {c : Fin (n + 1)} (h : cellAt s = .count c) :
    cellAt s ≠ .idle := by
  intro hi
  rw [h] at hi
  cases hi

theorem cell_ne_idle_of_msg {n : Nat} {U : Collection (signature n)}
    {s : Config U} {m : Msg} (h : cellAt s = .msg m) :
    cellAt s ≠ .idle := by
  intro hi
  rw [h] at hi
  cases hi

theorem cell_msg_iff_of_neither {n : Nat} {U : Collection (signature n)}
    {s t : Config U}
    (hs : ∀ m : Msg, cellAt s ≠ .msg m) (ht : ∀ m : Msg, cellAt t ≠ .msg m) :
    ∀ m : Msg, cellAt t = .msg m ↔ cellAt s = .msg m :=
  fun m => ⟨fun h => False.elim (ht m h), fun h => False.elim (hs m h)⟩

theorem hasToken_of_cell {n : Nat} {U : Collection (signature n)}
    {s : Config U} {m : Msg} (h : cellAt s = .msg m) : hasToken s m :=
  Or.inl h

theorem hasToken_of_restore {n : Nat} {U : Collection (signature n)}
    {s : Config U} {p : Fin n} {m : Msg} (h : pcAt s p = .restore m) : hasToken s m :=
  Or.inr ⟨p, h⟩

theorem not_hasToken_intro {n : Nat} {U : Collection (signature n)}
    {s : Config U}
    (hcell : ∀ m : Msg, cellAt s ≠ .msg m)
    (hrest : ∀ p : Fin n, ∀ m : Msg, pcAt s p ≠ .restore m) :
    ∀ m : Msg, ¬ hasToken s m := by
  intro m hm
  rcases hm with hc | ⟨p, hp⟩
  · exact hcell m hc
  · exact hrest p m hp

theorem not_hasToken_elim_restore {n : Nat} {U : Collection (signature n)}
    {s : Config U} (h : ∀ m : Msg, ¬ hasToken s m) :
    ∀ p : Fin n, ∀ m : Msg, pcAt s p ≠ .restore m :=
  fun _p m hp => h m (hasToken_of_restore hp)

theorem TokenCarrierInv.no_restorer_of_cell_msg {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {m : Msg} (hc : cellAt s = .msg m) :
    ∀ p : Fin n, ∀ m' : Msg, pcAt s p ≠ .restore m' :=
  fun p m' hp => tc.restorerCell p m' m hp hc

theorem TokenCarrierInv.cell_not_msg_of_restore {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {p : Fin n} {m : Msg}
    (hp : pcAt s p = .restore m) :
    ∀ m' : Msg, cellAt s ≠ .msg m' :=
  fun m' hc => tc.restorerCell p m m' hp hc

theorem TokenCarrierInv.no_other_restorer {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {p : Fin n} {m : Msg}
    (hp : pcAt s p = .restore m) :
    ∀ q : Fin n, q ≠ p → ∀ m' : Msg, pcAt s q ≠ .restore m' :=
  fun q hne m' hq => hne (tc.restorerUnique q p m' m hq hp)

theorem TokenCarrierInv.unique_token {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {m₁ m₂ : Msg}
    (h₁ : hasToken s m₁) (h₂ : hasToken s m₂) : m₁ = m₂ := by
  rcases h₁ with hc₁ | ⟨p, hp⟩
  · rcases h₂ with hc₂ | ⟨q, hq⟩
    · have h := hc₁.symm.trans hc₂
      cases h
      rfl
    · exact False.elim (tc.restorerCell q m₂ m₁ hq hc₁)
  · rcases h₂ with hc₂ | ⟨q, hq⟩
    · exact False.elim (tc.restorerCell p m₁ m₂ hp hc₂)
    · have hpq : p = q := tc.restorerUnique p q m₁ m₂ hp hq
      rw [hpq] at hp
      have h := hp.symm.trans hq
      cases h
      rfl

theorem TokenCarrierInv.hasToken_iff_of_cell {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {m : Msg} (hc : cellAt s = .msg m) :
    ∀ m' : Msg, hasToken s m' ↔ m' = m := by
  intro m'
  constructor
  · intro hm'
    exact tc.unique_token hm' (hasToken_of_cell hc)
  · intro hm'
    rw [hm']
    exact hasToken_of_cell hc

theorem TokenCarrierInv.hasToken_iff_of_restore {n : Nat} {U : Collection (signature n)}
    {s : Config U} (tc : TokenCarrierInv s) {p : Fin n} {m : Msg}
    (hp : pcAt s p = .restore m) :
    ∀ m' : Msg, hasToken s m' ↔ m' = m := by
  intro m'
  constructor
  · intro hm'
    exact tc.unique_token hm' (hasToken_of_restore hp)
  · intro hm'
    rw [hm']
    exact hasToken_of_restore hp

theorem TokenCarrierInv.cell_is_count_of_restore {n : Nat} {U : Collection (signature n)}
    {s : Config U} (hph : PhaseInv s) (tc : TokenCarrierInv s)
    {p : Fin n} {m : Msg} (hp : pcAt s p = .restore m) :
    ∃ c : Fin (n + 1), cellAt s = .count c := by
  cases hcell : cellAt s with
  | count c => exact ⟨c, rfl⟩
  | msg m' => exact False.elim (tc.restorerCell p m m' hp hcell)
  | idle =>
    cases hph with
    | idle _ _ _ hnoRest =>
      exact False.elim (pc_ne_restore_of_isRestore_false (hnoRest p) m hp)
    | soloSup _ _ _ _ hne _ => exact False.elim (hne hcell)
    | handoffPair _ _ _ _ _ _ _ hne _ => exact False.elim (hne hcell)
    | soloRecv _ _ _ _ hne _ => exact False.elim (hne hcell)

/-! ### Uniform Token and Carrier Transition Lemmas -/

private theorem no_restorer_post {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hno_pre : ∀ p : Fin n, ∀ m' : Msg, pcAt s p ≠ .restore m')
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpc_post : ∀ m' : Msg, pcAt t i ≠ .restore m') :
    ∀ p : Fin n, ∀ m' : Msg, pcAt t p ≠ .restore m' := by
  intro p m' hp
  by_cases hpi : p = i
  · rw [hpi] at hp
    exact hpc_post m' hp
  · exact hno_pre p m' ((hpc_ne p hpi).symm.trans hp)

private theorem carrier_of_no_restorer {n : Nat} {U : Collection (signature n)}
    {t : Config U} (hno : ∀ p : Fin n, ∀ m' : Msg, pcAt t p ≠ .restore m') :
    TokenCarrierInv t :=
  ⟨fun p _ m₁ _ hp _ => False.elim (hno p m₁ hp),
   fun p m₁ _ hp _ => False.elim (hno p m₁ hp)⟩

/-- Token and carrier preservation when all PCs are unchanged and cell message
presence is unchanged (`spin`, `absorb`). -/
theorem token_preserved_same_pc {n : Nat} {U : Collection (signature n)}
    {s t : Config U}
    (tc : TokenCarrierInv s)
    (hpc : ∀ j, pcAt t j = pcAt s j)
    (hcell_msg : ∀ m, cellAt t = .msg m ↔ cellAt s = .msg m) :
    TokenCarrierInv t ∧ ∀ m, hasToken t m ↔ hasToken s m := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q m₁ m₂ hp hq
    rw [hpc p] at hp
    rw [hpc q] at hq
    exact tc.restorerUnique p q m₁ m₂ hp hq
  · intro p m m' hp hc
    rw [hpc p] at hp
    exact tc.restorerCell p m m' hp ((hcell_msg m').mp hc)
  · intro m
    constructor
    · rintro (hc | ⟨p, hp⟩)
      · exact Or.inl ((hcell_msg m).mp hc)
      · rw [hpc p] at hp
        exact Or.inr ⟨p, hp⟩
    · rintro (hc | ⟨p, hp⟩)
      · exact Or.inl ((hcell_msg m).mpr hc)
      · exact Or.inr ⟨p, (hpc p).trans hp⟩

/-- Token and carrier preservation when actor is neither entering nor leaving
`restore` and cell message presence is unchanged (ports, `enterIdle`, `enterCount`,
`supCheckIdle`). -/
theorem token_preserved_non_restore {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpre : ∀ m, pcAt s i ≠ .restore m)
    (hpost : ∀ m, pcAt t i ≠ .restore m)
    (hcell_msg : ∀ m, cellAt t = .msg m ↔ cellAt s = .msg m) :
    TokenCarrierInv t ∧ ∀ m, hasToken t m ↔ hasToken s m := by
  have hrest_iff : ∀ p m, pcAt t p = .restore m ↔ pcAt s p = .restore m := by
    intro p m
    by_cases hpi : p = i
    · rw [hpi]
      exact ⟨fun h => False.elim (hpost m h), fun h => False.elim (hpre m h)⟩
    · rw [hpc_ne p hpi]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q m₁ m₂ hp hq
    exact tc.restorerUnique p q m₁ m₂ ((hrest_iff p m₁).mp hp) ((hrest_iff q m₂).mp hq)
  · intro p m m' hp hc
    exact tc.restorerCell p m m' ((hrest_iff p m).mp hp) ((hcell_msg m').mp hc)
  · intro m
    constructor
    · rintro (hc | ⟨p, hp⟩)
      · exact Or.inl ((hcell_msg m).mp hc)
      · exact Or.inr ⟨p, (hrest_iff p m).mp hp⟩
    · rintro (hc | ⟨p, hp⟩)
      · exact Or.inl ((hcell_msg m).mpr hc)
      · exact Or.inr ⟨p, (hrest_iff p m).mpr hp⟩

/-- Token capture (`enterMsg`): token moves from the shared cell into actor's
`restore` PC, preserving `TokenCarrierInv` and the active token set. -/
theorem token_capture {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hcell_pre : cellAt s = .msg m)
    (hpc_post : pcAt t i = .restore m)
    (hcell_post : ∀ m', cellAt t ≠ .msg m') :
    TokenCarrierInv t ∧ ∀ m', hasToken t m' ↔ hasToken s m' := by
  have hno_pre := tc.no_restorer_of_cell_msg hcell_pre
  have hrest_eq_i : ∀ p m', pcAt t p = .restore m' → p = i ∧ m' = m := by
    intro p m' hp
    by_cases hpi : p = i
    · rw [hpi] at hp
      have hm : m = m' := by
        have h := hpc_post.symm.trans hp
        cases h
        rfl
      exact ⟨hpi, hm.symm⟩
    · exact False.elim (hno_pre p m' ((hpc_ne p hpi).symm.trans hp))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q m₁ m₂ hp hq
    exact (hrest_eq_i p m₁ hp).1.trans (hrest_eq_i q m₂ hq).1.symm
  · intro _ _ m₂ _ hc
    exact hcell_post m₂ hc
  · intro m'
    rw [tc.hasToken_iff_of_cell hcell_pre m']
    constructor
    · rintro (hc | ⟨p, hp⟩)
      · exact False.elim (hcell_post m' hc)
      · exact (hrest_eq_i p m' hp).2
    · intro hm
      rw [hm]
      exact hasToken_of_restore hpc_post

/-- Token restoration (`restore`): token moves from actor's `restore` PC back to
the shared cell, preserving `TokenCarrierInv` and the active token set. -/
theorem token_restore {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpc_pre : pcAt s i = .restore m)
    (hpc_post : ∀ m', pcAt t i ≠ .restore m')
    (hcell_post : cellAt t = .msg m) :
    TokenCarrierInv t ∧ ∀ m', hasToken t m' ↔ hasToken s m' := by
  have hno_post : ∀ p m', pcAt t p ≠ .restore m' := by
    intro p m' hp
    by_cases hpi : p = i
    · rw [hpi] at hp
      exact hpc_post m' hp
    · exact hpi (tc.restorerUnique p i m' m ((hpc_ne p hpi).symm.trans hp) hpc_pre)
  have tc' : TokenCarrierInv t := carrier_of_no_restorer hno_post
  refine ⟨tc', ?_⟩
  intro m'
  rw [tc'.hasToken_iff_of_cell hcell_post m', tc.hasToken_iff_of_restore hpc_pre m']

/-- Token minting: from a token-free pre-state, actor writes `.msg m` to the cell. -/
theorem token_minted {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (hnoTok : ∀ m', ¬ hasToken s m')
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpc_post : ∀ m', pcAt t i ≠ .restore m')
    (hcell_post : cellAt t = .msg m) :
    TokenCarrierInv t ∧ ∀ m', hasToken t m' ↔ m' = m := by
  have hno_post := no_restorer_post (not_hasToken_elim_restore hnoTok) hpc_ne hpc_post
  have tc' : TokenCarrierInv t := carrier_of_no_restorer hno_post
  exact ⟨tc', tc'.hasToken_iff_of_cell hcell_post⟩

/-- Token replacement: actor consumes `.msg mPre` from the cell and writes `.msg mPost`. -/
theorem token_replaced {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {mPre mPost : Msg}
    (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hcell_pre : cellAt s = .msg mPre)
    (hpc_post : ∀ m', pcAt t i ≠ .restore m')
    (hcell_post : cellAt t = .msg mPost) :
    TokenCarrierInv t ∧ ∀ m', hasToken t m' ↔ m' = mPost := by
  have hno_post := no_restorer_post (tc.no_restorer_of_cell_msg hcell_pre) hpc_ne hpc_post
  have tc' : TokenCarrierInv t := carrier_of_no_restorer hno_post
  exact ⟨tc', tc'.hasToken_iff_of_cell hcell_post⟩

/-- Token removal: actor consumes `.msg mPre` from the cell and writes a non-message value. -/
theorem token_removed {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {mPre : Msg}
    (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hcell_pre : cellAt s = .msg mPre)
    (hpc_post : ∀ m', pcAt t i ≠ .restore m')
    (hcell_post : ∀ m', cellAt t ≠ .msg m') :
    TokenCarrierInv t ∧ ∀ m', ¬ hasToken t m' := by
  have hno_post := no_restorer_post (tc.no_restorer_of_cell_msg hcell_pre) hpc_ne hpc_post
  exact ⟨carrier_of_no_restorer hno_post, not_hasToken_intro hcell_post hno_post⟩

/-! ### Token Discipline Congruence and Inversion Lemmas -/

theorem soloSupToken_congr {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {sup : Fin n}
    (hpc : pcAt t sup = pcAt s sup)
    (hmain : mainAt t sup = mainAt s sup)
    (htok : ∀ m, hasToken t m ↔ hasToken s m)
    (h : SoloSupToken s sup) :
    SoloSupToken t sup := by
  unfold SoloSupToken at h ⊢
  rw [hpc, hmain]
  generalize pcAt s sup = pc at h ⊢
  cases pc with
  | emitCrit => intro m hm; exact h m ((htok m).mp hm)
  | inCrit => intro m hm; exact h m ((htok m).mp hm)
  | supCheck => intro m hm; exact h m ((htok m).mp hm)
  | supDrain => exact ⟨h.1, fun m hm => h.2 m ((htok m).mp hm)⟩
  | supWaitAckMain =>
    rcases h with ⟨m, hm, hall⟩
    exact ⟨m, hm, fun m' => (htok m').trans (hall m')⟩
  | supWaitAckCrit =>
    intro m'
    exact (htok m').trans (h m')
  | _ => exact h

theorem handoffToken_congr {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {sup : Fin n}
    (hpc : pcAt t sup = pcAt s sup)
    (htok : ∀ m, hasToken t m ↔ hasToken s m)
    (h : HandoffToken s sup) :
    HandoffToken t sup := by
  unfold HandoffToken at h ⊢
  rw [hpc]
  generalize pcAt s sup = pc at h ⊢
  cases pc with
  | supWaitAckCrit =>
    intro m'
    exact (htok m').trans (h m')
  | supSend =>
    intro m hm
    exact h m ((htok m).mp hm)
  | supWaitAckXfer =>
    rcases h with ⟨m, hm, hall⟩
    exact ⟨m, hm, fun m' => (htok m').trans (hall m')⟩
  | _ => exact h

theorem soloSupToken_of_enterMain {n : Nat} {U : Collection (signature n)}
    {s : Config U} {sup : Fin n}
    (h : SoloSupToken s sup) (htok : hasToken s .enterMain) :
    pcAt s sup = .supWaitAckMain := by
  unfold SoloSupToken at h
  generalize hpc : pcAt s sup = pc at h
  cases pc with
  | supWaitAckMain => rfl
  | emitCrit => exact False.elim (h .enterMain htok)
  | inCrit => exact False.elim (h .enterMain htok)
  | supCheck => exact False.elim (h .enterMain htok)
  | supDrain => exact False.elim (h.2 .enterMain htok)
  | supWaitAckCrit =>
    have heq : Msg.enterMain = Msg.enterCrit := (h .enterMain).mp htok
    cases heq
  | _ => exact False.elim h

theorem soloSupToken_of_enterCrit {n : Nat} {U : Collection (signature n)}
    {s : Config U} {sup : Fin n}
    (h : SoloSupToken s sup) (htok : hasToken s .enterCrit) :
    pcAt s sup = .supWaitAckCrit := by
  unfold SoloSupToken at h
  generalize hpc : pcAt s sup = pc at h
  cases pc with
  | supWaitAckCrit => rfl
  | emitCrit => exact False.elim (h .enterCrit htok)
  | inCrit => exact False.elim (h .enterCrit htok)
  | supCheck => exact False.elim (h .enterCrit htok)
  | supDrain => exact False.elim (h.2 .enterCrit htok)
  | supWaitAckMain =>
    rcases h with ⟨m, hm, hall⟩
    have heq : Msg.enterCrit = m := (hall .enterCrit).mp htok
    rcases hm with rfl | rfl <;> cases heq
  | _ => exact False.elim h

theorem handoffToken_msg_mem {n : Nat} {U : Collection (signature n)}
    {s : Config U} {sup : Fin n} {m : Msg}
    (h : HandoffToken s sup) (htok : hasToken s m) :
    m = .ackCrit ∨ m = .incMain ∨ m = .incBuf ∨ m = .ackXfer := by
  unfold HandoffToken at h
  generalize pcAt s sup = pc at h
  cases pc with
  | supWaitAckCrit => exact Or.inl ((h m).mp htok)
  | supSend => exact False.elim (h m htok)
  | supWaitAckXfer =>
    rcases h with ⟨m₀, hm₀, hall⟩
    rw [(hall m).mp htok]
    exact Or.inr hm₀
  | _ => exact False.elim h

theorem handoffToken_of_xfer {n : Nat} {U : Collection (signature n)}
    {s : Config U} {sup : Fin n} {m : Msg}
    (h : HandoffToken s sup) (htok : hasToken s m)
    (hm : m = .incMain ∨ m = .incBuf) :
    pcAt s sup = .supWaitAckXfer := by
  unfold HandoffToken at h
  generalize hpc : pcAt s sup = pc at h
  cases pc with
  | supWaitAckXfer => rfl
  | supWaitAckCrit =>
    have heq : m = .ackCrit := (h m).mp htok
    rcases hm with rfl | rfl <;> cases heq
  | supSend => exact False.elim (h m htok)
  | _ => exact False.elim h

/-! ### Generic Ownership Frame Lemmas -/

/-- Phase preservation when all PCs, `main` counters, tokens, and cell idleness
are unchanged (`spin`, `absorb`). -/
theorem phase_same_pc_main {n : Nat} {U : Collection (signature n)}
    {s t : Config U}
    (hph : PhaseInv s)
    (hpc : ∀ p, pcAt t p = pcAt s p)
    (hmain : ∀ p, mainAt t p = mainAt s p)
    (htok : ∀ m, hasToken t m ↔ hasToken s m)
    (hidle : cellAt t = .idle ↔ cellAt s = .idle) :
    PhaseInv t := by
  cases hph with
  | idle hcell hnoSup hnoRecv hnoRest =>
    refine .idle (hidle.mpr hcell) ?_ ?_ ?_
    · intro p; rw [hpc p]; exact hnoSup p
    · intro p; rw [hpc p]; exact hnoRecv p
    · intro p; rw [hpc p]; exact hnoRest p
  | soloSup sup hsup hsupUniq hnoRecv hneIdle hst =>
    refine .soloSup sup ?_ ?_ ?_ (fun h => hneIdle (hidle.mp h)) ?_
    · rw [hpc sup]; exact hsup
    · intro p hp; rw [hpc p] at hp; exact hsupUniq p hp
    · intro p; rw [hpc p]; exact hnoRecv p
    · exact soloSupToken_congr (hpc sup) (hmain sup) htok hst
  | handoffPair sup recv hneSR hsup hsupUniq hrecv hrecvUniq hneIdle hht =>
    refine .handoffPair sup recv hneSR ?_ ?_ ?_ ?_ (fun h => hneIdle (hidle.mp h)) ?_
    · rw [hpc sup]; exact hsup
    · intro p hp; rw [hpc p] at hp; exact hsupUniq p hp
    · rw [hpc recv]; exact hrecv
    · intro p hp; rw [hpc p] at hp; exact hrecvUniq p hp
    · exact handoffToken_congr (hpc sup) htok hht
  | soloRecv recv hnoSup hrecv hrecvUniq hneIdle hrt =>
    refine .soloRecv recv ?_ ?_ ?_ (fun h => hneIdle (hidle.mp h)) ?_
    · intro p; rw [hpc p]; exact hnoSup p
    · rw [hpc recv]; exact hrecv
    · intro p hp; rw [hpc p] at hp; exact hrecvUniq p hp
    · intro m'; exact (htok m').trans (hrt m')

/-- Phase preservation for a non-sup, non-recv bystander that preserves active tokens
(`tryEntry`, `done`, `enterCount`, `enterMsg`, `restore`). -/
theorem phase_bystander {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hmain_ne : ∀ j, j ≠ i → mainAt t j = mainAt s j)
    (hsup_pre : (pcAt s i).isSup = false)
    (hsup_post : (pcAt t i).isSup = false)
    (hrecv_pre : pcAt s i ≠ .recvState)
    (hrecv_post : pcAt t i ≠ .recvState)
    (htok : ∀ m, hasToken t m ↔ hasToken s m)
    (hidle : cellAt s = .idle → cellAt t = .idle ∧ (pcAt t i).isRestore = false)
    (hnonidle : cellAt s ≠ .idle → cellAt t ≠ .idle) :
    PhaseInv t := by
  cases hph with
  | idle hcell hnoSup hnoRecv hnoRest =>
    rcases hidle hcell with ⟨hcell', hrest'⟩
    refine .idle hcell' ?_ ?_ ?_
    · intro p
      by_cases hpi : p = i
      · rw [hpi]; exact hsup_post
      · rw [hpc_ne p hpi]; exact hnoSup p
    · intro p
      by_cases hpi : p = i
      · rw [hpi]; exact hrecv_post
      · rw [hpc_ne p hpi]; exact hnoRecv p
    · intro p
      by_cases hpi : p = i
      · rw [hpi]; exact hrest'
      · rw [hpc_ne p hpi]; exact hnoRest p
  | soloSup sup hsup hsupUniq hnoRecv hneIdle hst =>
    have hsup_ne_i : sup ≠ i := by
      intro heq
      rw [heq, hsup_pre] at hsup
      cases hsup
    refine .soloSup sup ?_ ?_ ?_ (hnonidle hneIdle) ?_
    · rw [hpc_ne sup hsup_ne_i]; exact hsup
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi, hsup_post] at hp; cases hp
      · rw [hpc_ne p hpi] at hp; exact hsupUniq p hp
    · intro p
      by_cases hpi : p = i
      · rw [hpi]; exact hrecv_post
      · rw [hpc_ne p hpi]; exact hnoRecv p
    · exact soloSupToken_congr (hpc_ne sup hsup_ne_i) (hmain_ne sup hsup_ne_i) htok hst
  | handoffPair sup recv hneSR hsup hsupUniq hrecv hrecvUniq hneIdle hht =>
    have hsup_ne_i : sup ≠ i := by
      intro heq
      rw [heq, hsup_pre] at hsup
      cases hsup
    have hrecv_ne_i : recv ≠ i := by
      intro heq
      rw [heq] at hrecv
      exact hrecv_pre hrecv
    refine .handoffPair sup recv hneSR ?_ ?_ ?_ ?_ (hnonidle hneIdle) ?_
    · rw [hpc_ne sup hsup_ne_i]; exact hsup
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi, hsup_post] at hp; cases hp
      · rw [hpc_ne p hpi] at hp; exact hsupUniq p hp
    · rw [hpc_ne recv hrecv_ne_i]; exact hrecv
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi] at hp; exact False.elim (hrecv_post hp)
      · rw [hpc_ne p hpi] at hp; exact hrecvUniq p hp
    · exact handoffToken_congr (hpc_ne sup hsup_ne_i) htok hht
  | soloRecv recv hnoSup hrecv hrecvUniq hneIdle hrt =>
    have hrecv_ne_i : recv ≠ i := by
      intro heq
      rw [heq] at hrecv
      exact hrecv_pre hrecv
    refine .soloRecv recv ?_ ?_ ?_ (hnonidle hneIdle) ?_
    · intro p
      by_cases hpi : p = i
      · rw [hpi]; exact hsup_post
      · rw [hpc_ne p hpi]; exact hnoSup p
    · rw [hpc_ne recv hrecv_ne_i]; exact hrecv
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi] at hp; exact False.elim (hrecv_post hp)
      · rw [hpc_ne p hpi] at hp; exact hrecvUniq p hp
    · intro m'
      exact (htok m').trans (hrt m')

/-- Ownership frame for a same-role `soloSup` supervisor step. -/
theorem phase_same_soloSup {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hsupUniq : ∀ p, (pcAt s p).isSup = true → p = i)
    (hnoRecv : ∀ p, pcAt s p ≠ .recvState)
    (hsup_post : (pcAt t i).isSup = true)
    (hneIdle : cellAt t ≠ .idle)
    (hst : SoloSupToken t i) :
    PhaseInv t := by
  refine .soloSup i hsup_post ?_ ?_ hneIdle hst
  · intro p hp
    by_cases hpi : p = i
    · exact hpi
    · rw [hpc_ne p hpi] at hp
      exact hsupUniq p hp
  · intro p
    by_cases hpi : p = i
    · rw [hpi]
      exact pc_ne_recvState_of_isSup hsup_post
    · rw [hpc_ne p hpi]
      exact hnoRecv p

/-- Ownership frame for a same-role `handoffPair` supervisor step. -/
theorem phase_same_handoffPair_sup {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i recv : Fin n}
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hneSR : i ≠ recv)
    (hsupUniq : ∀ p, (pcAt s p).isSup = true → p = i)
    (hrecv : pcAt s recv = .recvState)
    (hrecvUniq : ∀ p, pcAt s p = .recvState → p = recv)
    (hsup_post : (pcAt t i).isSup = true)
    (hneIdle : cellAt t ≠ .idle)
    (hht : HandoffToken t i) :
    PhaseInv t := by
  refine .handoffPair i recv hneSR hsup_post ?_ ?_ ?_ hneIdle hht
  · intro p hp
    by_cases hpi : p = i
    · exact hpi
    · rw [hpc_ne p hpi] at hp
      exact hsupUniq p hp
  · rw [hpc_ne recv hneSR.symm]
    exact hrecv
  · intro p hp
    by_cases hpi : p = i
    · rw [hpi] at hp
      exact False.elim (pc_ne_recvState_of_isSup hsup_post hp)
    · rw [hpc_ne p hpi] at hp
      exact hrecvUniq p hp

/-! ### Pre-State Phase Projection Helpers for Supervisor Steps -/

theorem soloSup_of_supCheck_or_supDrain {n : Nat} {U : Collection (signature n)}
    {s : Config U} {i : Fin n} (hph : PhaseInv s)
    (hpc : pcAt s i = .supCheck ∨ pcAt s i = .supDrain) :
    (∀ p, (pcAt s p).isSup = true → p = i) ∧
    (∀ p, pcAt s p ≠ .recvState) ∧
    (∀ m, ¬ hasToken s m) := by
  have hisSup : (pcAt s i).isSup = true := by
    rcases hpc with h | h <;> rw [h] <;> rfl
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | handoffPair sup _ _ _ hsupUniq _ _ _ hht =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hht
    unfold HandoffToken at hht
    rcases hpc with h | h <;> (rw [h] at hht; exact False.elim hht)
  | soloSup sup _ hsupUniq hnoRecv _ hst =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hst
    refine ⟨fun p hp => (hsupUniq p hp).trans hi.symm, hnoRecv, ?_⟩
    unfold SoloSupToken at hst
    rcases hpc with h | h
    · rw [h] at hst; exact hst
    · rw [h] at hst; exact hst.2

theorem PhaseInv.supervisor_unique {n : Nat} {U : Collection (signature n)} {s : Config U}
    (h : PhaseInv s) {i j : Fin n}
    (hi : (pcAt s i).isSup = true) (hj : (pcAt s j).isSup = true) : i = j := by
  cases h with
  | idle _ h _ _ | soloRecv _ h _ _ _ _ => rw [h i] at hi; cases hi
  | soloSup _ _ unique _ _ _ | handoffPair _ _ _ _ unique _ _ _ _ =>
    exact (unique i hi).trans (unique j hj).symm

theorem soloSup_of_emitCrit_or_inCrit {n : Nat} {U : Collection (signature n)}
    {s : Config U} {i : Fin n} (hph : PhaseInv s)
    (hpc : pcAt s i = .emitCrit ∨ pcAt s i = .inCrit) :
    (∀ p, (pcAt s p).isSup = true → p = i) ∧
    (∀ p, pcAt s p ≠ .recvState) ∧
    cellAt s ≠ .idle ∧
    (∀ m, ¬ hasToken s m) := by
  have hisSup : (pcAt s i).isSup = true := by
    rcases hpc with h | h <;> rw [h] <;> rfl
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | handoffPair sup _ _ _ hsupUniq _ _ _ hht =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hht
    unfold HandoffToken at hht
    rcases hpc with h | h <;> (rw [h] at hht; exact False.elim hht)
  | soloSup sup _ hsupUniq hnoRecv hneIdle hst =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hst
    refine ⟨fun p hp => (hsupUniq p hp).trans hi.symm, hnoRecv, hneIdle, ?_⟩
    unfold SoloSupToken at hst
    rcases hpc with h | h <;> (rw [h] at hst; exact hst)

theorem handoffPair_of_supSend {n : Nat} {U : Collection (signature n)}
    {s : Config U} {i : Fin n} (hph : PhaseInv s)
    (hpc : pcAt s i = .supSend) :
    ∃ recv : Fin n,
      i ≠ recv ∧
      (∀ p, (pcAt s p).isSup = true → p = i) ∧
      pcAt s recv = .recvState ∧
      (∀ p, pcAt s p = .recvState → p = recv) ∧
      (∀ m, ¬ hasToken s m) := by
  have hisSup : (pcAt s i).isSup = true := by rw [hpc]; rfl
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloSup sup _ hsupUniq _ _ hst =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hst
    unfold SoloSupToken at hst
    rw [hpc] at hst
    exact False.elim hst
  | handoffPair sup recv hneSR _ hsupUniq hrecv hrecvUniq _ hht =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hneSR hht
    unfold HandoffToken at hht
    rw [hpc] at hht
    exact ⟨recv, hneSR, fun p hp => (hsupUniq p hp).trans hi.symm, hrecv, hrecvUniq, hht⟩

/-! ### Grouped RMW Case Preservation Lemmas -/

private theorem rmw_enterIdle_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .enter .idle .emitCrit 0 0 (.count (finZero n))) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨tc', htok⟩ := token_preserved_non_restore tc hpc_ne
    (pc_ne_restore_of_eq d.pcPreEq rfl) (pc_ne_restore_of_eq d.pcPostEq rfl)
    (cell_msg_iff_of_neither (cell_ne_msg_of_idle d.cellPreEq) (cell_ne_msg_of_count d.cellPostEq))
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ hnoSup hnoRecv hnoRest =>
    have hnoTokS : ∀ m, ¬ hasToken s m :=
      not_hasToken_intro (cell_ne_msg_of_idle d.cellPreEq)
        (fun p m => pc_ne_restore_of_isRestore_false (hnoRest p) m)
    have hnoTokT : ∀ m, ¬ hasToken t m := fun m hm => hnoTokS m ((htok m).mp hm)
    refine .soloSup i (by rw [d.pcPostEq]; rfl) ?_ ?_ (cell_ne_idle_of_count d.cellPostEq) ?_
    · intro p hp
      by_cases hpi : p = i
      · exact hpi
      · rw [hpc_ne p hpi, hnoSup p] at hp; cases hp
    · intro p
      by_cases hpi : p = i
      · rw [hpi, d.pcPostEq]; intro h; cases h
      · rw [hpc_ne p hpi]; exact hnoRecv p
    · unfold SoloSupToken; rw [d.pcPostEq]; exact hnoTokT
  | soloSup _ _ _ _ hne _ => exact False.elim (hne d.cellPreEq)
  | handoffPair _ _ _ _ _ _ _ hne _ => exact False.elim (hne d.cellPreEq)
  | soloRecv _ _ _ _ hne _ => exact False.elim (hne d.cellPreEq)

private theorem rmw_bufEnterMain_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .buf (.msg .enterMain) .main 0 0 (.msg .ackMain)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨tc', htok⟩ := token_replaced tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  have hsTok : hasToken s .enterMain := hasToken_of_cell d.cellPreEq
  refine ⟨?_, tc'⟩
  cases hph with
  | idle hcell _ _ _ =>
    rw [d.cellPreEq] at hcell; cases hcell
  | soloRecv _ _ _ _ _ hrt =>
    have h := (hrt .enterMain).mp hsTok; cases h
  | handoffPair _ _ _ _ _ _ _ _ hht =>
    rcases handoffToken_msg_mem hht hsTok with h | h | h | h <;> cases h
  | soloSup sup _ hsupUniq hnoRecv _ hst =>
    have hsupPC : pcAt s sup = .supWaitAckMain := soloSupToken_of_enterMain hst hsTok
    have hsup_ne_i : sup ≠ i := fun heq => by rw [heq, d.pcPreEq] at hsupPC; cases hsupPC
    have hsupPC' : pcAt t sup = .supWaitAckMain := (hpc_ne sup hsup_ne_i).trans hsupPC
    refine .soloSup sup (by rw [hsupPC']; rfl) ?_ ?_ (cell_ne_idle_of_msg d.cellPostEq) ?_
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi, d.pcPostEq] at hp; cases hp
      · rw [hpc_ne p hpi] at hp; exact hsupUniq p hp
    · intro p
      by_cases hpi : p = i
      · rw [hpi, d.pcPostEq]; intro h; cases h
      · rw [hpc_ne p hpi]; exact hnoRecv p
    · unfold SoloSupToken; rw [hsupPC']
      exact ⟨.ackMain, Or.inr rfl, htok⟩

private theorem rmw_mainEnterCrit_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .main (.msg .enterCrit) .recvState 0 0 (.msg .ackCrit)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨tc', htok⟩ := token_replaced tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  have hsTok : hasToken s .enterCrit := hasToken_of_cell d.cellPreEq
  refine ⟨?_, tc'⟩
  cases hph with
  | idle hcell _ _ _ =>
    rw [d.cellPreEq] at hcell; cases hcell
  | soloRecv _ _ _ _ _ hrt =>
    have h := (hrt .enterCrit).mp hsTok; cases h
  | handoffPair _ _ _ _ _ _ _ _ hht =>
    rcases handoffToken_msg_mem hht hsTok with h | h | h | h <;> cases h
  | soloSup sup _ hsupUniq hnoRecv _ hst =>
    have hsupPC : pcAt s sup = .supWaitAckCrit := soloSupToken_of_enterCrit hst hsTok
    have hsup_ne_i : sup ≠ i := fun heq => by rw [heq, d.pcPreEq] at hsupPC; cases hsupPC
    have hsupPC' : pcAt t sup = .supWaitAckCrit := (hpc_ne sup hsup_ne_i).trans hsupPC
    refine .handoffPair sup i hsup_ne_i (by rw [hsupPC']; rfl) ?_ d.pcPostEq ?_
      (cell_ne_idle_of_msg d.cellPostEq) ?_
    · intro p hp
      by_cases hpi : p = i
      · rw [hpi, d.pcPostEq] at hp; cases hp
      · rw [hpc_ne p hpi] at hp; exact hsupUniq p hp
    · intro p hp
      by_cases hpi : p = i
      · exact hpi
      · rw [hpc_ne p hpi] at hp; exact False.elim (hnoRecv p hp)
    · unfold HandoffToken; rw [hsupPC']; exact htok

private theorem rmw_recvXfer_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {mPre : Msg} {bufPost mainPost : Nat}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hmPre : mPre = .incMain ∨ mPre = .incBuf)
    (d : RMWDelta s t i .recvState (.msg mPre) .recvState bufPost mainPost (.msg .ackXfer)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨tc', htok⟩ := token_replaced tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  have hsTok : hasToken s mPre := hasToken_of_cell d.cellPreEq
  have hpc_all : ∀ p, pcAt t p = pcAt s p := by
    intro p
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq, d.pcPreEq]
    · exact hpc_ne p hpi
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ _ hnoRecv _ =>
    exact False.elim (hnoRecv i d.pcPreEq)
  | soloSup _ _ _ hnoRecv _ _ =>
    exact False.elim (hnoRecv i d.pcPreEq)
  | soloRecv _ _ _ _ _ hrt =>
    have heq : mPre = .handoffDone := (hrt mPre).mp hsTok
    rcases hmPre with rfl | rfl <;> cases heq
  | handoffPair sup recv hneSR hsup hsupUniq hrecv hrecvUniq _ hht =>
    have hsupPC : pcAt s sup = .supWaitAckXfer := handoffToken_of_xfer hht hsTok hmPre
    have hsupPC' : pcAt t sup = .supWaitAckXfer := (hpc_all sup).trans hsupPC
    refine .handoffPair sup recv hneSR (by rw [hpc_all sup]; exact hsup)
      (fun p hp => hsupUniq p (by rw [← hpc_all p]; exact hp))
      (by rw [hpc_all recv]; exact hrecv)
      (fun p hp => hrecvUniq p (by rw [← hpc_all p]; exact hp))
      (cell_ne_idle_of_msg d.cellPostEq) ?_
    unfold HandoffToken; rw [hsupPC']
    exact ⟨.ackXfer, Or.inr (Or.inr rfl), htok⟩

private theorem rmw_recvHandoffDone_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .recvState (.msg .handoffDone) .emitCrit
      (bufAt s i) (mainAt s i) (.count (finZero n))) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨tc', hnoTok⟩ := token_removed tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) (cell_ne_msg_of_count d.cellPostEq)
  have hsTok : hasToken s .handoffDone := hasToken_of_cell d.cellPreEq
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ _ hnoRecv _ =>
    exact False.elim (hnoRecv i d.pcPreEq)
  | soloSup _ _ _ hnoRecv _ _ =>
    exact False.elim (hnoRecv i d.pcPreEq)
  | handoffPair _ _ _ _ _ _ _ _ hht =>
    rcases handoffToken_msg_mem hht hsTok with h | h | h | h <;> cases h
  | soloRecv recv hnoSup _ hrecvUniq _ _ =>
    have hi : i = recv := hrecvUniq i d.pcPreEq
    refine .soloSup i (by rw [d.pcPostEq]; rfl) ?_ ?_ (cell_ne_idle_of_count d.cellPostEq) ?_
    · intro p hp
      by_cases hpi : p = i
      · exact hpi
      · rw [hpc_ne p hpi, hnoSup p] at hp; cases hp
    · intro p
      by_cases hpi : p = i
      · rw [hpi, d.pcPostEq]; intro h; cases h
      · rw [hpc_ne p hpi]
        intro hp
        exact hpi ((hrecvUniq p hp).trans hi.symm)
    · unfold SoloSupToken; rw [d.pcPostEq]; exact hnoTok

private theorem rmw_supCheckIdle_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .supCheck (.count c) .emitRem 0 0 .idle) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨hsupUniq, hnoRecv, hnoTok⟩ := soloSup_of_supCheck_or_supDrain hph (Or.inl d.pcPreEq)
  have ⟨tc', _⟩ := token_preserved_non_restore tc hpc_ne
    (pc_ne_restore_of_eq d.pcPreEq rfl) (pc_ne_restore_of_eq d.pcPostEq rfl)
    (cell_msg_iff_of_neither (cell_ne_msg_of_count d.cellPreEq) (cell_ne_msg_of_idle d.cellPostEq))
  refine ⟨.idle d.cellPostEq ?_ ?_ ?_, tc'⟩
  · intro p
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq]; rfl
    · rw [hpc_ne p hpi]
      cases hsup : (pcAt s p).isSup with
      | false => rfl
      | true => exact False.elim (hpi (hsupUniq p hsup))
  · intro p
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq]; intro h; cases h
    · rw [hpc_ne p hpi]; exact hnoRecv p
  · intro p
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq]; rfl
    · rw [hpc_ne p hpi]
      exact isRestore_false_of_ne_restore (not_hasToken_elim_restore hnoTok p)

private theorem rmw_supSolo_mint_crit_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {pcPre : PC} {c : Fin (n + 1)} {bufPost mainPost : Nat}
    (hph : PhaseInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpcPre : pcPre = .supCheck ∨ pcPre = .supDrain)
    (d : RMWDelta s t i pcPre (.count c) .supWaitAckCrit bufPost mainPost (.msg .enterCrit)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have hpcS : pcAt s i = .supCheck ∨ pcAt s i = .supDrain := by
    rw [d.pcPreEq]; exact hpcPre
  have ⟨hsupUniq, hnoRecv, hnoTok⟩ := soloSup_of_supCheck_or_supDrain hph hpcS
  have ⟨tc', htok⟩ := token_minted hnoTok hpc_ne
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  refine ⟨phase_same_soloSup hpc_ne hsupUniq hnoRecv (by rw [d.pcPostEq]; rfl)
    (cell_ne_idle_of_msg d.cellPostEq) ?_, tc'⟩
  unfold SoloSupToken; rw [d.pcPostEq]; exact htok

private theorem rmw_supSolo_mint_main_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {pcPre : PC} {c : Fin (n + 1)} {bufPost mainPost : Nat}
    (hph : PhaseInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpcPre : pcPre = .supCheck ∨ pcPre = .supDrain)
    (d : RMWDelta s t i pcPre (.count c) .supWaitAckMain bufPost mainPost (.msg .enterMain)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have hpcS : pcAt s i = .supCheck ∨ pcAt s i = .supDrain := by
    rw [d.pcPreEq]; exact hpcPre
  have ⟨hsupUniq, hnoRecv, hnoTok⟩ := soloSup_of_supCheck_or_supDrain hph hpcS
  have ⟨tc', htok⟩ := token_minted hnoTok hpc_ne
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  refine ⟨phase_same_soloSup hpc_ne hsupUniq hnoRecv (by rw [d.pcPostEq]; rfl)
    (cell_ne_idle_of_msg d.cellPostEq) ?_, tc'⟩
  unfold SoloSupToken; rw [d.pcPostEq]
  exact ⟨.enterMain, Or.inl rfl, htok⟩

private theorem rmw_supWaitAckMainAck_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .supWaitAckMain (.msg .ackMain)
      .supDrain (bufAt s i) (mainAt s i + 1) (.count (finZero n))) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have hisSup : (pcAt s i).isSup = true := by rw [d.pcPreEq]; rfl
  have ⟨tc', hnoTok⟩ := token_removed tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) (cell_ne_msg_of_count d.cellPostEq)
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | handoffPair sup _ _ _ hsupUniq _ _ _ hht =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hht
    unfold HandoffToken at hht; rw [d.pcPreEq] at hht; exact False.elim hht
  | soloSup sup _ hsupUniq hnoRecv _ _ =>
    have hi : i = sup := hsupUniq i hisSup
    refine phase_same_soloSup hpc_ne
      (fun p hp => (hsupUniq p hp).trans hi.symm) hnoRecv
      (by rw [d.pcPostEq]; rfl) (cell_ne_idle_of_count d.cellPostEq) ?_
    unfold SoloSupToken; rw [d.pcPostEq]
    exact ⟨by rw [d.mainPostEq]; exact Nat.succ_le_succ (Nat.zero_le _), hnoTok⟩

private theorem rmw_supWaitAckCritAck_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .supWaitAckCrit (.msg .ackCrit)
      .supSend (bufAt s i) (mainAt s i) (.count (finZero n))) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have hisSup : (pcAt s i).isSup = true := by rw [d.pcPreEq]; rfl
  have hsTok : hasToken s .ackCrit := hasToken_of_cell d.cellPreEq
  have ⟨tc', hnoTok⟩ := token_removed tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) (cell_ne_msg_of_count d.cellPostEq)
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloSup sup _ hsupUniq _ _ hst =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hst
    unfold SoloSupToken at hst; rw [d.pcPreEq] at hst
    have heq : Msg.ackCrit = Msg.enterCrit := (hst .ackCrit).mp hsTok
    cases heq
  | handoffPair sup recv hneSR _ hsupUniq hrecv hrecvUniq _ _ =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hneSR
    refine phase_same_handoffPair_sup hpc_ne hneSR
      (fun p hp => (hsupUniq p hp).trans hi.symm) hrecv hrecvUniq
      (by rw [d.pcPostEq]; rfl) (cell_ne_idle_of_count d.cellPostEq) ?_
    unfold HandoffToken; rw [d.pcPostEq]; exact hnoTok

private theorem rmw_supSend_mint_xfer_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)} {bufPost mainPost : Nat} {mPost : Msg}
    (hph : PhaseInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hmPost : mPost = .incMain ∨ mPost = .incBuf)
    (d : RMWDelta s t i .supSend (.count c) .supWaitAckXfer bufPost mainPost (.msg mPost)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  rcases handoffPair_of_supSend hph d.pcPreEq with
    ⟨recv, hneSR, hsupUniq, hrecv, hrecvUniq, hnoTok⟩
  have ⟨tc', htok⟩ := token_minted hnoTok hpc_ne
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  refine ⟨phase_same_handoffPair_sup hpc_ne hneSR hsupUniq hrecv hrecvUniq
    (by rw [d.pcPostEq]; rfl) (cell_ne_idle_of_msg d.cellPostEq) ?_, tc'⟩
  unfold HandoffToken; rw [d.pcPostEq]
  refine ⟨mPost, ?_, htok⟩
  rcases hmPost with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem rmw_supSendHandoffDone_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (hph : PhaseInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .supSend (.count c) .emitRem 0 0 (.msg .handoffDone)) :
    PhaseInv t ∧ TokenCarrierInv t := by
  rcases handoffPair_of_supSend hph d.pcPreEq with
    ⟨recv, hneSR, hsupUniq, hrecv, hrecvUniq, hnoTok⟩
  have ⟨tc', htok⟩ := token_minted hnoTok hpc_ne
    (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
  refine ⟨.soloRecv recv ?_ ?_ ?_ (cell_ne_idle_of_msg d.cellPostEq) htok, tc'⟩
  · intro p
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq]; rfl
    · rw [hpc_ne p hpi]
      cases hsup : (pcAt s p).isSup with
      | false => rfl
      | true => exact False.elim (hpi (hsupUniq p hsup))
  · rw [hpc_ne recv hneSR.symm]; exact hrecv
  · intro p hp
    by_cases hpi : p = i
    · rw [hpi, d.pcPostEq] at hp; cases hp
    · rw [hpc_ne p hpi] at hp; exact hrecvUniq p hp

private theorem rmw_supWaitAckXferAck_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (d : RMWDelta s t i .supWaitAckXfer (.msg .ackXfer)
      .supSend (bufAt s i) (mainAt s i) (.count (finZero n))) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have hisSup : (pcAt s i).isSup = true := by rw [d.pcPreEq]; rfl
  have ⟨tc', hnoTok⟩ := token_removed tc hpc_ne d.cellPreEq
    (pc_ne_restore_of_eq d.pcPostEq rfl) (cell_ne_msg_of_count d.cellPostEq)
  refine ⟨?_, tc'⟩
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup i] at hisSup; cases hisSup
  | soloSup sup _ hsupUniq _ _ hst =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hst
    unfold SoloSupToken at hst; rw [d.pcPreEq] at hst; exact False.elim hst
  | handoffPair sup recv hneSR _ hsupUniq hrecv hrecvUniq _ _ =>
    have hi : i = sup := hsupUniq i hisSup
    rw [← hi] at hneSR
    refine phase_same_handoffPair_sup hpc_ne hneSR
      (fun p hp => (hsupUniq p hp).trans hi.symm) hrecv hrecvUniq
      (by rw [d.pcPostEq]; rfl) (cell_ne_idle_of_count d.cellPostEq) ?_
    unfold HandoffToken; rw [d.pcPostEq]; exact hnoTok

/-- Exhaustive preservation of `PhaseInv` and `TokenCarrierInv` across all 22
constructors of `RMWEffect`. -/
theorem rmw_phase_carrier {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hmain_ne : ∀ j, j ≠ i → mainAt t j = mainAt s j)
    (heff : RMWEffect s t i) :
    PhaseInv t ∧ TokenCarrierInv t := by
  cases heff with
  | enterIdle d =>
    exact rmw_enterIdle_step hph tc hpc_ne d
  | enterCount _ d =>
    have ⟨tc', htok⟩ := token_preserved_non_restore tc hpc_ne
      (pc_ne_restore_of_eq d.pcPreEq rfl) (pc_ne_restore_of_eq d.pcPostEq rfl)
      (cell_msg_iff_of_neither (cell_ne_msg_of_count d.cellPreEq) (cell_ne_msg_of_count d.cellPostEq))
    exact ⟨phase_bystander hph hpc_ne hmain_ne
      (by rw [d.pcPreEq]; rfl) (by rw [d.pcPostEq]; rfl)
      (by rw [d.pcPreEq]; intro h; cases h) (by rw [d.pcPostEq]; intro h; cases h)
      htok (fun h => False.elim (cell_ne_idle_of_count d.cellPreEq h))
      (fun _ => cell_ne_idle_of_count d.cellPostEq), tc'⟩
  | enterMsg _ d =>
    have ⟨tc', htok⟩ := token_capture tc hpc_ne d.cellPreEq d.pcPostEq
      (cell_ne_msg_of_count d.cellPostEq)
    exact ⟨phase_bystander hph hpc_ne hmain_ne
      (by rw [d.pcPreEq]; rfl) (by rw [d.pcPostEq]; rfl)
      (by rw [d.pcPreEq]; intro h; cases h) (by rw [d.pcPostEq]; intro h; cases h)
      htok (fun h => False.elim (cell_ne_idle_of_msg d.cellPreEq h))
      (fun _ => cell_ne_idle_of_count d.cellPostEq), tc'⟩
  | restore _ _ _ d =>
    have ⟨tc', htok⟩ := token_restore tc hpc_ne d.pcPreEq
      (pc_ne_restore_of_eq d.pcPostEq rfl) d.cellPostEq
    exact ⟨phase_bystander hph hpc_ne hmain_ne
      (by rw [d.pcPreEq]; rfl) (by rw [d.pcPostEq]; rfl)
      (by rw [d.pcPreEq]; intro h; cases h) (by rw [d.pcPostEq]; intro h; cases h)
      htok (fun h => False.elim (cell_ne_idle_of_count d.cellPreEq h))
      (fun _ => cell_ne_idle_of_msg d.cellPostEq), tc'⟩
  | bufEnterMain d =>
    exact rmw_bufEnterMain_step hph tc hpc_ne d
  | mainEnterCrit d =>
    exact rmw_mainEnterCrit_step hph tc hpc_ne d
  | absorb _ _ _ _ d =>
    have hpc_all : ∀ j, pcAt t j = pcAt s j := fun j => by
      by_cases hji : j = i
      · rw [hji, d.pcPostEq, d.pcPreEq]
      · exact hpc_ne j hji
    have hmain_all : ∀ j, mainAt t j = mainAt s j := fun j => by
      by_cases hji : j = i
      · rw [hji, d.mainPostEq]
      · exact hmain_ne j hji
    have ⟨tc', htok⟩ := token_preserved_same_pc tc hpc_all
      (cell_msg_iff_of_neither (cell_ne_msg_of_count d.cellPreEq) (cell_ne_msg_of_count d.cellPostEq))
    exact ⟨phase_same_pc_main hph hpc_all hmain_all htok
      ⟨fun h => False.elim (cell_ne_idle_of_count d.cellPostEq h),
       fun h => False.elim (cell_ne_idle_of_count d.cellPreEq h)⟩, tc'⟩
  | recvIncMain d =>
    exact rmw_recvXfer_step hph tc hpc_ne (Or.inl rfl) d
  | recvIncBuf d =>
    exact rmw_recvXfer_step hph tc hpc_ne (Or.inr rfl) d
  | recvHandoffDone d =>
    exact rmw_recvHandoffDone_step hph tc hpc_ne d
  | supCheckEnterCrit _ _ _ d =>
    exact rmw_supSolo_mint_crit_step hph hpc_ne (Or.inl rfl) d
  | supCheckEnterMain _ _ _ _ d =>
    exact rmw_supSolo_mint_main_step hph hpc_ne (Or.inl rfl) d
  | supCheckIdle _ _ _ _ d =>
    exact rmw_supCheckIdle_step hph tc hpc_ne d
  | supDrainEnterMain _ _ _ d =>
    exact rmw_supSolo_mint_main_step hph hpc_ne (Or.inr rfl) d
  | supDrainEnterCrit _ _ _ d =>
    exact rmw_supSolo_mint_crit_step hph hpc_ne (Or.inr rfl) d
  | supWaitAckMainAck d =>
    exact rmw_supWaitAckMainAck_step hph tc hpc_ne d
  | supWaitAckCritAck d =>
    exact rmw_supWaitAckCritAck_step hph tc hpc_ne d
  | supSendIncMain _ _ _ d =>
    exact rmw_supSend_mint_xfer_step hph hpc_ne (Or.inl rfl) d
  | supSendIncBuf _ _ _ _ d =>
    exact rmw_supSend_mint_xfer_step hph hpc_ne (Or.inr rfl) d
  | supSendHandoffDone _ _ _ _ d =>
    exact rmw_supSendHandoffDone_step hph hpc_ne d
  | supWaitAckXferAck d =>
    exact rmw_supWaitAckXferAck_step hph tc hpc_ne d
  | spin h =>
    have hpc_all : ∀ j, pcAt t j = pcAt s j := fun j => by
      by_cases hji : j = i
      · rw [hji]; exact h.pcEq
      · exact hpc_ne j hji
    have hmain_all : ∀ j, mainAt t j = mainAt s j := fun j => by
      by_cases hji : j = i
      · rw [hji]; exact h.mainEq
      · exact hmain_ne j hji
    have ⟨tc', htok⟩ := token_preserved_same_pc tc hpc_all (fun m => by rw [h.cellEq])
    exact ⟨phase_same_pc_main hph hpc_all hmain_all htok (by rw [h.cellEq]), tc'⟩

/-! ### Port Preservation and Region Alignment -/

theorem rmw_region_eq {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} (heff : RMWEffect s t i) :
    (pcAt t i).region = (pcAt s i).region := by
  cases heff with
  | enterIdle d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | enterCount _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | enterMsg _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | restore _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | bufEnterMain d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | mainEnterCrit d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | absorb _ _ _ _ d => rw [d.pcPreEq, d.pcPostEq]
  | recvIncMain d => rw [d.pcPreEq, d.pcPostEq]
  | recvIncBuf d => rw [d.pcPreEq, d.pcPostEq]
  | recvHandoffDone d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supCheckEnterCrit _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supCheckEnterMain _ _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supCheckIdle _ _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supDrainEnterMain _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supDrainEnterCrit _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supWaitAckMainAck d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supWaitAckCritAck d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supSendIncMain _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supSendIncBuf _ _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supSendHandoffDone _ _ _ _ d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | supWaitAckXferAck d => rw [d.pcPreEq, d.pcPostEq]; rfl
  | spin h => exact congrArg PC.region h.pcEq

private theorem stepEffect_region_aligned {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hreg : RegionAligned s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hreg_ne : ∀ j, j ≠ i → regionAt U t j = regionAt U s j)
    (eff : StepEffect s t i op) :
    RegionAligned t := by
  intro p
  by_cases hpi : p = i
  · rw [hpi]
    cases eff with
    | tryEntry _ hproc _ hregPost _ =>
      have hpc : pcAt t i = .enter := congrArg ProcState.pc hproc
      rw [hpc, hregPost]; rfl
    | release _ hproc _ hregPost _ =>
      have hpc : pcAt t i = .supCheck := congrArg ProcState.pc hproc
      rw [hpc, hregPost]; rfl
    | grant _ hproc hregPost _ =>
      have hpc : pcAt t i = .inCrit := congrArg ProcState.pc hproc
      rw [hpc, hregPost]; rfl
    | done _ hproc hregPost _ =>
      have hpc : pcAt t i = .rem := congrArg ProcState.pc hproc
      rw [hpc, hregPost]; rfl
    | rmw hready heffect hregEq =>
      rw [hregEq, hreg i, rmw_region_eq (rmw_effect hready heffect)]
  · rw [hreg_ne p hpi, hreg p, hpc_ne p hpi]

theorem step_region_aligned {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hreg : RegionAligned s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    RegionAligned t :=
  stepEffect_region_aligned hreg
    (fun _j hne => step_pc_ne st hne)
    (fun _j hne => step_region_ne st hne)
    (step_effect (hreg i) st)

private theorem port_sup_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {pcPost : PC}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hpcPre : pcAt s i = .emitCrit ∨ pcAt s i = .inCrit)
    (hpcPost : pcAt t i = pcPost)
    (hpost : pcPost = .inCrit ∨ pcPost = .supCheck)
    (hcell : cellAt t = cellAt s) :
    PhaseInv t ∧ TokenCarrierInv t := by
  have ⟨hsupUniq, hnoRecv, hneIdle, hnoTokS⟩ := soloSup_of_emitCrit_or_inCrit hph hpcPre
  have hpre_not_rest : ∀ m, pcAt s i ≠ .restore m := by
    rcases hpcPre with h | h <;> exact pc_ne_restore_of_eq h rfl
  have hpost_not_rest : ∀ m, pcAt t i ≠ .restore m := by
    rcases hpost with rfl | rfl <;> exact pc_ne_restore_of_eq hpcPost rfl
  have ⟨tc', htok⟩ := token_preserved_non_restore tc hpc_ne
    hpre_not_rest hpost_not_rest (fun m => by rw [hcell])
  have hnoTokT : ∀ m, ¬ hasToken t m := fun m hm => hnoTokS m ((htok m).mp hm)
  have hsupPost : (pcAt t i).isSup = true := by
    rcases hpost with rfl | rfl <;> rw [hpcPost] <;> rfl
  refine ⟨phase_same_soloSup hpc_ne hsupUniq hnoRecv hsupPost (by rw [hcell]; exact hneIdle) ?_, tc'⟩
  unfold SoloSupToken
  rcases hpost with rfl | rfl <;> (rw [hpcPost]; exact hnoTokT)

private theorem stepEffect_phase_carrier {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j)
    (hmain_ne : ∀ j, j ≠ i → mainAt t j = mainAt s j)
    (eff : StepEffect s t i op) :
    PhaseInv t ∧ TokenCarrierInv t := by
  cases eff with
  | tryEntry hpcPre hproc _ _ hcell =>
    have hpcPost : pcAt t i = .enter := congrArg ProcState.pc hproc
    have ⟨tc', htok⟩ := token_preserved_non_restore tc hpc_ne
      (pc_ne_restore_of_eq hpcPre rfl) (pc_ne_restore_of_eq hpcPost rfl) (fun m => by rw [hcell])
    exact ⟨phase_bystander hph hpc_ne hmain_ne
      (by rw [hpcPre]; rfl) (by rw [hpcPost]; rfl)
      (by rw [hpcPre]; intro h; cases h) (by rw [hpcPost]; intro h; cases h)
      htok (fun h => ⟨by rw [hcell]; exact h, by rw [hpcPost]; rfl⟩)
      (fun h => by rw [hcell]; exact h), tc'⟩
  | release hpcPre hproc _ _ hcell =>
    exact port_sup_step hph tc hpc_ne (Or.inr hpcPre)
      (congrArg ProcState.pc hproc) (Or.inr rfl) hcell
  | grant hpcPre hproc _ hcell =>
    exact port_sup_step hph tc hpc_ne (Or.inl hpcPre)
      (congrArg ProcState.pc hproc) (Or.inl rfl) hcell
  | done hpcPre hproc _ hcell =>
    have hpcPost : pcAt t i = .rem := congrArg ProcState.pc hproc
    have ⟨tc', htok⟩ := token_preserved_non_restore tc hpc_ne
      (pc_ne_restore_of_eq hpcPre rfl) (pc_ne_restore_of_eq hpcPost rfl) (fun m => by rw [hcell])
    exact ⟨phase_bystander hph hpc_ne hmain_ne
      (by rw [hpcPre]; rfl) (by rw [hpcPost]; rfl)
      (by rw [hpcPre]; intro h; cases h) (by rw [hpcPost]; intro h; cases h)
      htok (fun h => ⟨by rw [hcell]; exact h, by rw [hpcPost]; rfl⟩)
      (fun h => by rw [hcell]; exact h), tc'⟩
  | rmw hready heffect _ =>
    exact rmw_phase_carrier hph tc hpc_ne hmain_ne (rmw_effect hready heffect)

/-- Closed-step preservation of `PhaseInv` and `TokenCarrierInv`. -/
theorem step_phase_carrier {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hreg : RegionAligned s) (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    PhaseInv t ∧ TokenCarrierInv t :=
  stepEffect_phase_carrier hph tc
    (fun _j hne => step_pc_ne st hne)
    (fun _j hne => step_main_ne st hne)
    (step_effect (hreg i) st)

/-- Projection adapters for standalone `RestorerUnique` and `RestorerCell` preservation. -/
theorem step_restorerUnique {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hreg : RegionAligned s) (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    RestorerUnique t :=
  (step_phase_carrier hreg hph tc st).2.restorerUnique

theorem step_restorerCell {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hreg : RegionAligned s) (hph : PhaseInv s) (tc : TokenCarrierInv s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    RestorerCell t :=
  (step_phase_carrier hreg hph tc st).2.restorerCell

/-- Combined closed-step preservation of `RegionAligned`, `PhaseInv`, and `TokenCarrierInv`. -/
theorem step_phase_bundle {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hb : PhaseBundle s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    PhaseBundle t :=
  let ⟨hph', tc'⟩ := step_phase_carrier hb.region hb.phase hb.carrier st
  ⟨step_region_aligned hb.region st, hph', tc'⟩

/-! ### Mutual Exclusion Corollary (Lynch Theorem 10.42 Safety) -/

theorem phase_crit_unique {n : Nat} {U : Collection (signature n)}
    {s : Config U} (hph : PhaseInv s) {p q : Fin n}
    (hp : pcAt s p = .inCrit) (hq : pcAt s q = .inCrit) :
    p = q := by
  have hpSup : (pcAt s p).isSup = true := by rw [hp]; rfl
  have hqSup : (pcAt s q).isSup = true := by rw [hq]; rfl
  cases hph with
  | idle _ hnoSup _ _ =>
    rw [hnoSup p] at hpSup; cases hpSup
  | soloSup sup _ hsupUniq _ _ _ =>
    exact (hsupUniq p hpSup).trans (hsupUniq q hqSup).symm
  | handoffPair sup _ _ _ hsupUniq _ _ _ _ =>
    exact (hsupUniq p hpSup).trans (hsupUniq q hqSup).symm
  | soloRecv _ hnoSup _ _ _ _ =>
    rw [hnoSup p] at hpSup; cases hpSup

theorem mutual_exclusion_of_phase {n : Nat} {U : Collection (signature n)}
    {s : Config U} (hreg : RegionAligned s) (hph : PhaseInv s) {p q : Fin n}
    (hp : regionAt U s p = .critical) (hq : regionAt U s q = .critical) :
    p = q :=
  phase_crit_unique hph
    (pc_eq_inCrit_of_region ((hreg p).symm.trans hp))
    (pc_eq_inCrit_of_region ((hreg q).symm.trans hq))

#print axioms rmw_phase_carrier
#print axioms step_region_aligned
#print axioms step_phase_carrier
#print axioms step_phase_bundle
#print axioms mutual_exclusion_of_phase

end DistributedAlgorithms.MutualExclusion.BufferMainME
