import DistributedAlgorithms.MutualExclusion.BufferMainME.Phase
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

variable {n : Nat}

/-! ### Generic Actor-Frame Finset & Arithmetic Helpers -/

private theorem finZero_val (n : Nat) : (finZero n).val = 0 := by
  simp [finZero]

theorem tokenInd_of_hasToken {U : Collection (signature n)} {s : Config U} {m : Msg}
    (h : hasToken s m) : tokenInd s m = 1 :=
  ite_eq_left h

theorem tokenInd_of_not_hasToken {U : Collection (signature n)} {s : Config U} {m : Msg}
    (h : ¬ hasToken s m) : tokenInd s m = 0 :=
  ite_eq_right h

theorem tokenInd_eq_of_iff {U : Collection (signature n)} {s t : Config U} {m : Msg}
    (h : hasToken t m ↔ hasToken s m) : tokenInd t m = tokenInd s m := by
  by_cases hs : hasToken s m
  · rw [tokenInd_of_hasToken (h.mpr hs), tokenInd_of_hasToken hs]
  · rw [tokenInd_of_not_hasToken (fun ht => hs (h.mp ht)), tokenInd_of_not_hasToken hs]

private def bufWeight : Msg → Nat
  | .enterMain | .incBuf => 1
  | _ => 0

private def mainWeight : Msg → Nat
  | .ackMain | .enterCrit | .incMain => 1
  | _ => 0

private theorem tokenInd_eq_one_of_iff_eq {U : Collection (signature n)} {s : Config U}
    {m : Msg} (h : ∀ x, hasToken s x ↔ x = m) :
    tokenInd s m = 1 :=
  tokenInd_of_hasToken ((h m).mpr rfl)

private theorem tokenInd_eq_zero_of_iff_eq {U : Collection (signature n)} {s : Config U}
    {m m' : Msg} (h : ∀ x, hasToken s x ↔ x = m) (hne : m' ≠ m) :
    tokenInd s m' = 0 :=
  tokenInd_of_not_hasToken (fun ht => hne ((h m').mp ht))

private theorem tokBuf_of_iff_eq {U : Collection (signature n)} {s : Config U} {m : Msg}
    (h : ∀ x, hasToken s x ↔ x = m) :
    tokenInd s .enterMain + tokenInd s .incBuf = bufWeight m := by
  cases m with
  | enterMain =>
    rw [tokenInd_eq_one_of_iff_eq h,
        tokenInd_eq_zero_of_iff_eq (m' := .incBuf) h (by intro heq; cases heq)]
    rfl
  | incBuf =>
    rw [tokenInd_eq_zero_of_iff_eq (m' := .enterMain) h (by intro heq; cases heq),
        tokenInd_eq_one_of_iff_eq h]
    rfl
  | _ =>
    rw [tokenInd_eq_zero_of_iff_eq (m' := .enterMain) h (by intro heq; cases heq),
        tokenInd_eq_zero_of_iff_eq (m' := .incBuf) h (by intro heq; cases heq)]
    rfl

private theorem tokMain_of_iff_eq {U : Collection (signature n)} {s : Config U} {m : Msg}
    (h : ∀ x, hasToken s x ↔ x = m) :
    tokenInd s .ackMain + tokenInd s .enterCrit + tokenInd s .incMain = mainWeight m := by
  cases m with
  | ackMain =>
    rw [tokenInd_eq_one_of_iff_eq h,
        tokenInd_eq_zero_of_iff_eq (m' := .enterCrit) h (by intro heq; cases heq),
        tokenInd_eq_zero_of_iff_eq (m' := .incMain) h (by intro heq; cases heq)]
    rfl
  | enterCrit =>
    rw [tokenInd_eq_zero_of_iff_eq (m' := .ackMain) h (by intro heq; cases heq),
        tokenInd_eq_one_of_iff_eq h,
        tokenInd_eq_zero_of_iff_eq (m' := .incMain) h (by intro heq; cases heq)]
    rfl
  | incMain =>
    rw [tokenInd_eq_zero_of_iff_eq (m' := .ackMain) h (by intro heq; cases heq),
        tokenInd_eq_zero_of_iff_eq (m' := .enterCrit) h (by intro heq; cases heq),
        tokenInd_eq_one_of_iff_eq h]
    rfl
  | _ =>
    rw [tokenInd_eq_zero_of_iff_eq (m' := .ackMain) h (by intro heq; cases heq),
        tokenInd_eq_zero_of_iff_eq (m' := .enterCrit) h (by intro heq; cases heq),
        tokenInd_eq_zero_of_iff_eq (m' := .incMain) h (by intro heq; cases heq)]
    rfl

private theorem tokBuf_of_noToken {U : Collection (signature n)} {s : Config U}
    (h : ∀ x, ¬ hasToken s x) :
    tokenInd s .enterMain + tokenInd s .incBuf = 0 := by
  rw [tokenInd_of_not_hasToken (h .enterMain), tokenInd_of_not_hasToken (h .incBuf)]

private theorem tokMain_of_noToken {U : Collection (signature n)} {s : Config U}
    (h : ∀ x, ¬ hasToken s x) :
    tokenInd s .ackMain + tokenInd s .enterCrit + tokenInd s .incMain = 0 := by
  rw [tokenInd_of_not_hasToken (h .ackMain), tokenInd_of_not_hasToken (h .enterCrit),
      tokenInd_of_not_hasToken (h .incMain)]

/-! ### Global Counter Definitions and Invariant -/

def sumBuf {U : Collection (signature n)} (s : Config U) : Nat :=
  ∑ i : Fin n, bufAt s i

def sumMain {U : Collection (signature n)} (s : Config U) : Nat :=
  ∑ i : Fin n, mainAt s i

def cntBuf {U : Collection (signature n)} (s : Config U) : Nat :=
  (Finset.univ.filter fun i : Fin n => pcAt s i = .buf).card

def cntRestore {U : Collection (signature n)} (s : Config U) : Nat :=
  (Finset.univ.filter fun i : Fin n => (pcAt s i).isRestore = true).card

def cntMain {U : Collection (signature n)} (s : Config U) : Nat :=
  (Finset.univ.filter fun i : Fin n => pcAt s i = .main).card

structure Inv {U : Collection (signature n)} (s : Config U) : Prop where
  zeroOffRole : ∀ i, (pcAt s i).isSup = false → pcAt s i ≠ .recvState →
    bufAt s i = 0 ∧ mainAt s i = 0
  bundle : PhaseBundle s
  bufCons :
    sumBuf s + cellCount s + tokenInd s .enterMain + tokenInd s .incBuf =
    cntBuf s + cntRestore s
  mainCons :
    sumMain s + tokenInd s .ackMain + tokenInd s .enterCrit + tokenInd s .incMain =
    cntMain s

private theorem exists_restore_of_isRestore_true {pc : PC} (h : pc.isRestore = true) :
    ∃ m : Msg, pc = .restore m := by
  cases pc with
  | restore m => exact ⟨m, rfl⟩
  | _ => simp [PC.isRestore] at h

theorem Inv.phase {U : Collection (signature n)} {s : Config U} (h : Inv s) : PhaseInv s :=
  h.bundle.phase

theorem Inv.carrier {U : Collection (signature n)} {s : Config U} (h : Inv s) :
    TokenCarrierInv s :=
  h.bundle.carrier

theorem Inv.restorerUnique {U : Collection (signature n)} {s : Config U} (h : Inv s) :
    ∀ p q, (pcAt s p).isRestore = true → (pcAt s q).isRestore = true → p = q := by
  intro p q hp hq
  obtain ⟨m₁, hm₁⟩ := exists_restore_of_isRestore_true hp
  obtain ⟨m₂, hm₂⟩ := exists_restore_of_isRestore_true hq
  have hu := h.bundle.carrier.restorerUnique
  first
  | exact hu p q hp hq
  | exact hu hp hq
  | exact hu p q m₁ m₂ hm₁ hm₂
  | exact hu p m₁ q m₂ hm₁ hm₂
  | exact hu p q m₁ hm₁ m₂ hm₂
  | exact hu p m₁ hm₁ q m₂ hm₂
  | exact hu hm₁ hm₂
  | exact hu p q ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
  | exact hu p ⟨m₁, hm₁⟩ q ⟨m₂, hm₂⟩
  | exact (hu p q m₁ m₂ hm₁ hm₂).1
  | exact (hu p m₁ q m₂ hm₁ hm₂).1
  | exact (hu hm₁ hm₂).1

theorem Inv.restorerCell {U : Collection (signature n)} {s : Config U} (h : Inv s) :
    ∀ p m, pcAt s p = .restore m → ∃ c, cellAt s = .count c :=
  fun _ _ hp => h.bundle.carrier.cell_is_count_of_restore h.bundle.phase hp

theorem Inv.regionSync {U : Collection (signature n)} {s : Config U} (h : Inv s) :
    ∀ i, regionAt U s i = (pcAt s i).region := by
  intro i
  have hi := h.bundle.region i
  first | exact hi | exact hi.symm

/-! ### Consequences Derived Directly from `Inv` (Before Step Preservation) -/

theorem exists_owner_of_cell_ne_idle {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) (hne : cellAt s ≠ .idle) :
    ∃ owner : Fin n, (pcAt s owner).isSup = true ∨ pcAt s owner = .recvState := by
  cases hinv.bundle.phase with
  | idle hcell _ _ _ => exact absurd hcell hne
  | soloSup sup hsup _ _ _ _ => exact ⟨sup, Or.inl hsup⟩
  | handoffPair sup _ _ hsup _ _ _ _ _ => exact ⟨sup, Or.inl hsup⟩
  | soloRecv recv _ hrecv _ _ _ => exact ⟨recv, Or.inr hrecv⟩

theorem no_overflow_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) {i : Fin n} {c : Fin (n + 1)}
    (hp : pcAt s i = .enter) (hcell : cellAt s = .count c) :
    c.val + 1 < n + 1 := by
  have hne : cellAt s ≠ .idle := by rw [hcell]; intro h; cases h
  obtain ⟨owner, hown⟩ := exists_owner_of_cell_ne_idle hinv hne
  have hio : i ≠ owner := by
    intro heq
    subst heq
    rcases hown with h1 | h2
    · simp [hp, PC.isSup] at h1
    · simp [hp] at h2
  have hdisj : ∀ j : Fin n, ¬ (pcAt s j = .buf ∧ (pcAt s j).isRestore = true) := by
    intro j ⟨h1, h2⟩
    simp [h1, PC.isRestore] at h2
  have hbi : pcAt s i ≠ .buf := by rw [hp]; intro h; cases h
  have hri : ¬ (pcAt s i).isRestore = true := by simp [hp, PC.isRestore]
  have hbo : pcAt s owner ≠ .buf := by
    rcases hown with h1 | h2
    · intro h; simp [h, PC.isSup] at h1
    · rw [h2]; intro h; cases h
  have hro : ¬ (pcAt s owner).isRestore = true := by
    rcases hown with h1 | h2
    · intro h; cases hpc : pcAt s owner <;> simp [hpc, PC.isSup, PC.isRestore] at h1 h
    · simp [h2, PC.isRestore]
  have hcard : cntBuf s + cntRestore s + 2 ≤ n :=
    card_filter_disjoint_add_two_le hdisj hio hbi hri hbo hro
  have hcc : cellCount s = c.val := by simp [cellCount, hcell]
  have hcons := hinv.bufCons
  omega

theorem enter_incSat_exact_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) {i : Fin n} {c : Fin (n + 1)}
    (hp : pcAt s i = .enter) (hcell : cellAt s = .count c) :
    (incSat c).val = c.val + 1 :=
  incSat_val (no_overflow_of_inv hinv hp hcell)

theorem idle_no_cohorts_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) (hcell : cellAt s = .idle) :
    (∀ p, pcAt s p ≠ .buf) ∧ (∀ p, pcAt s p ≠ .main) := by
  have ⟨hsup, hrecv, hrest⟩ :
      (∀ p, (pcAt s p).isSup = false) ∧
      (∀ p, pcAt s p ≠ .recvState) ∧
      (∀ p, (pcAt s p).isRestore = false) := by
    cases hinv.bundle.phase with
    | idle _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
    | soloSup _ _ _ _ hne _ => exact absurd hcell hne
    | handoffPair _ _ _ _ _ _ _ hne _ => exact absurd hcell hne
    | soloRecv _ _ _ _ hne _ => exact absurd hcell hne
  have hzero : ∀ p, bufAt s p = 0 ∧ mainAt s p = 0 :=
    fun p => hinv.zeroOffRole p (hsup p) (hrecv p)
  have hsb : sumBuf s = 0 := Finset.sum_eq_zero fun p _ => (hzero p).1
  have hsm : sumMain s = 0 := Finset.sum_eq_zero fun p _ => (hzero p).2
  have hcc : cellCount s = 0 := by simp [cellCount, hcell]
  have hnt : ∀ m, ¬ hasToken s m := by
    intro m h
    rcases h with hc | ⟨p, hp⟩
    · rw [hcell] at hc; cases hc
    · exact pc_ne_restore_of_isRestore_false (hrest p) m hp
  have htb := tokBuf_of_noToken hnt
  have htm := tokMain_of_noToken hnt
  have hcb : cntBuf s = 0 := by have := hinv.bufCons; omega
  have hcm : cntMain s = 0 := by have := hinv.mainCons; omega
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpos : 0 < cntBuf s := card_filter_pos_of_mem hp
    omega
  · intro p hp
    have hpos : 0 < cntMain s := card_filter_pos_of_mem hp
    omega

theorem no_buf_of_idle {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) (hcell : cellAt s = .idle) (p : Fin n) :
    pcAt s p ≠ .buf :=
  (idle_no_cohorts_of_inv hinv hcell).1 p

theorem no_main_of_idle {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) (hcell : cellAt s = .idle) (p : Fin n) :
    pcAt s p ≠ .main :=
  (idle_no_cohorts_of_inv hinv hcell).2 p

theorem mutual_exclusion_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) {p q : Fin n}
    (hp : regionAt U s p = .critical) (hq : regionAt U s q = .critical) :
    p = q :=
  mutual_exclusion_of_phase hinv.bundle.region hinv.bundle.phase hp hq

/-! ### Initial-State Invariant -/

theorem inv_init {U : Collection (signature n)} {s : Config U}
    (hinit : (closed (machine n) U).initial s) : Inv s := by
  have hproc : ∀ i, procAt s i = initProc := hinit.1.1
  have hpc : ∀ i, pcAt s i = .rem := fun i => congrArg ProcState.pc (hproc i)
  have hbuf : ∀ i, bufAt s i = 0 := fun i => congrArg ProcState.buf (hproc i)
  have hmain : ∀ i, mainAt s i = 0 := fun i => congrArg ProcState.main (hproc i)
  have hcell : cellAt s = .idle := hinit.1.2 .cell
  have hnt : ∀ m, ¬ hasToken s m := by
    intro m h
    rcases h with hc | ⟨i, hi⟩
    · rw [hcell] at hc; cases hc
    · rw [hpc i] at hi; cases hi
  have hreg : RegionAligned s := by
    intro i
    have hi : regionAt U s i = .remainder := U.remainder (hinit.2 i)
    simp [hpc i, PC.region, hi]
  have hph : PhaseInv s :=
    .idle hcell
      (fun p => by simp [hpc p, PC.isSup])
      (fun p => by simp [hpc p])
      (fun p => by simp [hpc p, PC.isRestore])
  have htc : TokenCarrierInv s :=
    ⟨by simp [RestorerUnique, hpc, PC.isRestore],
     by simp [RestorerCell, hpc, hcell, PC.isRestore]⟩
  refine ⟨fun i _ _ => ⟨hbuf i, hmain i⟩, ⟨hreg, hph, htc⟩, ?_, ?_⟩
  · have hsb : sumBuf s = 0 := Finset.sum_eq_zero fun i _ => hbuf i
    have hcc : cellCount s = 0 := by simp [cellCount, hcell]
    have hcb : cntBuf s = 0 := by simp [cntBuf, hpc]
    have hcr : cntRestore s = 0 := by simp [cntRestore, hpc, PC.isRestore]
    rw [hsb, hcc, tokenInd_of_not_hasToken (hnt .enterMain),
        tokenInd_of_not_hasToken (hnt .incBuf), hcb, hcr]
  · have hsm : sumMain s = 0 := Finset.sum_eq_zero fun i _ => hmain i
    have hcm : cntMain s = 0 := by simp [cntMain, hpc]
    rw [hsm, tokenInd_of_not_hasToken (hnt .ackMain),
        tokenInd_of_not_hasToken (hnt .enterCrit),
        tokenInd_of_not_hasToken (hnt .incMain), hcm]

/-! ### Phase Extraction & Step-Preservation Helpers -/

private theorem isSup_or_recv_of_canAbsorb {pc : PC} (h : pc.canAbsorb = true) :
    pc.isSup = true ∨ pc = .recvState := by
  cases pc <;> simp [PC.canAbsorb, PC.isSup] at h ⊢

private theorem noToken_of_supCheck {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (hph : PhaseInv s) (hpc : pcAt s i = .supCheck) :
    ∀ m', ¬ hasToken s m' := by
  cases hph with
  | idle _ hsup _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this
  | soloSup sup _ huniq _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [SoloSupToken, hpc] at htok
    first | exact htok | exact htok.1 | exact htok.2
          | exact htok.1.1 | exact htok.1.2 | exact htok.2.1 | exact htok.2.2
  | handoffPair sup _ _ _ huniq _ _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [HandoffToken, hpc] at htok
  | soloRecv _ hsup _ _ _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this

private theorem noToken_of_supDrain {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (hph : PhaseInv s) (hpc : pcAt s i = .supDrain) :
    ∀ m', ¬ hasToken s m' := by
  cases hph with
  | idle _ hsup _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this
  | soloSup sup _ huniq _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [SoloSupToken, hpc] at htok
    first | exact htok | exact htok.1 | exact htok.2
          | exact htok.1.1 | exact htok.1.2 | exact htok.2.1 | exact htok.2.2
  | handoffPair sup _ _ _ huniq _ _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [HandoffToken, hpc] at htok
  | soloRecv _ hsup _ _ _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this

private theorem posMain_of_supDrain {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (hph : PhaseInv s) (hpc : pcAt s i = .supDrain) :
    0 < mainAt s i := by
  cases hph with
  | idle _ hsup _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this
  | soloSup sup _ huniq _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [SoloSupToken, hpc] at htok
    dsimp [mainAt] at *
    first
    | omega
    | (have := htok.1; omega)
    | (have := htok.2; omega)
    | (have := htok.1.1; omega)
    | (have := htok.1.2; omega)
    | (have := htok.2.1; omega)
    | (have := htok.2.2; omega)
  | handoffPair sup _ _ _ huniq _ _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [HandoffToken, hpc] at htok
  | soloRecv _ hsup _ _ _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this

private theorem noToken_of_supSend {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (hph : PhaseInv s) (hpc : pcAt s i = .supSend) :
    ∀ m', ¬ hasToken s m' := by
  cases hph with
  | idle _ hsup _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this
  | soloSup sup _ huniq _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [SoloSupToken, hpc] at htok
  | handoffPair sup _ _ _ huniq _ _ _ htok =>
    have hi : i = sup := huniq i (by simp [hpc, PC.isSup])
    subst hi
    simp [HandoffToken, hpc] at htok
    first | exact htok | exact htok.1 | exact htok.2
          | exact htok.1.1 | exact htok.1.2 | exact htok.2.1 | exact htok.2.2
  | soloRecv _ hsup _ _ _ _ =>
    have := hsup i; simp [hpc, PC.isSup] at this

private theorem zeroOffRole_step {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    (hzero : ∀ j, (pcAt s j).isSup = false → pcAt s j ≠ .recvState →
      bufAt s j = 0 ∧ mainAt s j = 0)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (hi : (pcAt t i).isSup = false → pcAt t i ≠ .recvState →
      bufAt t i = 0 ∧ mainAt t i = 0) :
    ∀ j, (pcAt t j).isSup = false → pcAt t j ≠ .recvState →
      bufAt t j = 0 ∧ mainAt t j = 0 := by
  intro j hsup hrecv
  by_cases hji : j = i
  · subst hji; exact hi hsup hrecv
  · have hp := hproc_ne j hji
    have hpc : pcAt t j = pcAt s j := congrArg ProcState.pc hp
    have hbuf : bufAt t j = bufAt s j := congrArg ProcState.buf hp
    have hmain : mainAt t j = mainAt s j := congrArg ProcState.main hp
    rw [hbuf, hmain]
    exact hzero j (by rwa [← hpc]) (by rwa [← hpc])

private theorem bufCons_step {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    (hcons : sumBuf s + cellCount s + tokenInd s .enterMain + tokenInd s .incBuf =
             cntBuf s + cntRestore s)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (hbal :
      bufAt t i + cellCount t + tokenInd t .enterMain + tokenInd t .incBuf +
        ((if pcAt s i = .buf then 1 else 0) + (if (pcAt s i).isRestore = true then 1 else 0)) =
      bufAt s i + cellCount s + tokenInd s .enterMain + tokenInd s .incBuf +
        ((if pcAt t i = .buf then 1 else 0) + (if (pcAt t i).isRestore = true then 1 else 0))) :
    sumBuf t + cellCount t + tokenInd t .enterMain + tokenInd t .incBuf =
    cntBuf t + cntRestore t := by
  have hsb : sumBuf t + bufAt s i = sumBuf s + bufAt t i :=
    sum_eq_of_eq_ne fun j hj => congrArg ProcState.buf (hproc_ne j hj)
  have hcb : cntBuf t + (if pcAt s i = .buf then 1 else 0) =
             cntBuf s + (if pcAt t i = .buf then 1 else 0) :=
    card_filter_eq_of_eq_ne (i := i) (p := fun j => pcAt s j = .buf) (q := fun j => pcAt t j = .buf) fun j hj => by
      have hpc : pcAt t j = pcAt s j := congrArg ProcState.pc (hproc_ne j hj)
      rw [hpc]
  have hcr : cntRestore t + (if (pcAt s i).isRestore = true then 1 else 0) =
             cntRestore s + (if (pcAt t i).isRestore = true then 1 else 0) :=
    card_filter_eq_of_eq_ne (i := i) (p := fun j => (pcAt s j).isRestore = true) (q := fun j => (pcAt t j).isRestore = true) fun j hj => by
      have hpc : pcAt t j = pcAt s j := congrArg ProcState.pc (hproc_ne j hj)
      rw [hpc]
  omega

private theorem mainCons_step {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    (hcons : sumMain s + tokenInd s .ackMain + tokenInd s .enterCrit + tokenInd s .incMain =
             cntMain s)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (hbal :
      mainAt t i + tokenInd t .ackMain + tokenInd t .enterCrit + tokenInd t .incMain +
        (if pcAt s i = .main then 1 else 0) =
      mainAt s i + tokenInd s .ackMain + tokenInd s .enterCrit + tokenInd s .incMain +
        (if pcAt t i = .main then 1 else 0)) :
    sumMain t + tokenInd t .ackMain + tokenInd t .enterCrit + tokenInd t .incMain =
    cntMain t := by
  have hsm : sumMain t + mainAt s i = sumMain s + mainAt t i :=
    sum_eq_of_eq_ne fun j hj => congrArg ProcState.main (hproc_ne j hj)
  have hcm : cntMain t + (if pcAt s i = .main then 1 else 0) =
             cntMain s + (if pcAt t i = .main then 1 else 0) :=
    card_filter_eq_of_eq_ne (i := i) (p := fun j => pcAt s j = .main) (q := fun j => pcAt t j = .main) fun j hj => by
      have hpc : pcAt t j = pcAt s j := congrArg ProcState.pc (hproc_ne j hj)
      rw [hpc]
  omega

private theorem inv_step_tokEq {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    (hinv : Inv s)
    (hbundle_t : PhaseBundle t)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (htok_eq : ∀ m, hasToken t m ↔ hasToken s m)
    (hzero_i : (pcAt t i).isSup = false → pcAt t i ≠ .recvState →
      bufAt t i = 0 ∧ mainAt t i = 0)
    (hbuf_bal :
      bufAt t i + cellCount t +
        ((if pcAt s i = .buf then 1 else 0) + (if (pcAt s i).isRestore = true then 1 else 0)) =
      bufAt s i + cellCount s +
        ((if pcAt t i = .buf then 1 else 0) + (if (pcAt t i).isRestore = true then 1 else 0)))
    (hmain_bal :
      mainAt t i + (if pcAt s i = .main then 1 else 0) =
      mainAt s i + (if pcAt t i = .main then 1 else 0)) :
    Inv t := by
  refine ⟨zeroOffRole_step hinv.zeroOffRole hproc_ne hzero_i, hbundle_t, ?_, ?_⟩
  · refine bufCons_step hinv.bufCons hproc_ne ?_
    have h1 := tokenInd_eq_of_iff (htok_eq .enterMain)
    have h2 := tokenInd_eq_of_iff (htok_eq .incBuf)
    omega
  · refine mainCons_step hinv.mainCons hproc_ne ?_
    have h1 := tokenInd_eq_of_iff (htok_eq .ackMain)
    have h2 := tokenInd_eq_of_iff (htok_eq .enterCrit)
    have h3 := tokenInd_eq_of_iff (htok_eq .incMain)
    omega

private theorem inv_step_replace {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    {pcPre pcPost : PC} {mPre mPost : Msg} {bufPost mainPost : Nat}
    (hinv : Inv s)
    (hbundle_t : PhaseBundle t)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (d : RMWDelta s t i pcPre (.msg mPre) pcPost bufPost mainPost (.msg mPost))
    (hpost_nr : ∀ m, pcPost ≠ .restore m)
    (hzero_i : pcPost.isSup = false → pcPost ≠ .recvState → bufPost = 0 ∧ mainPost = 0)
    (hbuf_bal :
      bufPost + bufWeight mPost +
        ((if pcPre = .buf then 1 else 0) + (if pcPre.isRestore = true then 1 else 0)) =
      bufAt s i + bufWeight mPre +
        ((if pcPost = .buf then 1 else 0) + (if pcPost.isRestore = true then 1 else 0)))
    (hmain_bal :
      mainPost + mainWeight mPost + (if pcPre = .main then 1 else 0) =
      mainAt s i + mainWeight mPre + (if pcPost = .main then 1 else 0)) :
    Inv t := by
  have hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j :=
    fun j hj => congrArg ProcState.pc (hproc_ne j hj)
  have htok_s : ∀ m', hasToken s m' ↔ m' = mPre :=
    hinv.bundle.carrier.hasToken_iff_of_cell d.cellPreEq
  have htok_t : ∀ m', hasToken t m' ↔ m' = mPost :=
    (token_replaced hinv.bundle.carrier hpc_ne d.cellPreEq
      (fun m => by rw [d.pcPostEq]; exact hpost_nr m) d.cellPostEq).2
  have hcc_s : cellCount s = 0 := by simp [cellCount, d.cellPreEq]
  have hcc_t : cellCount t = 0 := by simp [cellCount, d.cellPostEq]
  have htb_s := tokBuf_of_iff_eq htok_s
  have htb_t := tokBuf_of_iff_eq htok_t
  have htm_s := tokMain_of_iff_eq htok_s
  have htm_t := tokMain_of_iff_eq htok_t
  refine ⟨zeroOffRole_step hinv.zeroOffRole hproc_ne (by
    rw [d.pcPostEq, d.bufPostEq, d.mainPostEq]; exact hzero_i), hbundle_t, ?_, ?_⟩
  · refine bufCons_step hinv.bufCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.bufPostEq, hcc_s, hcc_t]
    omega
  · refine mainCons_step hinv.mainCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.mainPostEq]
    omega

private theorem inv_step_mint {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    {pcPre pcPost : PC} {c : Fin (n + 1)} {mPost : Msg} {bufPost mainPost : Nat}
    (hinv : Inv s)
    (hbundle_t : PhaseBundle t)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (d : RMWDelta s t i pcPre (.count c) pcPost bufPost mainPost (.msg mPost))
    (hc0 : c.val = 0)
    (hnoTok : ∀ m', ¬ hasToken s m')
    (hpost_nr : ∀ m, pcPost ≠ .restore m)
    (hzero_i : pcPost.isSup = false → pcPost ≠ .recvState → bufPost = 0 ∧ mainPost = 0)
    (hbuf_bal :
      bufPost + bufWeight mPost +
        ((if pcPre = .buf then 1 else 0) + (if pcPre.isRestore = true then 1 else 0)) =
      bufAt s i +
        ((if pcPost = .buf then 1 else 0) + (if pcPost.isRestore = true then 1 else 0)))
    (hmain_bal :
      mainPost + mainWeight mPost + (if pcPre = .main then 1 else 0) =
      mainAt s i + (if pcPost = .main then 1 else 0)) :
    Inv t := by
  have hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j :=
    fun j hj => congrArg ProcState.pc (hproc_ne j hj)
  have htok_t : ∀ m', hasToken t m' ↔ m' = mPost :=
    (token_minted hnoTok hpc_ne
      (fun m => by rw [d.pcPostEq]; exact hpost_nr m) d.cellPostEq).2
  have hcc_s : cellCount s = 0 := by simp [cellCount, d.cellPreEq, hc0]
  have hcc_t : cellCount t = 0 := by simp [cellCount, d.cellPostEq]
  have htb_s := tokBuf_of_noToken hnoTok
  have htb_t := tokBuf_of_iff_eq htok_t
  have htm_s := tokMain_of_noToken hnoTok
  have htm_t := tokMain_of_iff_eq htok_t
  refine ⟨zeroOffRole_step hinv.zeroOffRole hproc_ne (by
    rw [d.pcPostEq, d.bufPostEq, d.mainPostEq]; exact hzero_i), hbundle_t, ?_, ?_⟩
  · refine bufCons_step hinv.bufCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.bufPostEq, hcc_s, hcc_t]
    omega
  · refine mainCons_step hinv.mainCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.mainPostEq]
    omega

private theorem inv_step_remove {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    {pcPre pcPost : PC} {mPre : Msg} {bufPost mainPost : Nat}
    (hinv : Inv s)
    (hbundle_t : PhaseBundle t)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (d : RMWDelta s t i pcPre (.msg mPre) pcPost bufPost mainPost (.count (finZero n)))
    (hpost_nr : ∀ m, pcPost ≠ .restore m)
    (hzero_i : pcPost.isSup = false → pcPost ≠ .recvState → bufPost = 0 ∧ mainPost = 0)
    (hbuf_bal :
      bufPost +
        ((if pcPre = .buf then 1 else 0) + (if pcPre.isRestore = true then 1 else 0)) =
      bufAt s i + bufWeight mPre +
        ((if pcPost = .buf then 1 else 0) + (if pcPost.isRestore = true then 1 else 0)))
    (hmain_bal :
      mainPost + (if pcPre = .main then 1 else 0) =
      mainAt s i + mainWeight mPre + (if pcPost = .main then 1 else 0)) :
    Inv t := by
  have hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j :=
    fun j hj => congrArg ProcState.pc (hproc_ne j hj)
  have htok_s : ∀ m', hasToken s m' ↔ m' = mPre :=
    hinv.bundle.carrier.hasToken_iff_of_cell d.cellPreEq
  have hnoTok_t : ∀ m', ¬ hasToken t m' :=
    (token_removed hinv.bundle.carrier hpc_ne d.cellPreEq
      (fun m => by rw [d.pcPostEq]; exact hpost_nr m)
      (fun m' h => by rw [d.cellPostEq] at h; cases h)).2
  have hcc_s : cellCount s = 0 := by simp [cellCount, d.cellPreEq]
  have hcc_t : cellCount t = 0 := by simp [cellCount, d.cellPostEq, finZero_val]
  have htb_s := tokBuf_of_iff_eq htok_s
  have htb_t := tokBuf_of_noToken hnoTok_t
  have htm_s := tokMain_of_iff_eq htok_s
  have htm_t := tokMain_of_noToken hnoTok_t
  refine ⟨zeroOffRole_step hinv.zeroOffRole hproc_ne (by
    rw [d.pcPostEq, d.bufPostEq, d.mainPostEq]; exact hzero_i), hbundle_t, ?_, ?_⟩
  · refine bufCons_step hinv.bufCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.bufPostEq, hcc_s, hcc_t]
    omega
  · refine mainCons_step hinv.mainCons hproc_ne ?_
    rw [d.pcPreEq, d.pcPostEq, d.mainPostEq]
    omega

private theorem inv_step_rmw {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    (hinv : Inv s)
    (hbundle_t : PhaseBundle t)
    (hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j)
    (heff : RMWEffect s t i) :
    Inv t := by
  have hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j :=
    fun j hj => congrArg ProcState.pc (hproc_ne j hj)
  cases heff with
  | enterIdle d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [d.pcPreEq] at h; cases h)
      (fun m h => by rw [d.pcPostEq] at h; cases h)
      (fun m => by rw [d.cellPreEq, d.cellPostEq]; simp)).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun hsup _ => by simp [d.pcPostEq, PC.isSup] at hsup)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, finZero_val, PC.isRestore, hzi.1])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq, hzi.2])
  | enterCount c d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    have hinc : (incSat c).val = c.val + 1 :=
      enter_incSat_exact_of_inv hinv d.pcPreEq d.cellPreEq
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [d.pcPreEq] at h; cases h)
      (fun m h => by rw [d.pcPostEq] at h; cases h)
      (fun m => by rw [d.cellPreEq, d.cellPostEq]; simp)).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨d.bufPostEq, d.mainPostEq⟩)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, PC.isRestore, hzi.1, hinc])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq, hzi.2])
  | enterMsg m d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    have h1 : (finOneSat n).val = 1 :=
      finOneSat_val (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    have htok := (token_capture hinv.bundle.carrier hpc_ne d.cellPreEq d.pcPostEq
      (fun m' h => by rw [d.cellPostEq] at h; cases h)).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨d.bufPostEq, d.mainPostEq⟩)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, PC.isRestore, hzi.1, h1])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq, hzi.2])
  | restore m c hc0 d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    have htok := (token_restore hinv.bundle.carrier hpc_ne d.pcPreEq
      (fun m' h => by rw [d.pcPostEq] at h; cases h) d.cellPostEq).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨d.bufPostEq, d.mainPostEq⟩)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, PC.isRestore, hzi.1, hc0])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq, hzi.2])
  | bufEnterMain d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    exact inv_step_replace hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun _ _ => ⟨rfl, rfl⟩)
      (by simp [bufWeight, PC.isRestore, hzi.1])
      (by simp [mainWeight, hzi.2])
  | mainEnterCrit d =>
    have hzi := hinv.zeroOffRole i (by simp [d.pcPreEq, PC.isSup]) (by simp [d.pcPreEq])
    exact inv_step_replace hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun _ hrecv => absurd rfl hrecv)
      (by simp [bufWeight, PC.isRestore, hzi.1])
      (by simp [mainWeight, hzi.2])
  | absorb pc c hcan _ d =>
    have hpc_all : ∀ j, pcAt t j = pcAt s j := fun j => by
      by_cases hj : j = i
      · subst hj; rw [d.pcPostEq, d.pcPreEq]
      · exact hpc_ne j hj
    have htok := (token_preserved_same_pc hinv.bundle.carrier hpc_all
      (fun m => by rw [d.cellPreEq, d.cellPostEq]; simp)).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun hsup hrecv => by
        rcases isSup_or_recv_of_canAbsorb hcan with hs | hr
        · rw [d.pcPostEq] at hsup; rw [hs] at hsup; cases hsup
        · rw [d.pcPostEq] at hrecv; exact absurd hr hrecv)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, finZero_val])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq])
  | recvIncMain d =>
    exact inv_step_replace hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun _ hrecv => absurd rfl hrecv)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | recvIncBuf d =>
    exact inv_step_replace hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun _ hrecv => absurd rfl hrecv)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | recvHandoffDone d =>
    exact inv_step_remove hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | supCheckEnterCrit c hc0 hmpos d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supCheck hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight] <;> omega)
  | supCheckEnterMain c hc0 hm0 hbpos d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supCheck hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore] <;> omega)
      (by simp [mainWeight, hm0])
  | supCheckIdle c hc0 hm0 hb0 d =>
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [d.pcPreEq] at h; cases h)
      (fun m h => by rw [d.pcPostEq] at h; cases h)
      (fun m => by rw [d.cellPreEq, d.cellPostEq]; simp)).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨d.bufPostEq, d.mainPostEq⟩)
      (by simp [d.pcPreEq, d.pcPostEq, d.bufPostEq, d.cellPreEq, d.cellPostEq,
                cellCount, PC.isRestore, hc0, hb0])
      (by simp [d.pcPreEq, d.pcPostEq, d.mainPostEq, hm0])
  | supDrainEnterMain c hc0 hbpos d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supDrain hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore] <;> omega)
      (by simp [mainWeight])
  | supDrainEnterCrit c hc0 hb0 d =>
    have hmpos : 0 < mainAt s i := posMain_of_supDrain hinv.bundle.phase d.pcPreEq
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supDrain hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore, hb0])
      (by simp [mainWeight] <;> omega)
  | supWaitAckMainAck d =>
    exact inv_step_remove hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | supWaitAckCritAck d =>
    exact inv_step_remove hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | supSendIncMain c hc0 hmpos d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supSend hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight] <;> omega)
  | supSendIncBuf c hc0 hm0 hbpos d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supSend hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore] <;> omega)
      (by simp [mainWeight, hm0])
  | supSendHandoffDone c hc0 hm0 hb0 d =>
    exact inv_step_mint hinv hbundle_t hproc_ne d hc0
      (noToken_of_supSend hinv.bundle.phase d.pcPreEq)
      (fun _ h => by cases h)
      (fun _ _ => ⟨rfl, rfl⟩)
      (by simp [bufWeight, PC.isRestore, hb0])
      (by simp [mainWeight, hm0])
  | supWaitAckXferAck d =>
    exact inv_step_remove hinv hbundle_t hproc_ne d
      (fun _ h => by cases h)
      (fun hsup _ => by simp [PC.isSup] at hsup)
      (by simp [bufWeight, PC.isRestore])
      (by simp [mainWeight])
  | spin hspin =>
    have hpc_all : ∀ j, pcAt t j = pcAt s j := fun j => by
      by_cases hj : j = i
      · subst hj; exact hspin.pcEq
      · exact hpc_ne j hj
    have htok := (token_preserved_same_pc hinv.bundle.carrier hpc_all
      (fun m => by rw [hspin.cellEq])).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun hsup hrecv => by
        rw [hspin.pcEq] at hsup hrecv
        rw [hspin.bufEq, hspin.mainEq]
        exact hinv.zeroOffRole i hsup hrecv)
      (by simp [hspin.pcEq, hspin.bufEq, cellCount, hspin.cellEq])
      (by simp [hspin.pcEq, hspin.mainEq])

/-! ### Closed-Step Preservation & Reachability -/

theorem inv_step {U : Collection (signature n)} {s t : Config U} {a}
    (hinv : Inv s) (st : (closed (machine n) U).step s a t) : Inv t := by
  rcases a with ⟨i, op⟩
  have hbundle_t : PhaseBundle t := step_phase_bundle hinv.bundle st
  have hproc_ne : ∀ j, j ≠ i → procAt t j = procAt s j :=
    fun j hj => step_proc_ne st hj
  have hpc_ne : ∀ j, j ≠ i → pcAt t j = pcAt s j :=
    fun j hj => step_pc_ne st hj
  cases step_effect (hinv.bundle.region i) st with
  | tryEntry hpc hproc _ _ hcell =>
    have hzi := hinv.zeroOffRole i (by simp [hpc, PC.isSup]) (by simp [hpc])
    have hpc_t : pcAt t i = .enter := congrArg ProcState.pc hproc
    have hbuf_t : bufAt t i = 0 := congrArg ProcState.buf hproc
    have hmain_t : mainAt t i = 0 := congrArg ProcState.main hproc
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [hpc] at h; cases h)
      (fun m h => by rw [hpc_t] at h; cases h)
      (fun m => by rw [hcell])).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨hbuf_t, hmain_t⟩)
      (by simp [hpc, hpc_t, hbuf_t, cellCount, hcell, PC.isRestore, hzi.1])
      (by simp [hpc, hpc_t, hmain_t, hzi.2])
  | release hpc hproc _ _ hcell =>
    have hpc_t : pcAt t i = .supCheck := congrArg ProcState.pc hproc
    have hbuf_t : bufAt t i = bufAt s i := by
      change (procAt t i).buf = bufAt s i
      rw [hproc]
    have hmain_t : mainAt t i = mainAt s i := by
      change (procAt t i).main = mainAt s i
      rw [hproc]
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [hpc] at h; cases h)
      (fun m h => by rw [hpc_t] at h; cases h)
      (fun m => by rw [hcell])).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun hsup _ => by simp [hpc_t, PC.isSup] at hsup)
      (by simp [hpc, hpc_t, hbuf_t, cellCount, hcell, PC.isRestore])
      (by simp [hpc, hpc_t, hmain_t])
  | grant hpc hproc _ hcell =>
    have hpc_t : pcAt t i = .inCrit := congrArg ProcState.pc hproc
    have hbuf_t : bufAt t i = bufAt s i := by
      change (procAt t i).buf = bufAt s i
      rw [hproc]
    have hmain_t : mainAt t i = mainAt s i := by
      change (procAt t i).main = mainAt s i
      rw [hproc]
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [hpc] at h; cases h)
      (fun m h => by rw [hpc_t] at h; cases h)
      (fun m => by rw [hcell])).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun hsup _ => by simp [hpc_t, PC.isSup] at hsup)
      (by simp [hpc, hpc_t, hbuf_t, cellCount, hcell, PC.isRestore])
      (by simp [hpc, hpc_t, hmain_t])
  | done hpc hproc _ hcell =>
    have hzi := hinv.zeroOffRole i (by simp [hpc, PC.isSup]) (by simp [hpc])
    have hpc_t : pcAt t i = .rem := congrArg ProcState.pc hproc
    have hbuf_t : bufAt t i = 0 := congrArg ProcState.buf hproc
    have hmain_t : mainAt t i = 0 := congrArg ProcState.main hproc
    have htok := (token_preserved_non_restore hinv.bundle.carrier hpc_ne
      (fun m h => by rw [hpc] at h; cases h)
      (fun m h => by rw [hpc_t] at h; cases h)
      (fun m => by rw [hcell])).2
    exact inv_step_tokEq hinv hbundle_t hproc_ne htok
      (fun _ _ => ⟨hbuf_t, hmain_t⟩)
      (by simp [hpc, hpc_t, hbuf_t, cellCount, hcell, PC.isRestore, hzi.1])
      (by simp [hpc, hpc_t, hmain_t, hzi.2])
  | rmw hready heff hreg =>
    exact inv_step_rmw hinv hbundle_t hproc_ne (rmw_effect_of_step (.rmw hready heff hreg))

theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach

theorem path_inv {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (k : Nat) : Inv (r.stateAt k) :=
  inv_of_reachable (run.reachable_at k)

/-- Physical cell-counter overflow never occurs on any reachable arrival transition. -/
theorem no_overflow {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) {i : Fin n} {c : Fin (n + 1)}
    (hp : pcAt s i = .enter) (hcell : cellAt s = .count c) :
    c.val + 1 < n + 1 :=
  no_overflow_of_inv (inv_of_reachable reach) hp hcell

/-- On every reachable `enter` reading `count c`, `incSat c` increments by exactly `+1`. -/
theorem enter_incSat_exact {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) {i : Fin n} {c : Fin (n + 1)}
    (hp : pcAt s i = .enter) (hcell : cellAt s = .count c) :
    (incSat c).val = c.val + 1 :=
  enter_incSat_exact_of_inv (inv_of_reachable reach) hp hcell

/-- In any reachable idle state, no process resides in `.buf` or `.main`. -/
theorem idle_no_cohorts {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) (hcell : cellAt s = .idle) :
    (∀ p, pcAt s p ≠ .buf) ∧ (∀ p, pcAt s p ≠ .main) :=
  idle_no_cohorts_of_inv (inv_of_reachable reach) hcell

/-- Mutual exclusion holds on every reachable configuration. -/
theorem mutual_exclusion {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) {p q : Fin n}
    (hp : regionAt U s p = .critical) (hq : regionAt U s q = .critical) :
    p = q :=
  mutual_exclusion_of_inv (inv_of_reachable reach) hp hq

#print axioms inv_of_reachable
#print axioms no_overflow
#print axioms mutual_exclusion

end DistributedAlgorithms.MutualExclusion.BufferMainME
