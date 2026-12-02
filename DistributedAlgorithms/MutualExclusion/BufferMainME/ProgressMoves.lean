import DistributedAlgorithms.MutualExclusion.BufferMainME.ProgressFrames

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-- An enabled actor whose controlled step changes its local state or the cell. -/
def CanAdvance {U : Collection (signature n)} (s : Config U) (i : Fin n) : Prop :=
  pcAt s i = .emitCrit ∨ pcAt s i = .emitRem ∨
    ((pcAt s i).rmwReady = true ∧
      (rmwStep (procAt s i) (cellAt s)).2 ≠ cellAt s)

theorem CanAdvance.enabled {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (h : CanAdvance s i) : Enabled (machine n) U s i := by
  apply enabled_iff_active.mpr
  rcases h with hp | hp | ⟨ready, _⟩
  · simp [hp, PC.region, Active]
  · simp [hp, PC.region, Active]
  · cases hp : pcAt s i <;> simp [hp, PC.region, PC.rmwReady, Active] at ready ⊢

theorem CanAdvance.changes {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (inv : Inv s) (h : CanAdvance s i)
    (step : (closed (machine n) U).step s ⟨i, op⟩ t) (owned : processOp op = true) :
    procAt t i ≠ procAt s i ∨ cellAt t ≠ cellAt s := by
  cases step_effect (inv.regionSync i) step with
  | tryEntry | release => simp [processOp] at owned
  | grant hp post _ _ | done hp post _ _ =>
    left
    intro same
    have e := congrArg ProcState.pc (same.symm.trans post)
    change pcAt s i = _ at e
    rw [hp] at e
    cases e
  | rmw ready raw _ =>
    right
    rcases h with hp | hp | h
    · simp [hp, PC.rmwReady] at ready
    · simp [hp, PC.rmwReady] at ready
    · have effect : cellAt t = (rmwStep (procAt s i) (cellAt s)).2 := congrArg Prod.snd raw
      rw [effect]
      exact h.2

private theorem quiet_token_cell {U : Collection (signature n)} {s : Config U}
    {m : Msg} (noRestore : ∀ i, (pcAt s i).isRestore = false) (tok : hasToken s m) :
    cellAt s = .msg m := by
  rcases tok with ht | ⟨j, hj⟩
  · exact ht
  · exact (pc_ne_restore_of_isRestore_false (noRestore j) m hj).elim

private theorem quiet_empty_cell {U : Collection (signature n)} {s : Config U}
    (zero : cellCount s = 0) (live : cellAt s ≠ .idle) (none : ∀ m, ¬ hasToken s m) :
    cellAt s = .count (finZero n) := by
  cases h : cellAt s with
  | idle => exact (live h).elim
  | msg m => exact (none m (Or.inl h)).elim
  | count c =>
    congr
    apply Fin.ext
    simpa [cellCount, h, finZero] using zero

private theorem buffer_present {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (noRestore : ∀ i, (pcAt s i).isRestore = false)
    (tok : hasToken s .enterMain) : ∃ i, pcAt s i = .buf := by
  have hz : cntRestore s = 0 := by
    unfold cntRestore
    simp [noRestore]
  have bound := inv.bufCons
  rw [hz, tokenInd_of_hasToken tok] at bound
  exact exists_of_card_filter_pos (show 0 < cntBuf s by omega)

private theorem main_present {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (tok : hasToken s .enterCrit) : ∃ i, pcAt s i = .main := by
  have bound := inv.mainCons
  rw [tokenInd_of_hasToken tok] at bound
  exact exists_of_card_filter_pos (show 0 < cntMain s by omega)

private theorem advance_enter {U : Collection (signature n)} {s : Config U}
    {i : Fin n} (hp : pcAt s i = .enter) (hc : cellAt s = .idle) : CanAdvance s i := by
  right; right
  refine ⟨by simp [hp, PC.rmwReady], ?_⟩
  have localPC : (procAt s i).pc = .enter := hp
  simp [rmwStep, hc, localPC]

private theorem advance_buf {U : Collection (signature n)} {s : Config U}
    {i : Fin n} (hp : pcAt s i = .buf) (hc : cellAt s = .msg .enterMain) : CanAdvance s i := by
  right; right
  refine ⟨by simp [hp, PC.rmwReady], ?_⟩
  have localPC : (procAt s i).pc = .buf := hp
  simp [rmwStep, hc, localPC]

private theorem advance_main {U : Collection (signature n)} {s : Config U}
    {i : Fin n} (hp : pcAt s i = .main) (hc : cellAt s = .msg .enterCrit) : CanAdvance s i := by
  right; right
  refine ⟨by simp [hp, PC.rmwReady], ?_⟩
  have localPC : (procAt s i).pc = .main := hp
  simp [rmwStep, hc, localPC]

/-- In a quiet reachable state with no critical holder and at least one active
user, a real controlled step is possible that does more than poll. -/
theorem advance_of_quiet {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (zero : cellCount s = 0)
    (noRestore : ∀ i, (pcAt s i).isRestore = false)
    (clear : ∀ i, regionAt U s i ≠ .critical)
    (active : ∃ i, Active (regionAt U s i)) : ∃ i, CanAdvance s i := by
  have clearPC i : pcAt s i ≠ .inCrit := fun hp => clear i (by rw [inv.regionSync i, hp]; rfl)
  have tokenCell m := quiet_token_cell (s := s) (m := m) noRestore
  have countZero := quiet_empty_cell (s := s) zero
  have buffered (hm : hasToken s .enterMain) : ∃ i, CanAdvance s i := by
    obtain ⟨i, hi⟩ := buffer_present inv noRestore hm
    exact ⟨i, advance_buf hi (tokenCell _ hm)⟩
  have main (hm : hasToken s .enterCrit) : ∃ i, CanAdvance s i := by
    obtain ⟨i, hi⟩ := main_present inv hm
    exact ⟨i, advance_main hi (tokenCell _ hm)⟩
  cases inv.phase with
  | idle hc ns nr _ =>
    obtain ⟨i, ai⟩ := active
    have nb := no_buf_of_idle inv hc i
    have nm := no_main_of_idle inv hc i
    have nt := noRestore i
    have nh := nr i
    have noSup := ns i
    rw [inv.regionSync i] at ai
    refine ⟨i, ?_⟩
    cases hp : pcAt s i
    case enter => exact advance_enter hp hc
    case emitRem => exact Or.inr (Or.inl hp)
    all_goals simp [hp, PC.region, PC.isRestore, PC.isSup, Active] at ai nb nm nt nh noSup
  | soloSup p hs _ _ live discipline =>
    unfold SoloSupToken at discipline
    have noCrit := clearPC p
    cases hp : pcAt s p <;> simp only [hp] at discipline
    case emitCrit => exact ⟨p, Or.inl hp⟩
    case supCheck =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline
      have localPC : (procAt s p).pc = .supCheck := hp
      by_cases hm : 0 < mainAt s p <;> by_cases hb : 0 < bufAt s p <;>
        simp [rmwStep, hc, localPC, finZero, hm, hb]
    case supDrain =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline.2
      have localPC : (procAt s p).pc = .supDrain := hp
      by_cases hb : 0 < bufAt s p <;> simp [rmwStep, hc, localPC, finZero, hb]
    case supWaitAckMain =>
      obtain ⟨m, hkind, htok⟩ := discipline
      have on := (htok m).mpr rfl
      rcases hkind with rfl | rfl
      · exact buffered on
      · refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s p).pc = .supWaitAckMain := hp
        simp [rmwStep, tokenCell _ on, localPC]
    case supWaitAckCrit =>
      exact main ((discipline _).mpr rfl)
    all_goals exact (noCrit hp).elim
  | handoffPair p q _ _ _ hq _ live discipline =>
    unfold HandoffToken at discipline
    cases hp : pcAt s p <;> simp only [hp] at discipline
    case supWaitAckCrit =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have localPC : (procAt s p).pc = .supWaitAckCrit := hp
      simp [rmwStep, tokenCell _ ((discipline _).mpr rfl), localPC]
    case supSend =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline
      have localPC : (procAt s p).pc = .supSend := hp
      by_cases hm : 0 < mainAt s p <;> by_cases hb : 0 < bufAt s p <;>
        simp [rmwStep, hc, localPC, finZero, hm, hb]
    case supWaitAckXfer =>
      obtain ⟨m, hkind, htok⟩ := discipline
      have on := (htok m).mpr rfl
      rcases hkind with rfl | rfl | rfl
      · refine ⟨q, Or.inr (Or.inr ⟨by simp [hq, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s q).pc = .recvState := hq
        simp [rmwStep, tokenCell _ on, localPC]
      · refine ⟨q, Or.inr (Or.inr ⟨by simp [hq, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s q).pc = .recvState := hq
        simp [rmwStep, tokenCell _ on, localPC]
      · refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s p).pc = .supWaitAckXfer := hp
        simp [rmwStep, tokenCell _ on, localPC]
  | soloRecv p _ hp _ _ discipline =>
    refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
    have localPC : (procAt s p).pc = .recvState := hp
    simp [rmwStep, tokenCell _ ((discipline _).mpr rfl), localPC]

end DistributedAlgorithms.MutualExclusion.BufferMainME
