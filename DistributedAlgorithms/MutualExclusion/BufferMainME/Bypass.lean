import DistributedAlgorithms.MutualExclusion.BufferMainME.BypassSteps

/-! Lynch §10.9.2. Grants are counted at their actual positions in each
legal execution after the waiting process's controlled trying step. -/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

private def PC.draining (pc : PC) : Prop :=
  pc = .supDrain ∨ pc = .supWaitAckMain

private def Draining {U : Collection (signature n)} (s : Config U) : Prop :=
  ∃ p, (pcAt s p).draining

private theorem PC.isSup_of_draining {pc : PC} (h : pc.draining) : pc.isSup = true := by
  rcases h with h | h <;> rw [h] <;> rfl

private theorem draining_of_enterMain {U : Collection (signature n)} {s : Config U}
    (h : PhaseInv s) (hm : hasToken s .enterMain) : Draining s := by
  cases h with
  | idle hc _ _ hr =>
    rcases hm with hc' | ⟨p, hp⟩
    · rw [hc] at hc'; cases hc'
    · exact (pc_ne_restore_of_isRestore_false (hr p) _ hp).elim
  | soloRecv _ _ _ _ _ tokens => cases (tokens _).mp hm
  | handoffPair sup _ _ _ _ _ _ _ tokens =>
    unfold HandoffToken at tokens
    cases hp : pcAt s sup <;> simp only [hp] at tokens
    case supWaitAckCrit => cases (tokens _).mp hm
    case supWaitAckXfer =>
      obtain ⟨m, hs, ht⟩ := tokens
      have he := (ht _).mp hm
      rcases hs with h | h | h <;> rw [h] at he <;> cases he
    all_goals exact (tokens _ hm).elim
  | soloSup sup _ _ _ _ tokens =>
    unfold SoloSupToken at tokens
    cases hp : pcAt s sup <;> simp only [hp] at tokens
    case supWaitAckMain => exact ⟨sup, Or.inr hp⟩
    case supWaitAckCrit => cases (tokens _).mp hm
    case supDrain => exact (tokens.2 _ hm).elim
    all_goals exact (tokens _ hm).elim

private theorem not_draining_of_enterCrit {U : Collection (signature n)} {s : Config U}
    (h : PhaseInv s) (hm : hasToken s .enterCrit) : ¬ Draining s := by
  rintro ⟨p, hd⟩
  have hs := PC.isSup_of_draining hd
  cases h with
  | idle _ h _ _ | soloRecv _ h _ _ _ _ => rw [h p] at hs; cases hs
  | handoffPair sup _ _ _ hu _ _ _ ht =>
    have eq := hu p hs
    subst sup
    unfold HandoffToken at ht
    rcases hd with h | h <;> simp only [h] at ht
  | soloSup sup _ hu _ _ ht =>
    have eq := hu p hs
    subst sup
    unfold SoloSupToken at ht
    rcases hd with h | h
    · rw [h] at ht
      exact ht.2 _ hm
    · rw [h] at ht
      obtain ⟨m, hs, ht⟩ := ht
      have he := (ht _).mp hm
      rcases hs with h | h <;> rw [h] at he <;> cases he

private theorem grant_pcs {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {l : Nat} {j : Fin n}
    (g : ReplyAt r l j .grant) :
    pcAt (r.stateAt l) j = .emitCrit ∧ pcAt (r.stateAt (l + 1)) j = .inCrit := by
  obtain ⟨t, he⟩ := g
  have ht : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  cases step_effect ((path_inv run l).regionSync j) (run.2 l _ t he) with
  | grant hp hpost _ _ => exact ⟨hp, ht ▸ congrArg ProcState.pc hpost⟩

private theorem peer_grant_stage_lt_three {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {l : Nat} {i j : Fin n}
    (ne : i ≠ j) (g : ReplyAt r l j .grant) : (pcAt (r.stateAt l) i).tryStage < 3 := by
  have hp := (grant_pcs run g).1
  obtain ⟨unique, noRecv, _, _⟩ :=
    soloSup_of_emitCrit_or_inCrit (path_inv run l).phase (Or.inl hp)
  cases hi : pcAt (r.stateAt l) i with
  | recvState => exact (noRecv i hi).elim
  | emitCrit => exact (ne (unique i (by rw [hi]; rfl))).elim
  | _ => simp [PC.tryStage]

private theorem peer_drains_between_grants {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {a b : Nat} {j : Fin n}
    (hab : a < b) (ga : ReplyAt r a j .grant) (gb : ReplyAt r b j .grant)
    (live : ∀ m, a + 1 ≤ m → m < b → cellAt (r.stateAt m) ≠ .idle) :
    ∃ u v, a + 1 ≤ u ∧ u < v ∧ v < b ∧
      Draining (r.stateAt u) ∧ ¬ Draining (r.stateAt v) := by
  have ha := (grant_pcs run ga).2
  have hb := (grant_pcs run gb).1
  obtain ⟨u, hua, hub, pre, post⟩ := exists_exit_pred
    (P := fun m => (pcAt (r.stateAt m) j).tryStage ≤ 1)
    (Nat.succ_le_of_lt hab) (by simp [ha, PC.tryStage]) (by simp [hb, PC.tryStage])
  obtain ⟨token, main⟩ :=
    (rmw_of_stage_crossing run pre (Nat.lt_of_not_ge post)).cross_main
      (live u hua hub) pre (Nat.lt_of_not_ge post)
  obtain ⟨v, hvu, hvb, pre', post'⟩ := exists_exit_pred
    (P := fun m => (pcAt (r.stateAt m) j).tryStage ≤ 2)
    (Nat.succ_le_of_lt hub) (by simp [main, PC.tryStage]) (by simp [hb, PC.tryStage])
  have token' := (rmw_of_stage_crossing run pre' (Nat.lt_of_not_ge post')).cross_recv
    (live v (by omega) hvb) pre' (Nat.lt_of_not_ge post')
  exact ⟨u, v, hua, by omega, hvb,
    draining_of_enterMain (path_inv run u).phase (Or.inl token),
    not_draining_of_enterCrit (path_inv run v).phase (Or.inl token')⟩

private theorem drain_exit_rmw {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (e : RMWEffect s t i) (before : (pcAt s i).draining)
    (after : ¬ (pcAt t i).draining) :
    pcAt s i = .supDrain ∧ bufAt s i = 0 ∧ cellCount s = 0 := by
  cases e
  case spin d => exact (after (d.pcEq ▸ before)).elim
  case absorb _ _ _ _ d =>
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    exact (after before).elim
  case supDrainEnterCrit _ hz hb d =>
    exact ⟨d.pcPreEq, hb, by simp [cellCount, d.cellPreEq, hz]⟩
  all_goals
    rename_i d
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    simp [PC.draining] at before after

private theorem drain_exit {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat}
    (before : Draining (r.stateAt k)) (after : ¬ Draining (r.stateAt (k + 1))) :
    ∃ p, pcAt (r.stateAt k) p = .supDrain ∧ bufAt (r.stateAt k) p = 0 ∧
      cellCount (r.stateAt k) = 0 := by
  obtain ⟨p, hd⟩ := before
  have hn : ¬ (pcAt (r.stateAt (k + 1)) p).draining := fun h => after ⟨p, h⟩
  cases he : r.events.get? k with
  | none => exact (hn (by simpa only [Path.stateAt, he] using hd)).elim
  | some event =>
    obtain ⟨⟨j, op⟩, t⟩ := event
    have ht : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    have st := run.2 k ⟨j, op⟩ t he
    have hpj : p = j := by
      by_contra hne
      exact hn (by simpa only [ht, step_pc_ne st hne] using hd)
    subst j
    rw [ht] at hn
    cases step_effect ((path_inv run k).regionSync p) st with
    | tryEntry h _ _ _ _ | release h _ _ _ _ | grant h _ _ _ | done h _ _ _ =>
      simp [h, PC.draining] at hd
    | rmw ready raw _ => exact ⟨p, drain_exit_rmw (rmw_effect ready raw) hd hn⟩

private theorem drain_start_rmw {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (e : RMWEffect s t i) (before : ¬ (pcAt s i).draining)
    (after : (pcAt t i).draining) :
    pcAt s i = .supCheck ∧ mainAt s i = 0 := by
  cases e
  case spin d => exact (before (d.pcEq ▸ after)).elim
  case absorb _ _ _ _ d =>
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    exact (before after).elim
  case supCheckEnterMain _ _ hm _ d => exact ⟨d.pcPreEq, hm⟩
  all_goals
    rename_i d
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    simp [PC.draining] at before after

private theorem drain_start {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat}
    (before : ¬ Draining (r.stateAt k)) (after : Draining (r.stateAt (k + 1))) :
    ∃ p, pcAt (r.stateAt k) p = .supCheck ∧ mainAt (r.stateAt k) p = 0 := by
  obtain ⟨p, hd⟩ := after
  have hn : ¬ (pcAt (r.stateAt k) p).draining := fun h => before ⟨p, h⟩
  cases he : r.events.get? k with
  | none => exact (hn (by simpa only [Path.stateAt, he] using hd)).elim
  | some event =>
    obtain ⟨⟨j, op⟩, t⟩ := event
    have ht : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    have st := run.2 k ⟨j, op⟩ t he
    have hpj : p = j := by
      by_contra hne
      exact hn (by simpa only [ht, step_pc_ne st hne] using hd)
    subst j
    rw [ht] at hd
    cases step_effect ((path_inv run k).regionSync p) st with
    | tryEntry _ h _ _ _ | release _ h _ _ _ | grant _ h _ _ | done _ h _ _ =>
      have hp := congrArg ProcState.pc h
      change pcAt t p = _ at hp
      simp [hp, PC.draining] at hd
    | rmw ready raw _ => exact ⟨p, drain_start_rmw (rmw_effect ready raw) hn hd⟩

private theorem cell_ne_idle_of_stage_one_or_two {U : Collection (signature n)}
    {s : Config U} {i : Fin n} (inv : Inv s) (lo : 0 < (pcAt s i).tryStage)
    (hi : (pcAt s i).tryStage < 3) : cellAt s ≠ .idle := by
  intro idle
  cases hp : pcAt s i with
  | buf => exact no_buf_of_idle inv idle i hp
  | main => exact no_main_of_idle inv idle i hp
  | restore m =>
    cases inv.phase with
    | idle _ _ _ noRestore => exact pc_ne_restore_of_isRestore_false (noRestore i) m hp
    | soloSup _ _ _ _ hne _ | handoffPair _ _ _ _ _ _ _ hne _ | soloRecv _ _ _ _ hne _ =>
      exact hne idle
  | _ => simp [hp, PC.tryStage] at lo hi

private theorem buffer_empty_at_drain_exit {U : Collection (signature n)}
    {s : Config U} {p : Fin n} (inv : Inv s) (hp : pcAt s p = .supDrain)
    (hb : bufAt s p = 0) (hz : cellCount s = 0) :
    ∀ i, (pcAt s i).tryStage ≠ 1 := by
  obtain ⟨unique, noRecv, noToken⟩ := soloSup_of_supCheck_or_supDrain inv.phase (Or.inr hp)
  have hsum : sumBuf s = bufAt s p :=
    sum_eq_single_of_zero fun i hne =>
      (inv.zeroOffRole i (Bool.eq_false_iff.mpr fun h => hne (unique i h)) (noRecv i)).1
  have hcons := inv.bufCons
  rw [hsum, hb, hz, tokenInd_of_not_hasToken (noToken .enterMain),
    tokenInd_of_not_hasToken (noToken .incBuf)] at hcons
  intro i hstage
  cases hpc : pcAt s i with
  | buf =>
    have hpos : 1 ≤ cntBuf s := card_filter_pos_of_mem hpc
    omega
  | restore m =>
    have hpos : 1 ≤ cntRestore s :=
      card_filter_pos_of_mem (p := fun j => (pcAt s j).isRestore = true) (i := i)
        (by simp [hpc, PC.isRestore])
    omega
  | _ => simp [hpc, PC.tryStage] at hstage

private theorem no_main_at_drain_start {U : Collection (signature n)} {s : Config U}
    {p : Fin n} (inv : Inv s) (hp : pcAt s p = .supCheck) (hm : mainAt s p = 0) :
    ∀ i, (pcAt s i).tryStage ≠ 2 := by
  obtain ⟨unique, noRecv, noToken⟩ := soloSup_of_supCheck_or_supDrain inv.phase (Or.inl hp)
  have hsum : sumMain s = mainAt s p :=
    sum_eq_single_of_zero fun i hne =>
      (inv.zeroOffRole i (Bool.eq_false_iff.mpr fun h => hne (unique i h)) (noRecv i)).2
  have hcons := inv.mainCons
  rw [hsum, hm, tokenInd_of_not_hasToken (noToken .ackMain),
    tokenInd_of_not_hasToken (noToken .enterCrit), tokenInd_of_not_hasToken (noToken .incMain)] at hcons
  intro i hstage
  have hpci : pcAt s i = .main := by
    cases hpc : pcAt s i <;> simp_all [PC.tryStage]
  have hpos : 1 ≤ cntMain s := card_filter_pos_of_mem hpci
  omega

/-- During a fixed buffer or main phase of the waiter, a peer cannot
complete the cycle between two grants. -/
private theorem no_repeat_grant_same_stage {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {a b q : Nat} {i j : Fin n}
    (ab : a < b) (ga : ReplyAt r a j .grant) (gb : ReplyAt r b j .grant)
    (hq : q = 1 ∨ q = 2)
    (hwait : ∀ m, a + 1 ≤ m → m ≤ b → (pcAt (r.stateAt m) i).tryStage = q) : False := by
  have live m (hl : a + 1 ≤ m) (hr : m < b) : cellAt (r.stateAt m) ≠ .idle := by
    apply cell_ne_idle_of_stage_one_or_two (path_inv run m) (i := i)
    all_goals rw [hwait m hl (Nat.le_of_lt hr)]; omega
  obtain ⟨u, v, hu, huv, hv, hdu, hnv⟩ := peer_drains_between_grants run ab ga gb live
  rcases hq with rfl | rfl
  · obtain ⟨k, huk, hkv, hd, hn⟩ := exists_exit_pred (P := fun m => Draining (r.stateAt m))
      (Nat.le_of_lt huv) hdu hnv
    obtain ⟨p, hp, hb, hz⟩ := drain_exit run hd hn
    exact buffer_empty_at_drain_exit (path_inv run k) hp hb hz i
      (hwait k (by omega) (by omega))
  · have hna : ¬ Draining (r.stateAt (a + 1)) := by
      rintro ⟨p, hp⟩
      have hc := (grant_pcs run ga).2
      have eq := (path_inv run (a + 1)).phase.supervisor_unique
        (PC.isSup_of_draining hp) (by rw [hc]; rfl)
      subst p
      simp [PC.draining, hc] at hp
    obtain ⟨k, hak, hku, hn, hd⟩ := exists_exit_pred (P := fun m => ¬ Draining (r.stateAt m))
      hu hna (fun hn => hn hdu)
    obtain ⟨p, hp, hm⟩ := drain_start run hn (Classical.not_not.mp hd)
    exact no_main_at_drain_start (path_inv run k) hp hm i (hwait k hak (by omega))

private theorem encard_le_two_of_no_triple {S : Set Nat}
    (hno : ∀ l₁ l₂ l₃, l₁ ∈ S → l₂ ∈ S → l₃ ∈ S → l₁ < l₂ → l₂ < l₃ → False) :
    S.encard ≤ 2 := by
  by_cases h0 : ∃ a, a ∈ S
  · obtain ⟨a, ha⟩ := h0
    by_cases h1 : ∃ b, b ∈ S ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := h1
      have hEq : S = insert a ({b} : Set Nat) := by
        ext c
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hc
          by_cases hca : c = a
          · exact Or.inl hca
          · by_cases hcb : c = b
            · exact Or.inr hcb
            · exfalso
              rcases Nat.lt_trichotomy a b with hab | hab | hab
              · rcases Nat.lt_trichotomy c a with hca' | hca' | hca'
                · exact hno c a b hc ha hb hca' hab
                · exact hca hca'
                · rcases Nat.lt_trichotomy c b with hcb' | hcb' | hcb'
                  · exact hno a c b ha hc hb hca' hcb'
                  · exact hcb hcb'
                  · exact hno a b c ha hb hc hab hcb'
              · exact hba hab.symm
              · rcases Nat.lt_trichotomy c b with hcb' | hcb' | hcb'
                · exact hno c b a hc hb ha hcb' hab
                · exact hcb hcb'
                · rcases Nat.lt_trichotomy c a with hca' | hca' | hca'
                  · exact hno b c a hb hc ha hcb' hca'
                  · exact hca hca'
                  · exact hno b a c hb ha hc hab hca'
        · rintro (rfl | rfl)
          · exact ha
          · exact hb
      rw [hEq]
      calc (insert a ({b} : Set Nat)).encard
          ≤ ({b} : Set Nat).encard + 1 := Set.encard_insert_le {b} a
        _ = 2 := by rw [Set.encard_singleton, one_add_one_eq_two]
    · have hEq : S = {a} := by
        ext c
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hc
          exact Classical.byContradiction fun hne => h1 ⟨c, hc, hne⟩
        · rintro rfl; exact ha
      rw [hEq, Set.encard_singleton]
      exact one_le_two
  · have hEq : S = ∅ := by
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hc => h0 ⟨c, hc⟩
    rw [hEq, Set.encard_empty]
    exact zero_le

/-- Each distinct peer can be granted at most twice during one registered
trying interval. The statement counts grants on every legal prefix. -/
theorem bufferMainME_boundedBypass {n : Nat} (U : Collection (signature n)) :
    BoundedBypass (machine n) U 2 := by
  intro r run s i htry j hji
  apply encard_le_two_of_no_triple
  intro a b c ha hb hc hab hbc
  obtain ⟨hsa, _, ga⟩ := ha
  obtain ⟨_, _, gb⟩ := hb
  obtain ⟨_, wait, gc⟩ := hc
  let stage (m : Nat) := (pcAt (r.stateAt m) i).tryStage
  have pos : 0 < stage (s + 1) := positive_stage_after_tryingStep run htry
    (wait _ (by omega) (by omega))
  have mono (x y : Nat) (hx : s < x) (hxy : x ≤ y) (hy : y ≤ c) :
      stage x ≤ stage y :=
    stage_mono_on_interval run hxy (fun m hm hm' => wait m (by omega) (by omega))
  have lo : 0 < stage a := by
    have := mono (s + 1) a (by omega) (by omega) (by omega)
    omega
  have hi : stage c < 3 := peer_grant_stage_lt_three run (Ne.symm hji) gc
  have ab := mono a b hsa (by omega) (by omega)
  have bc := mono b c (by omega) (by omega) (by omega)
  by_cases h : stage a = stage b
  · refine no_repeat_grant_same_stage run hab ga gb (i := i) (q := stage a) (by omega) ?_
    intro m hl hr
    have l := mono a m hsa (by omega) (by omega)
    have r := mono m b (by omega) hr (by omega)
    change stage m = stage a
    omega
  · refine no_repeat_grant_same_stage run hbc gb gc (i := i) (q := stage b) (by omega) ?_
    intro m hl hr
    have l := mono b m (by omega) (by omega) hr
    have r := mono m c (by omega) hr (Nat.le_refl _)
    change stage m = stage b
    omega

#print axioms bufferMainME_boundedBypass

end DistributedAlgorithms.MutualExclusion.BufferMainME
