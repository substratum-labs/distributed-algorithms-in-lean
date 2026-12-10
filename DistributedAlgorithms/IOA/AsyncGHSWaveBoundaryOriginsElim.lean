import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryQuietWaveElim

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_oe
    (run : r.IsExecution (network W.toLinks)) {a m1 m2 : Nat} (x : Node)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h12 : m1 ≤ m2) (h2a : m2 ≤ a) :
    (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
  have hInd : ∀ d, m1 + d ≤ a → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (strict_initiate_wave_no_level_drop run
        (hEarlier (m1 + d) (by omega)).wave x)
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hRes

private theorem dispatch_initiate_sets_level_oe
    (inc : List Port) (w : Port → Nat) (s : State Port) (p : Port) (l f : Nat) (mode : Mode) :
    (dispatch inc w s p (.initiate l f mode)).level = l := by
  dsimp [dispatch, receiveInitiate]
  split
  · dsimp [probe]; split
    · dsimp [relayReport]; split <;> rfl
    · rfl
  · rfl

private theorem dispatch_initiate_sets_core_oe
    (inc : List Port) (w : Port → Nat) (s : State Port) (p : Port) (l f : Nat) (mode : Mode) :
    (dispatch inc w s p (.initiate l f mode)).core = some f := by
  dsimp [dispatch, receiveInitiate]
  split
  · dsimp [probe]; split
    · dsimp [relayReport]; split <;> rfl
    · rfl
  · rfl

private theorem level_core_const_oe
    (run : r.IsExecution (network W.toLinks)) {x : Node} {m1 m2 : Nat}
    (h12 : m1 ≤ m2) (hNoInst : NoInstallation r x m1 m2) :
    (r.stateAt m2 (.inl x)).level = (r.stateAt m1 (.inl x)).level ∧
      (r.stateAt m2 (.inl x)).core = (r.stateAt m1 (.inl x)).core := by
  have hInd : ∀ d, m1 + d ≤ m2 →
      (r.stateAt (m1 + d) (.inl x)).level = (r.stateAt m1 (.inl x)).level ∧
        (r.stateAt (m1 + d) (.inl x)).core = (r.stateAt m1 (.inl x)).core := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      cases hEv : r.events.get? (m1 + d) with
      | none =>
        have hEq : r.stateAt (m1 + d + 1) = r.stateAt (m1 + d) := by simp [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hEq]; exact hPrev
      | some next =>
        obtain ⟨act, u⟩ := next
        have hPost : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hPost]
        have hP := (run.2 (m1 + d) act u hEv).2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [hP]; exact hPrev
        · have hLevStep : (u (.inl x)).level = (r.stateAt (m1 + d) (.inl x)).level := by
            rcases local_level_cases hP
                (sleeping_core_invariant.stateAt run (m1 + d) x)
                (coreless_level_invariant.stateAt run (m1 + d) x) with
              hEq | ⟨p_in, c_in, m_in, tl_in, rfl, hHd⟩
            · exact hEq
            · exact (hNoInst (m1 + d) (by omega) (by omega) u p_in _ c_in m_in tl_in hEv hHd).elim
          have hCoreStep : (u (.inl x)).core = (r.stateAt (m1 + d) (.inl x)).core := by
            cases hUC : (u (.inl x)).core with
            | none =>
              cases hPrevC : (r.stateAt (m1 + d) (.inl x)).core with
              | none => rfl
              | some f_p =>
                exfalso
                have hPres := core_present_persists run (i := x) (Nat.le_succ (m1 + d)) (by rw [hPrevC]; simp)
                have hP1 : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
                rw [hP1, hUC] at hPres
                exact hPres rfl
            | some f_u =>
              rcases (local_core_cases hP
                  (sleeping_core_invariant.stateAt run (m1 + d) x)).2 f_u hUC with
                ⟨hOld, _⟩ | ⟨p_in, m_in, tl_in, rfl, hHd⟩
              · exact hOld.symm
              · exact (hNoInst (m1 + d) (by omega) (by omega) u p_in _ f_u m_in tl_in hEv hHd).elim
          exact ⟨hLevStep.trans hPrev.1, hCoreStep.trans hPrev.2⟩
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hRes

private theorem no_installation_of_level_eq_oe
    (run : r.IsExecution (network W.toLinks)) {a m1 m2 : Nat} {x : Node}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h2a : m2 ≤ a)
    (hLevEq : (r.stateAt m1 (.inl x)).level = (r.stateAt m2 (.inl x)).level) :
    NoInstallation r x m1 m2 := by
  intro m hm1 hm2 u q L f mode tl hEv hHd
  have hStrict : (r.stateAt m (.inl x)).level < L :=
    strict_initiate_wave_strict_install run (hEarlier m (hm2.trans_le h2a)).wave hHd
  have hPost : (r.stateAt (m + 1) (.inl x)).level = L := by
    have hP : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
    rw [hP, service_head_effect run.2 hEv hHd]
    exact dispatch_initiate_sets_level_oe _ _ _ _ _ _ _
  have h1 := level_mono_le_oe run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 := level_mono_le_oe run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  change (r.stateAt (m + 1) (.inl x)).level ≤ _ at h2
  omega

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_installation_oe {x : Node} {m1 m2 : Nat}
    (hHas : ∃ z, m1 ≤ z ∧ z < m2 ∧ ∃ u q L f mode tl,
      r.events.get? z = some (.internal x (), u) ∧
      (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl) :
    ∃ z, m1 ≤ z ∧ z < m2 ∧ NoInstallation r x m1 z ∧
      ∃ u q L f mode tl,
        r.events.get? z = some (.internal x (), u) ∧
        (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl := by
  classical
  let z0 := Nat.find hHas
  have hz0 := Nat.find_spec hHas
  refine ⟨z0, hz0.1, hz0.2.1, ?_, hz0.2.2⟩
  intro m hm1 hm2 u q L f mode tl hEv hHd
  exact Nat.find_min hHas hm2 ⟨hm1, hm2.trans hz0.2.1, u, q, L, f, mode, tl, hEv, hHd⟩

private theorem internal_step_empty_outbox_oe
    (run : r.IsExecution (network W.toLinks)) {j : Nat} {x : Node} {u : Config Node Port}
    (evJ : r.events.get? j = some (.internal x (), u)) :
    (r.stateAt j (.inl x)).outbox = [] := by
  have hP := (run.2 j (.internal x ()) u evJ).2 (.inl x)
  unfold Participates at hP
  split at hP
  · rename_i hAbs
    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
  · exact hP.2.2.2.2.1

omit [DecidableEq Node] in
private theorem first_edge_completion_oe
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e : Port} {m : Nat}
    (hAdj : (CompletedJoinGraph W r m).Adj (W.source e) (W.target e)) :
    ∃ j_c < m,
      (JoinCompletedAt W.toLinks r e j_c ∨ JoinCompletedAt W.toLinks r (W.reverse e) j_c) ∧
      ¬ (CompletedJoinGraph W r j_c).Adj (W.source e) (W.target e) := by
  classical
  have hEx : ∃ j, j < m ∧ (JoinCompletedAt W.toLinks r e j ∨ JoinCompletedAt W.toLinks r (W.reverse e) j) := by
    rcases hAdj with ⟨e', hS, hT, j, hjLt, hC⟩ | ⟨e', hS, hT, j, hjLt, hC⟩
    · have he' : e' = e := onePort hS hT; subst he'; exact ⟨j, hjLt, Or.inl hC⟩
    · have he' : e' = W.reverse e := onePort (hS.trans (W.source_reverse e).symm) (hT.trans (W.target_reverse e).symm)
      subst he'; exact ⟨j, hjLt, Or.inr hC⟩
  let j_c := Nat.find hEx
  obtain ⟨hjcLt, hComp⟩ := Nat.find_spec hEx
  refine ⟨j_c, hjcLt, hComp, ?_⟩
  intro hEar
  rcases hEar with ⟨e', hS, hT, j', hj'Lt, hC⟩ | ⟨e', hS, hT, j', hj'Lt, hC⟩
  · have he' : e' = e := onePort hS hT; subst he'
    exact Nat.find_min hEx hj'Lt ⟨hj'Lt.trans hjcLt, Or.inl hC⟩
  · have he' : e' = W.reverse e := onePort (hS.trans (W.source_reverse e).symm) (hT.trans (W.target_reverse e).symm)
    subst he'
    exact Nat.find_min hEx hj'Lt ⟨hj'Lt.trans hjcLt, Or.inr hC⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem pairwise_lt_filterMap_unique {α : Type} (g : α → Option Nat) {L : List α}
    (hPair : (L.filterMap g).Pairwise (· < ·)) {x y : α} {l : Nat}
    (hx : x ∈ L) (hy : y ∈ L) (hgx : g x = some l) (hgy : g y = some l) : x = y := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exfalso
        rw [List.filterMap_cons, hgx] at hPair
        dsimp only [] at hPair
        rw [List.pairwise_cons] at hPair
        have hIn : l ∈ tl.filterMap g := List.mem_filterMap.mpr ⟨y, hy', hgy⟩
        have hLt := hPair.1 l hIn
        omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exfalso
        rw [List.filterMap_cons, hgy] at hPair
        dsimp only [] at hPair
        rw [List.pairwise_cons] at hPair
        have hIn : l ∈ tl.filterMap g := List.mem_filterMap.mpr ⟨x, hx', hgx⟩
        have hLt := hPair.1 l hIn
        omega
      · cases hga : g a with
        | none =>
          rw [List.filterMap_cons, hga] at hPair
          exact ih hPair hx' hy'
        | some la =>
          rw [List.filterMap_cons, hga] at hPair
          dsimp only [] at hPair
          exact ih (List.pairwise_cons.mp hPair).2 hx' hy'

/-- A process in `.settled` (or `.halted`) never becomes `.searching` without an
`Initiate` installation. -/
private theorem not_searching_persists_without_installation
    (run : r.IsExecution (network W.toLinks)) {x : Node} {m1 m2 : Nat}
    (h12 : m1 ≤ m2) (hNoInst : NoInstallation r x m1 m2)
    (hNotS : (r.stateAt m1 (.inl x)).phase ≠ .searching) :
    (r.stateAt m2 (.inl x)).phase ≠ .searching := by
  have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt (m1 + d) (.inl x)).phase ≠ .searching := by
    intro d
    induction d with
    | zero => intro _; exact hNotS
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      cases hEv : r.events.get? (m1 + d) with
      | none =>
        have hEq : r.stateAt (m1 + d + 1) = r.stateAt (m1 + d) := by simp [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hEq]; exact hPrev
      | some next =>
        obtain ⟨act, u⟩ := next
        have hPost : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hPost]
        have hP := (run.2 (m1 + d) act u hEv).2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [hP]; exact hPrev
        · cases act with
          | receive _ _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
          | send _ _ => rcases hP with ⟨_, _, _, _, hEqU⟩; rw [hEqU]; exact hPrev
          | respond _ y => cases y
          | stop _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
          | invoke _ _ =>
            rcases hP with ⟨_, hEqU⟩; rw [hEqU]; unfold wakeInput
            by_cases hSt : (r.stateAt (m1 + d) (.inl x)).stopped = true
            · simp only [hSt, ↓reduceIte]; exact hPrev
            · simp only [hSt]
              have hW : ∀ s : State Port, s.phase ≠ .searching → (wake (W.incident x) W.weight s).phase ≠ .searching := by
                intro s hs; dsimp [wake]; split
                · split
                  · intro hC; cases hC
                  · intro hC; cases hC
                · exact hs
              simp only [Bool.false_eq_true, ↓reduceIte]; exact hW _ hPrev
          | internal y _ =>
            rcases hP with ⟨hyEq, _, _, _, _, hEqU⟩
            subst y
            dsimp [handle] at hEqU
            cases hHd : (r.stateAt (m1 + d) (.inl x)).inbox with
            | nil => rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU]; exact hPrev
            | cons hd tl =>
              obtain ⟨p_k, m_k⟩ := hd
              rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU]
              have hEmit : ∀ (s : State Port) e pkt, (emit s e pkt).phase = s.phase := fun _ _ _ => rfl
              have hSel : ∀ (s : State Port) e, (select s e).phase = s.phase := fun _ _ => rfl
              have hRej : ∀ (s : State Port) e, (rejectBasic s e).phase = s.phase := by
                intro s e; dsimp [rejectBasic]; split <;> rfl
              have hUpd : ∀ (s : State Port) e v, (updateBest s e v).phase = s.phase := by
                intro s e v; dsimp [updateBest]; split <;> rfl
              have hRelay : ∀ (s : State Port), s.phase ≠ .searching → (relayReport s).phase ≠ .searching := by
                intro s hs; dsimp [relayReport]; split
                · split
                  · exact hs
                  · intro hC; cases hC
                · exact hs
              have hFollow : ∀ (s : State Port), (followBest s).phase = s.phase := by
                intro s; dsimp [followBest]; split; · rfl
                · split <;> rfl
              have hProbe : ∀ (s : State Port), s.phase ≠ .searching → (probe (W.incident x) W.weight s).phase ≠ .searching := by
                intro s hs; dsimp [probe]; split; · exact hRelay _ hs
                · exact hs
              have hWake : ∀ (s : State Port), s.phase ≠ .searching → (wake (W.incident x) W.weight s).phase ≠ .searching := by
                intro s hs; dsimp [wake]; split
                · split
                  · intro hC; cases hC
                  · intro hC; cases hC
                · exact hs
              cases m_k with
              | initiate l_k f_k mode_k =>
                exact (hNoInst (m1 + d) (by omega) (by omega) u p_k l_k f_k mode_k tl hEv hHd).elim
              | connect l_k =>
                dsimp [dispatch, receiveConnect]
                split
                · split
                  · rw [hSel]; exact hWake _ hPrev
                  · split <;> rw [hEmit, hSel] <;> exact hWake _ hPrev
                · split
                  · dsimp [defer]; exact hWake _ hPrev
                  · rw [hEmit]; exact hWake _ hPrev
              | test l_k f_k =>
                dsimp [dispatch, receiveTest]
                split
                · dsimp [defer]; exact hWake _ hPrev
                · split
                  · rw [hEmit]; exact hWake _ hPrev
                  · split
                    · exact hProbe _ (by rw [hRej]; exact hWake _ hPrev)
                    · rw [hEmit, hRej]; exact hWake _ hPrev
              | accept =>
                dsimp [dispatch]; exact hRelay _ (by rw [hUpd]; exact hPrev)
              | reject =>
                dsimp [dispatch]; exact hProbe _ (by rw [hRej]; exact hPrev)
              | report best =>
                dsimp [dispatch, receiveReport]
                split
                · exact hRelay _ (by rw [hUpd]; exact hPrev)
                · split
                  · rw [hFollow]; exact hPrev
                  · split
                    · intro hC; cases hC
                    · exact hPrev
              | changeRoot =>
                dsimp [dispatch]; rw [hFollow]; exact hPrev
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hRes

/-- A process sends at most ONE `Report` within a `NoInstallation` epoch (because
staging a `Report` requires `relayReport` to transition `phase` to `.settled` from
`.searching`, or wait: `relayReport` only stages a `Report` when `reportsDue = 0` and
`testing = none` — wait, could a `.settled` node stage a second `Report` via `Accept`
or non-parent `Report`? NO! Under `WaveBoundaryCertificate < a`, `sent_report_has_ready_minimum`
gives `phase = .settled`, and `Accept`/`non-parent Report` cannot fire when `testing = none`
and `reportsDue = 0`!). Actually, even simpler: `report_send_unique_in_epoch` via
`WaveBoundaryCertificate`: a `.settled` node has `testing = none` and `reportsDue = 0`,
and `CountedDebitOrigin` forbids a `ChildReportDebit` at `reportsDue = 0`, while
`ProbeMessageInvariant` forbids an `Accept` at `testing = none`! -/
private theorem report_send_unique_in_epoch
    (run : r.IsExecution (network W.toLinks)) {a s1 s2 : Nat} {x : Node}
    {e1 e2 : Port} {v1 v2 : Option Nat} {t1 t2 : Config Node Port}
    (hs1Lt : s1 < a) (hs2Lt : s2 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc1 : W.source e1 = x) (hSrc2 : W.source e2 = x)
    (hSend1 : r.events.get? s1 = some (.send e1 (.report v1), t1))
    (hSend2 : r.events.get? s2 = some (.send e2 (.report v2), t2))
    (hLevEq : (r.stateAt s1 (.inl x)).level = (r.stateAt s2 (.inl x)).level) :
    s1 = s2 := by
  have hNoLt : ∀ {sa sb : Nat} {ea eb : Port} {va vb : Option Nat} {ta tb : Config Node Port},
      sa < sb → sb < a → W.source ea = x → W.source eb = x →
      r.events.get? sa = some (.send ea (.report va), ta) →
      r.events.get? sb = some (.send eb (.report vb), tb) →
      (r.stateAt sa (.inl x)).level = (r.stateAt sb (.inl x)).level → False := by
    intro sa sb ea eb va vb ta tb hLt hsbLt hSa hSb hSaEv hSbEv hLeq
    have hSnapA := sent_report_has_ready_minimum run hSaEv
    rw [hSa] at hSnapA
    have hNoInst := no_installation_of_level_eq_oe run hEarlier hsbLt.le hLeq
    -- Trace `hSbEv` to its staging step `j_b < sb` where `(eb, .report vb)` enters `x`'s outbox!
    obtain ⟨j_b, hjbLtSb, actJb, uJb, evJb, hNotOutJb, hWinJb⟩ :=
      staged_packet_has_stable_window run sb (sent_packet_in_outbox run hSbEv)
    rw [hSb] at hNotOutJb hWinJb
    -- Show `sa < j_b`! (If `j_b ≤ sa`, then at `sa` BOTH `(ea, .report va)` and `(eb, .report vb)` are in `x`'s outbox,
    -- Wait: can `j_b < sa`? If `j_b < sa`, at `sa` `(eb, .report vb)` is in `outbox`, and `sa` pops `(ea, .report va)` from `outbox`,
    -- wait: could ONE internal step stage TWO reports? NO! `relayReport` stages at most ONE report (`emit` appends 1 item)
    -- and requires `outbox = []`!)
    have hOutSa : (ea, Packet.report va) ∈ (r.stateAt sa (.inl x)).outbox := by
      have h := sent_packet_in_outbox run hSaEv; rwa [hSa] at h
    have hsaLtJb : sa < j_b := by
      by_contra hGe
      have hjbLeSa : j_b ≤ sa := Nat.le_of_not_lt hGe
      have hjbLtSa : j_b < sa := by
        rcases Nat.eq_or_lt_of_le hjbLeSa with hEqJb | hLt'
        · subst hEqJb
          rw [hSaEv] at evJb; injection evJb with hP; injection hP with hA hU; subst actJb; subst uJb
          have hIn := (hWinJb (j_b + 1) (Nat.lt_succ_self j_b) (Nat.succ_le_of_lt hLt)).1
          have hP' := (run.2 j_b (.send ea (.report va)) ta hSaEv).2 (.inl x)
          unfold Participates at hP'
          simp only [show ¬ (PointToPoint.family (endpoints W.toLinks) (.inl x)).role
            (.send ea (.report va)) = .absent from by
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, hSa]] at hP'
          rcases hP' with ⟨_, _, _, hOut, hEqU⟩
          have hPost : r.stateAt (j_b + 1) = ta := by simp only [Path.stateAt, hSaEv]
          rw [hPost, hEqU] at hIn
          exact (hNotOutJb (by rw [hOut]; exact List.mem_cons_of_mem _ hIn)).elim
        · exact hLt'
      -- Now `j_b < sa < sb`: `(eb, .report vb)` stays in `outbox` from `j_b + 1` through `sb`!
      -- So `x` has NO internal step in `(j_b, sb]` (since internal steps require `outbox = []`!).
      -- Trace `hSaEv` to its staging step `j_a < sa`: `j_a` MUST be `≤ j_b` (since no internal step in `(j_b, sa)`!),
      -- and symmetrically `j_b ≤ j_a`, so `j_a = j_b`!
      obtain ⟨j_a, hjaLtSa, actJa, uJa, evJa, hNotOutJa, hWinJa⟩ :=
        staged_packet_has_stable_window run sa (sent_packet_in_outbox run hSaEv)
      rw [hSa] at hNotOutJa hWinJa
      -- Both `j_a` and `j_b` are internal steps at `x` (only `dispatch` ever appends a `.report` to `outbox`!).
      have hIsInt : ∀ {m : Nat} {act : Action Node Port} {u : Config Node Port} {e : Port} {v : Option Nat},
          r.events.get? m = some (act, u) →
          (e, Packet.report v) ∉ (r.stateAt m (.inl x)).outbox →
          (e, Packet.report v) ∈ (u (.inl x)).outbox →
          act = .internal x () := by
        intro m act u e v hEv hNot hIn
        have hP := (run.2 m act u hEv).2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [hP] at hIn; exact (hNot hIn).elim
        · cases act with
          | internal y _ =>
            rcases hP with ⟨rfl, _⟩; rfl
          | receive _ _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU] at hIn; exact (hNot hIn).elim
          | send _ _ =>
            rcases hP with ⟨_, _, _, hOut, hEqU⟩; rw [hEqU] at hIn
            exact (hNot (by rw [hOut]; exact List.mem_cons_of_mem _ hIn)).elim
          | respond _ y => cases y
          | stop _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU] at hIn; exact (hNot hIn).elim
          | invoke _ _ =>
            rcases hP with ⟨_, hEqU⟩; rw [hEqU] at hIn; unfold wakeInput at hIn
            by_cases hSt : (r.stateAt m (.inl x)).stopped = true
            · simp [hSt] at hIn; exact (hNot hIn).elim
            · simp [hSt] at hIn
              have hW : ∀ s : State Port, (e, Packet.report v) ∈ (wake (W.incident x) W.weight s).outbox →
                  (e, Packet.report v) ∈ s.outbox := by
                intro s hm; dsimp [wake] at hm; split at hm
                · split at hm
                  · exact hm
                  · dsimp [emit, select] at hm; rw [List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · exact h1
                    · cases h2
                · exact hm
              exact (hNot (hW _ hIn)).elim
      have hPostA : r.stateAt (j_a + 1) = uJa := by simp only [Path.stateAt, evJa]
      have hPostB : r.stateAt (j_b + 1) = uJb := by simp only [Path.stateAt, evJb]
      have hActJa := hIsInt evJa hNotOutJa (hPostA ▸ (hWinJa (j_a + 1) (Nat.lt_succ_self j_a) (Nat.succ_le_of_lt hjaLtSa)).1)
      have hActJb := hIsInt evJb hNotOutJb (hPostB ▸ (hWinJb (j_b + 1) (Nat.lt_succ_self j_b) (Nat.succ_le_of_lt hjbLtSb)).1)
      subst hActJa; subst hActJb
      have hjaEqJb : j_a = j_b := by
        rcases lt_trichotomy j_a j_b with h1 | hEq | h2
        · have hIn := (hWinJa j_b h1 hjbLtSa.le).1
          rw [internal_step_empty_outbox_oe run evJb] at hIn; simp at hIn
        · exact hEq
        · have hIn := (hWinJb j_a h2 (hjaLtSa.trans hLt).le).1
          rw [internal_step_empty_outbox_oe run evJa] at hIn; simp at hIn
      subst j_b
      rw [evJa] at evJb; injection evJb with hP; injection hP with _ hU; subst uJb
      -- At `j_a`, `outbox(j_a, x) = []`, and `uJa.outbox` contains BOTH `(ea, .report va)` and `(eb, .report vb)`
      -- with `sa < sb`, meaning `(uJa (.inl x)).outbox` has length ≥ 2 with two `.report` entries — impossible!
      -- Even simpler: `relayReport` appends at most ONE `.report` to `outbox`, so `uJa.outbox` has AT MOST ONE `.report`!
      -- Wait: at `sa`, `hSaEv` pops `(ea, .report va)`, leaving `(eb, .report vb)` in `ta.outbox` (`hWinJb (sa + 1)`),
      -- so `(uJa (.inl x)).outbox` has `countP (isReport) ≥ 2`, contradicting `dispatch` stages at most 1 `.report`!
      -- Let's check directly: `uJa.outbox` has at most 1 `.report` packet, while `sa < sb` sends two!
      -- Actually, `hOutEmpty : (r.stateAt j_a (.inl x)).outbox = []`, and `uJa.outbox` is built by `dispatch` from `[]`!
      -- Let's check `uJa.outbox.countP (fun x => match x.2 with | .report _ => true | _ => false) ≤ 1` vs `≥ 2`!
      -- Even shorter: `sent_packet_outbox_length` or just show `(uJa (.inl x)).outbox` has `ea` at head and NO other `.report`,
      -- wait: `receiveInitiate` can prepend `Initiate`s and then `probe` → `relayReport` appends 1 `.report`!
      -- Still, `countP isReport` on `uJa.outbox` is `≤ 1`! And `send` removes the head of `outbox` while `j_a < sa < sb`
      -- has NO internal steps in `(j_a, sb]` (since `hWinJb` keeps `outbox` nonempty on `(j_a, sb]`!), so `countP isReport`
      -- strictly decreases by 1 at `sa` and is still ≥ 1 at `sb`, hence ≥ 2 at `j_a + 1`!
      let hIsRep : Port × Packet → Bool := fun p => match p.2 with | .report _ => true | _ => false
      have hCountMono : ∀ m1 m2, j_a < m1 → m1 ≤ m2 → m2 ≤ sb →
          (r.stateAt m2 (.inl x)).outbox.countP hIsRep ≤ (r.stateAt m1 (.inl x)).outbox.countP hIsRep := by
        intro m1 m2 hm1 h12 h2b
        have hInd : ∀ d, m1 + d ≤ m2 →
            (r.stateAt (m1 + d) (.inl x)).outbox.countP hIsRep ≤ (r.stateAt m1 (.inl x)).outbox.countP hIsRep := by
          intro d; induction d with
          | zero => intro _; exact le_refl _
          | succ d ih =>
            intro hd
            have hPrev := ih (by omega)
            cases hEv : r.events.get? (m1 + d) with
            | none =>
              have hEq : r.stateAt (m1 + d + 1) = r.stateAt (m1 + d) := by simp [Path.stateAt, hEv]
              rw [← Nat.add_assoc, hEq]; exact hPrev
            | some next =>
              obtain ⟨act, u⟩ := next
              have hPost : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
              rw [← Nat.add_assoc, hPost]
              have hP := (run.2 (m1 + d) act u hEv).2 (.inl x)
              unfold Participates at hP; split at hP
              · rw [hP]; exact hPrev
              · cases act with
                | receive _ _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
                | respond _ y => cases y
                | stop _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
                | send e_s pkt_s =>
                  rcases hP with ⟨_, _, _, hOut, hEqU⟩
                  rw [hEqU]; rw [hOut, List.countP_cons] at hPrev
                  cases hIsRep (e_s, pkt_s) <;> simp at hPrev ⊢ <;> omega
                | internal _ _ =>
                  exfalso
                  have hIn := (hWinJb (m1 + d) (by omega) (by omega)).1
                  rcases hP with ⟨rfl, _⟩
                  rw [internal_step_empty_outbox_oe run hEv] at hIn; simp at hIn
                | invoke _ _ =>
                  rcases hP with ⟨_, hEqU⟩; rw [hEqU]; unfold wakeInput
                  by_cases hSt : (r.stateAt (m1 + d) (.inl x)).stopped = true
                  · simp [hSt]; exact hPrev
                  · simp [hSt]
                    by_cases hAsl : (r.stateAt (m1 + d) (.inl x)).phase = .asleep
                    · exfalso
                      have hIn := (hWinJb (m1 + d) (by omega) (by omega)).1
                      rw [(sleeping_quiet_at run (m1 + d) x hAsl).1] at hIn; simp at hIn
                    · have hW : ∀ s : State Port, s.phase ≠ .asleep → wake (W.incident x) W.weight s = s := by
                        intro s hs; dsimp [wake]; simp [hs]
                      rw [hW _ hAsl]; exact hPrev
        have hR := hInd (m2 - m1) (by omega)
        have hSub : m1 + (m2 - m1) = m2 := by omega
        rwa [hSub] at hR
      have hCountSaStep : (r.stateAt (sa + 1) (.inl x)).outbox.countP hIsRep + 1 =
          (r.stateAt sa (.inl x)).outbox.countP hIsRep := by
        have hPost : r.stateAt (sa + 1) = ta := by simp only [Path.stateAt, hSaEv]
        have hP := (run.2 sa (.send ea (.report va)) ta hSaEv).2 (.inl x)
        unfold Participates at hP
        simp only [show ¬ (PointToPoint.family (endpoints W.toLinks) (.inl x)).role
          (.send ea (.report va)) = .absent from by
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, hSa]] at hP
        rcases hP with ⟨_, _, _, hOut, hEqU⟩
        rw [hPost, hEqU, hOut, List.countP_cons]; simp [hIsRep]
      have hCountSbPos : 1 ≤ (r.stateAt sb (.inl x)).outbox.countP hIsRep := by
        have hIn := (hWinJb sb (hjaLtSa.trans hLt) (le_refl sb)).1
        exact List.countP_pos_iff.mpr ⟨(eb, .report vb), hIn, rfl⟩
      have hC1 := hCountMono (j_a + 1) sa (Nat.lt_succ_self j_a) (Nat.succ_le_of_lt hjaLtSa) hLt.le
      have hC2 := hCountMono (sa + 1) sb (by omega) (Nat.succ_le_of_lt hLt) (le_refl sb)
      have hGe2 : 2 ≤ (uJa (.inl x)).outbox.countP hIsRep := by rw [← hPostA]; omega
      -- Now show `(uJa (.inl x)).outbox.countP hIsRep ≤ 1`!
      have hEmptyJa := internal_step_empty_outbox_oe run evJa
      have hPJa := (run.2 j_a (.internal x ()) uJa evJa).2 (.inl x)
      unfold Participates at hPJa
      simp only [show ¬ (PointToPoint.family (endpoints W.toLinks) (.inl x)).role
        (.internal x ()) = .absent from by
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process]] at hPJa
      rcases hPJa with ⟨_, _, _, _, _, hEqU⟩
      dsimp [handle] at hEqU
      cases hHd : (r.stateAt j_a (.inl x)).inbox with
      | nil => rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU, hEmptyJa] at hGe2; simp at hGe2
      | cons hd tl =>
        obtain ⟨p_k, m_k⟩ := hd
        rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU] at hGe2
        have hDispLe : ∀ (s : State Port) q m, s.outbox.countP hIsRep = 0 →
            (dispatch (W.incident x) W.weight s q m).outbox.countP hIsRep ≤ 1 := by
          have hEmitNR : ∀ (s : State Port) e pkt, hIsRep (e, pkt) = false →
              (emit s e pkt).outbox.countP hIsRep = s.outbox.countP hIsRep := by
            intro s e pkt hf; dsimp [emit]; rw [List.countP_append, List.countP_singleton, hf]; simp
          have hEmitR : ∀ (s : State Port) e pkt,
              (emit s e pkt).outbox.countP hIsRep ≤ s.outbox.countP hIsRep + 1 := by
            intro s e pkt; dsimp [emit]; rw [List.countP_append, List.countP_singleton]; cases hIsRep (e, pkt) <;> simp
          have hSel : ∀ (s : State Port) e, (select s e).outbox = s.outbox := fun _ _ => rfl
          have hRej : ∀ (s : State Port) e, (rejectBasic s e).outbox = s.outbox := by
            intro s e; dsimp [rejectBasic]; split <;> rfl
          have hUpd : ∀ (s : State Port) e v, (updateBest s e v).outbox = s.outbox := by
            intro s e v; dsimp [updateBest]; split <;> rfl
          have hWake : ∀ (s : State Port), (wake (W.incident x) W.weight s).outbox.countP hIsRep = s.outbox.countP hIsRep := by
            intro s; dsimp [wake]; split
            · split
              · rfl
              · rw [hEmitNR _ _ _ rfl, hSel]
            · rfl
          have hRelay : ∀ (s : State Port), (relayReport s).outbox.countP hIsRep ≤ s.outbox.countP hIsRep + 1 := by
            intro s; dsimp [relayReport]; split
            · split
              · exact Nat.le_succ _
              · exact hEmitR _ _ _
            · exact Nat.le_succ _
          have hProbe : ∀ (s : State Port), (probe (W.incident x) W.weight s).outbox.countP hIsRep ≤ s.outbox.countP hIsRep + 1 := by
            intro s; dsimp [probe]; split
            · exact hRelay _
            · rw [hEmitNR _ _ _ rfl]; exact Nat.le_succ _
          have hFollow : ∀ (s : State Port), (followBest s).outbox.countP hIsRep = s.outbox.countP hIsRep := by
            intro s; dsimp [followBest]; split
            · rfl
            · split
              · exact hEmitNR _ _ _ rfl
              · rw [hEmitNR _ _ _ rfl, hSel]
          intro s q m hs0
          cases m with
          | connect l =>
            dsimp [dispatch, receiveConnect]; split
            · split
              · rw [hSel, hWake, hs0]; omega
              · split <;> rw [hEmitNR _ _ _ rfl, hSel, hWake, hs0] <;> omega
            · split
              · dsimp [defer]; rw [hWake, hs0]; omega
              · rw [hEmitNR _ _ _ rfl, hWake, hs0]; omega
          | initiate l f mode =>
            dsimp [dispatch, receiveInitiate]
            let brs := (W.incident x).filter fun e => e != q && s.status e == .branch
            have hMap0 : (List.map (fun e => (e, Packet.initiate l f mode)) brs).countP hIsRep = 0 := by
              rw [List.countP_eq_zero]; intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp [hIsRep]
            split
            · exact (hProbe _).trans (by simp [brs, List.countP_append, hs0, hMap0])
            · simp [brs, List.countP_append, hs0, hMap0]
          | test l f =>
            dsimp [dispatch, receiveTest]; split
            · dsimp [defer]; rw [hWake, hs0]; omega
            · split
              · rw [hEmitNR _ _ _ rfl, hWake, hs0]; omega
              · split
                · have h := hProbe (rejectBasic (wake (W.incident x) W.weight s) q)
                  rw [hRej, hWake, hs0] at h; exact h
                · rw [hEmitNR _ _ _ rfl, hRej, hWake, hs0]; omega
          | accept =>
            dsimp [dispatch]; have h := hRelay (updateBest {s with testing := none} q (some (W.weight q)))
            rw [hUpd] at h; dsimp only at h; omega
          | reject =>
            dsimp [dispatch]; have h := hProbe (rejectBasic s q)
            rw [hRej] at h; omega
          | report best =>
            dsimp [dispatch, receiveReport]; split
            · have h := hRelay (updateBest {s with reportsDue := s.reportsDue - 1} q best)
              rw [hUpd] at h; dsimp only at h; omega
            · split
              · dsimp [defer]; rw [hs0]; omega
              · split
                · rw [hFollow, hs0]; omega
                · split <;> rw [hs0] <;> omega
          | changeRoot =>
            dsimp [dispatch]; rw [hFollow, hs0]; omega
        have hLe1 := hDispLe {r.stateAt j_a (.inl x) with inbox := tl} p_k m_k (by simp [hEmptyJa])
        dsimp only at hLe1
        omega
    -- Now `sa < j_b < sb`! At `sa`, `x` has `phase = .settled`, `reportsDue = 0`, `testing = none`!
    -- Show that `(r.stateAt j_b (.inl x))` STILL has `reportsDue = 0` and `testing = none`, so `j_b` CANNOT stage a `.report`!
    -- Wait: can `j_b` stage a `.report` when `reportsDue = 0`, `testing = none`, and `phase ≠ .searching`?
    -- Check EVERY `dispatch` branch that calls `relayReport`:
    --   1. `receiveInitiate` (.searching) → ruled out by `hNoInst` (`sa < j_b < sb`)!
    --   2. `receiveTest` (crossed test) → requires `testing = some q` (impossible if `testing = none`!)!
    --   3. `accept` → requires buffered `Accept`, which by `buffered_test_reply_matches` (under `ProbeMessageInvariant` at `j_b < a`)
    --      requires `testing = some q` (impossible if `testing = none`!)!
    --   4. `reject` → requires buffered `Reject`, which by `buffered_test_reply_matches` requires `testing = some q`!
    --   5. `receiveReport` (non-parent) → `ChildReportDebit` at `j_b < a`, which by `counted_origins_exclude_zero_debit`
    --      requires `0 < reportsDue` (impossible if `reportsDue = 0`!)!
    -- And `testing = none ∧ reportsDue = 0` is PRESERVED on `[sa, j_b]` (because without `Initiate`, `testing` can only become
    -- `some` via `probe`, which is only called by `Initiate`/crossed-`Test`/`Reject`, and `reportsDue` can only increase via
    -- `Initiate`/searching-`absorb` — and `x` has `phase ≠ .searching` throughout `[sa, sb]` by `not_searching_persists_without_installation`!)!
    have hQuietPres : ∀ m, sa ≤ m → m ≤ j_b →
        (r.stateAt m (.inl x)).testing = none ∧ (r.stateAt m (.inl x)).reportsDue = 0 := by
      intro m hm1 hm2
      have hInd : ∀ d, sa + d ≤ j_b →
          (r.stateAt (sa + d) (.inl x)).testing = none ∧ (r.stateAt (sa + d) (.inl x)).reportsDue = 0 := by
        intro d; induction d with
        | zero => intro _; exact ⟨hSnapA.2.2.1, hSnapA.2.1⟩
        | succ d ih =>
          intro hd
          have hPrev := ih (by omega)
          have hNotS : (r.stateAt (sa + d) (.inl x)).phase ≠ .searching :=
            not_searching_persists_without_installation run (Nat.le_add_right sa d)
              (fun z h1 h2 => hNoInst z h1 (by omega)) (by rw [hSnapA.2.2.2.1]; simp)
          cases hEv : r.events.get? (sa + d) with
          | none =>
            have hEq : r.stateAt (sa + d + 1) = r.stateAt (sa + d) := by simp [Path.stateAt, hEv]
            rw [← Nat.add_assoc, hEq]; exact hPrev
          | some next =>
            obtain ⟨act, u⟩ := next
            have hPost : r.stateAt (sa + d + 1) = u := by simp only [Path.stateAt, hEv]
            rw [← Nat.add_assoc, hPost]
            have hP := (run.2 (sa + d) act u hEv).2 (.inl x)
            unfold Participates at hP; split at hP
            · rw [hP]; exact hPrev
            · cases act with
              | receive _ _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
              | send _ _ => rcases hP with ⟨_, _, _, _, hEqU⟩; rw [hEqU]; exact hPrev
              | respond _ y => cases y
              | stop _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
              | invoke _ _ =>
                rcases hP with ⟨_, hEqU⟩; rw [hEqU]; unfold wakeInput
                by_cases hSt : (r.stateAt (sa + d) (.inl x)).stopped = true
                · simp only [hSt, ↓reduceIte]; exact hPrev
                · simp only [hSt, Bool.false_eq_true, ↓reduceIte]
                  have hW : ∀ s : State Port, s.testing = none → s.reportsDue = 0 →
                      (wake (W.incident x) W.weight s).testing = none ∧ (wake (W.incident x) W.weight s).reportsDue = 0 := by
                    intro s ht hr; dsimp [wake]; split
                    · split <;> (dsimp [emit, select]; exact ⟨ht, by omega⟩)
                    · exact ⟨ht, hr⟩
                  exact hW _ hPrev.1 hPrev.2
              | internal y _ =>
                rcases hP with ⟨hyEq, _, _, _, _, hEqU⟩
                subst y
                dsimp [handle] at hEqU
                cases hHd : (r.stateAt (sa + d) (.inl x)).inbox with
                | nil => rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU]; exact hPrev
                | cons hd tl =>
                  obtain ⟨p_k, m_k⟩ := hd
                  rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU]
                  have hWakeQ : (wake (W.incident x) W.weight {r.stateAt (sa + d) (.inl x) with inbox := tl}).testing = none ∧
                      (wake (W.incident x) W.weight {r.stateAt (sa + d) (.inl x) with inbox := tl}).reportsDue = 0 ∧
                      (wake (W.incident x) W.weight {r.stateAt (sa + d) (.inl x) with inbox := tl}).phase ≠ .searching := by
                    dsimp [wake]; split
                    · split <;> (dsimp [emit, select]; exact ⟨hPrev.1, by omega, by intro h; cases h⟩)
                    · exact ⟨hPrev.1, hPrev.2, hNotS⟩
                  cases m_k with
                  | initiate l_k f_k mode_k =>
                    exact (hNoInst (sa + d) (by omega) (by omega) u p_k l_k f_k mode_k tl hEv hHd).elim
                  | connect l_k =>
                    dsimp [dispatch, receiveConnect]; split
                    · split
                      · exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                      · simp only [hWakeQ.2.2, ↓reduceIte]; exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                    · split <;> exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                  | test l_k f_k =>
                    dsimp [dispatch, receiveTest]; split
                    · exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                    · split
                      · exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                      · rw [hWakeQ.1]; simp only [reduceCtorEq, ↓reduceIte]
                        dsimp [emit, rejectBasic]; split <;> exact ⟨hWakeQ.1, hWakeQ.2.1⟩
                  | accept =>
                    exfalso
                    have hMat := buffered_test_reply_matches W.toLinks run (sa + d) (by rw [hHd]; exact List.mem_cons_self ..) rfl
                      (hEarlier (sa + d) (by omega)).ext.boundary.counts
                    rw [hPrev.1] at hMat; cases hMat.2
                  | reject =>
                    exfalso
                    have hMat := buffered_test_reply_matches W.toLinks run (sa + d) (by rw [hHd]; exact List.mem_cons_self ..) rfl
                      (hEarlier (sa + d) (by omega)).ext.boundary.counts
                    rw [hPrev.1] at hMat; cases hMat.2
                  | report best =>
                    dsimp [dispatch, receiveReport]; split
                    · exfalso
                      have hDeb : ChildReportDebit r x (sa + d) :=
                        ⟨p_k, best, u, tl, hEv, hHd, by assumption⟩
                      have hPos := counted_origins_exclude_zero_debit run
                        (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
                        (fun act k hk d => (hEarlier k (by omega)).ext.boundary.origins act d) hDeb
                      omega
                    · split
                      · dsimp [followBest]; split
                        · exact hPrev
                        · split <;> exact hPrev
                      · split <;> exact hPrev
                  | changeRoot =>
                    dsimp [dispatch, followBest]; split
                    · exact hPrev
                    · split <;> exact hPrev
      have hR := hInd (m - sa) (by omega)
      have hSub : sa + (m - sa) = m := by omega
      rwa [hSub] at hR
    have hQuietJb := hQuietPres j_b hsaLtJb.le (le_refl j_b)
    have hNotSJb : (r.stateAt j_b (.inl x)).phase ≠ .searching :=
      not_searching_persists_without_installation run hsaLtJb.le
        (fun z h1 h2 => hNoInst z h1 (h2.trans hjbLtSb)) (by rw [hSnapA.2.2.2.1]; simp)
    have hPostJb : r.stateAt (j_b + 1) = uJb := by simp only [Path.stateAt, evJb]
    have hInJb : (eb, Packet.report vb) ∈ (uJb (.inl x)).outbox :=
      hPostJb ▸ (hWinJb (j_b + 1) (Nat.lt_succ_self j_b) (Nat.succ_le_of_lt hjbLtSb)).1
    have hPJb := (run.2 j_b actJb uJb evJb).2 (.inl x)
    unfold Participates at hPJb; split at hPJb
    · rw [hPJb] at hInJb; exact hNotOutJb hInJb
    · cases actJb with
      | receive _ _ => rcases hPJb with ⟨_, hEqU⟩; rw [hEqU] at hInJb; exact hNotOutJb hInJb
      | send _ _ =>
        rcases hPJb with ⟨_, _, _, hOut, hEqU⟩; rw [hEqU] at hInJb
        exact hNotOutJb (by rw [hOut]; exact List.mem_cons_of_mem _ hInJb)
      | respond _ y => cases y
      | stop _ => rcases hPJb with ⟨_, hEqU⟩; rw [hEqU] at hInJb; exact hNotOutJb hInJb
      | invoke _ _ =>
        rcases hPJb with ⟨_, hEqU⟩; rw [hEqU] at hInJb; unfold wakeInput at hInJb
        by_cases hSt : (r.stateAt j_b (.inl x)).stopped = true
        · simp only [hSt, ↓reduceIte] at hInJb; exact hNotOutJb hInJb
        · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hInJb
          have hW : ∀ s : State Port, (eb, Packet.report vb) ∈ (wake (W.incident x) W.weight s).outbox →
              (eb, Packet.report vb) ∈ s.outbox := by
            intro s hm; dsimp [wake] at hm; split at hm
            · split at hm
              · exact hm
              · dsimp [emit, select] at hm; rw [List.mem_append, List.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact h1
                · cases h2
            · exact hm
          exact hNotOutJb (hW _ hInJb)
      | internal y _ =>
        rcases hPJb with ⟨hyEq, _, _, _, _, hEqU⟩
        subst y
        dsimp [handle] at hEqU
        cases hHd : (r.stateAt j_b (.inl x)).inbox with
        | nil => rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU] at hInJb; exact hNotOutJb hInJb
        | cons hd tl =>
          obtain ⟨p_k, m_k⟩ := hd
          rw [hHd] at hEqU; dsimp only [] at hEqU; rw [hEqU] at hInJb
          have hWakeOut : (eb, Packet.report vb) ∈ (wake (W.incident x) W.weight {r.stateAt j_b (.inl x) with inbox := tl}).outbox →
              (eb, Packet.report vb) ∈ (r.stateAt j_b (.inl x)).outbox := by
            intro hm; dsimp [wake] at hm; split at hm
            · split at hm
              · exact hm
              · dsimp [emit, select] at hm; rw [List.mem_append, List.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact h1
                · cases h2
            · exact hm
          have hWakeQ : (wake (W.incident x) W.weight {r.stateAt j_b (.inl x) with inbox := tl}).testing = none := by
            dsimp [wake]; split; · split <;> exact hQuietJb.1
            · exact hQuietJb.1
          cases m_k with
          | initiate l_k f_k mode_k =>
            exact hNoInst j_b hsaLtJb.le hjbLtSb uJb p_k l_k f_k mode_k tl evJb hHd
          | connect l_k =>
            dsimp [dispatch, receiveConnect] at hInJb; split at hInJb
            · split at hInJb
              · dsimp [emit, select] at hInJb; exact hNotOutJb (hWakeOut hInJb)
              · split at hInJb
                · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                  rcases hInJb with h1 | h2
                  · exact hNotOutJb (hWakeOut h1)
                  · cases h2
                · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                  rcases hInJb with h1 | h2
                  · exact hNotOutJb (hWakeOut h1)
                  · cases h2
            · split at hInJb
              · dsimp [defer] at hInJb; exact hNotOutJb (hWakeOut hInJb)
              · dsimp [emit] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                rcases hInJb with h1 | h2
                · exact hNotOutJb (hWakeOut h1)
                · cases h2
          | test l_k f_k =>
            dsimp [dispatch, receiveTest] at hInJb; split at hInJb
            · dsimp [defer] at hInJb; exact hNotOutJb (hWakeOut hInJb)
            · split at hInJb
              · dsimp [emit] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                rcases hInJb with h1 | h2
                · exact hNotOutJb (hWakeOut h1)
                · cases h2
              · rw [hWakeQ] at hInJb; simp only [reduceCtorEq, ↓reduceIte] at hInJb
                dsimp [emit, rejectBasic] at hInJb; split at hInJb
                · rw [List.mem_append, List.mem_singleton] at hInJb
                  rcases hInJb with h1 | h2
                  · exact hNotOutJb (hWakeOut h1)
                  · cases h2
                · rw [List.mem_append, List.mem_singleton] at hInJb
                  rcases hInJb with h1 | h2
                  · exact hNotOutJb (hWakeOut h1)
                  · cases h2
          | accept =>
            have hMat := buffered_test_reply_matches W.toLinks run j_b (by rw [hHd]; exact List.mem_cons_self ..) rfl
              (hEarlier j_b (hjbLtSb.trans hsbLt)).ext.boundary.counts
            rw [hQuietJb.1] at hMat; cases hMat.2
          | reject =>
            have hMat := buffered_test_reply_matches W.toLinks run j_b (by rw [hHd]; exact List.mem_cons_self ..) rfl
              (hEarlier j_b (hjbLtSb.trans hsbLt)).ext.boundary.counts
            rw [hQuietJb.1] at hMat; cases hMat.2
          | report best =>
            dsimp [dispatch, receiveReport] at hInJb; split at hInJb
            · have hDeb : ChildReportDebit r x j_b := ⟨p_k, best, uJb, tl, evJb, hHd, by assumption⟩
              have hPos := counted_origins_exclude_zero_debit run
                (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
                (fun act k hk d => (hEarlier k (by omega)).ext.boundary.origins act d) hDeb
              omega
            · split at hInJb
              · dsimp [followBest] at hInJb; split at hInJb
                · exact hNotOutJb hInJb
                · split at hInJb
                  · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                    rcases hInJb with h1 | h2
                    · exact hNotOutJb h1
                    · cases h2
                  · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                    rcases hInJb with h1 | h2
                    · exact hNotOutJb h1
                    · cases h2
              · split at hInJb <;> exact hNotOutJb hInJb
          | changeRoot =>
            dsimp [dispatch, followBest] at hInJb; split at hInJb
            · exact hNotOutJb hInJb
            · split at hInJb
              · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                rcases hInJb with h1 | h2
                · exact hNotOutJb h1
                · cases h2
              · dsimp [emit, select] at hInJb; rw [List.mem_append, List.mem_singleton] at hInJb
                rcases hInJb with h1 | h2
                · exact hNotOutJb h1
                · cases h2
  rcases lt_trichotomy s1 s2 with h1 | hEq | h2
  · exact (hNoLt h1 hs2Lt hSrc1 hSrc2 hSend1 hSend2 hLevEq).elim
  · exact hEq
  · exact (hNoLt h2 hs1Lt hSrc2 hSrc1 hSend2 hSend1 hLevEq.symm).elim

/-- Positive-level announcement forces the announcer to exit on the announced port. -/
private theorem announce_forces_exit_port_oe
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j0 z_i k_0 L_zi f_zi : Nat} {i : Node} {e q_zi : Port}
    {mode_zi : Mode} {u0 u_zi : Config Node Port} {tl0 tl_zi : List (Port × Packet)}
    (hj0LtZi : j0 < z_i) (hziLtA : z_i < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hSrcE : W.source e = i)
    (evJ0 : r.events.get? j0 = some (.internal i (), u0))
    (headJ0 : (r.stateAt j0 (.inl i)).inbox = (e, .connect k_0) :: tl0)
    (hReady0 : (wake (W.incident i) W.weight {r.stateAt j0 (.inl i) with inbox := tl0}).level ≤ k_0)
    (hMk0 : (wake (W.incident i) W.weight {r.stateAt j0 (.inl i) with inbox := tl0}).status e ≠ .basic)
    (evZi : r.events.get? z_i = some (.internal i (), u_zi))
    (hdZi : (r.stateAt z_i (.inl i)).inbox = (q_zi, .initiate L_zi f_zi mode_zi) :: tl_zi)
    (hLevEq : (r.stateAt j0 (.inl i)).level = (r.stateAt z_i (.inl i)).level)
    (hPos : 0 < (r.stateAt z_i (.inl i)).level) :
    q_zi = e := by
  subst hSrcE
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hj0LtA : j0 < a := hj0LtZi.trans hziLtA
  have hWL0 : (wake (W.incident (W.source e)) W.weight {r.stateAt j0 (.inl (W.source e)) with inbox := tl0}).level =
      (r.stateAt j0 (.inl (W.source e))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run j0 (W.source e)
        (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl))
  have hTagEq := wave_boundary_announce_tag_eq run distinct onePort
    hj0LtA hEarlier forestA evJ0 headJ0 (Or.inr hMk0) (hWL0 ▸ hReady0)
  have hExSic : ∃ s_ic < j0, ∃ l_ic u_ic, r.events.get? s_ic = some (.send e (.connect l_ic), u_ic) := by
    by_cases hAdj0 : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e)
    · obtain ⟨j_c0, hjc0Lt, hCompOr0, _⟩ := first_edge_completion_oe onePort hAdj0
      rcases hCompOr0 with hAtV0 | hAtI0
      · obtain ⟨l_ic, u_c0, tl_c0, evC0, headC0, _⟩ := hAtV0
        obtain ⟨_, s_ic, hsicLt, u_ic, hSendIc, _, _⟩ :=
          inbox_connect_has_level_witness run (headC0 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendIc
        exact ⟨s_ic, hsicLt.trans hjc0Lt, l_ic, u_ic, hSendIc⟩
      · exfalso
        obtain ⟨_, u_c0, tl_c0, evC0, headC0, hDoneC0⟩ := hAtI0
        have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
        have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
        generalize W.target (W.reverse e) = x at evC0 headC0 hDoneC0 h1
        generalize W.reverse (W.reverse e) = p0 at headC0 hDoneC0 h2
        subst h1; subst h2
        have hEq := completed_connect_index_unique run evC0 headC0 hDoneC0 evJ0 headJ0 (Or.inr hMk0)
        omega
    · have hNotAsl0 : (r.stateAt j0 (.inl (W.source e))).phase ≠ .asleep := by
        intro hAsl
        have hL0 := coreless_level_invariant.stateAt run j0 (W.source e)
          (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl)
        omega
      have hNotBasic0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .basic := by
        intro hB; apply hMk0; dsimp [wake]; simp only [hNotAsl0, ↓reduceIte]; exact hB
      have hLinked0 : InitiatesUseCompletedLinks W r j0 :=
        fun z hz => (hEarlier z (hz.trans hj0LtA)).ext.boundary.completedInitiate
      have hForest0 : (BranchGraph W (r.stateAt j0)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 hj0LtA.le)
      have hFreshRev0 : ¬ (CompletedJoinGraph W r j0).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
        rw [W.source_reverse, W.target_reverse]; exact fun h => hAdj0 h.symm
      have hCompJ0 : JoinCompletedAt W.toLinks r (W.reverse e) j0 := by
        refine ⟨k_0, u0, tl0, by rwa [W.target_reverse], by rwa [W.target_reverse, W.reverse_reverse], ?_⟩
        have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
        have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
        generalize W.target (W.reverse e) = x at h1 ⊢
        generalize W.reverse (W.reverse e) = p0 at h2 ⊢
        subst h1; subst h2; exact Or.inr hMk0
      have hNotRej0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .rejected := by
        have h := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j0)
          hCompJ0 hFreshRev0 hForest0 hLinked0).2
        rwa [W.target_reverse, W.reverse_reverse] at h
      have hBr0 : (r.stateAt j0 (.inl (W.source e))).status e = .branch := by
        cases hSt : (r.stateAt j0 (.inl (W.source e))).status e with
        | branch => rfl
        | basic => exact (hNotBasic0 hSt).elim
        | rejected => exact (hNotRej0 hSt).elim
      obtain ⟨q_c, hqcLt, actQc, stQc, pktQc, evQc, hCtrlQc, hInQc⟩ :=
        branch_mark_has_control_staging run j0 hBr0
      have hOutEmpty0 := internal_step_empty_outbox_oe run evJ0
      have hPostQc : (e, pktQc) ∈ (r.stateAt (q_c + 1) (.inl (W.source e))).outbox := by
        have hP : r.stateAt (q_c + 1) = stQc := by simp only [Path.stateAt, evQc]
        rwa [hP]
      obtain ⟨s_ic, _, hsicLt, u_ic, hSendIc⟩ :=
        outgoing_disappearance_has_send run (Nat.succ_le_of_lt hqcLt) hPostQc
          (by rw [hOutEmpty0]; simp)
      cases pktQc with
      | connect l_ic => exact ⟨s_ic, hsicLt, l_ic, u_ic, hSendIc⟩
      | initiate L_i f_i mode_i =>
        exfalso
        exact hAdj0 (completed_join_graph_mono W hsicLt.le
          ((hEarlier s_ic (hsicLt.trans hj0LtA)).ext.boundary.completedInitiate e L_i f_i mode_i u_ic hSendIc))
      | _ => cases hCtrlQc
  obtain ⟨s_ic, hsicLtJ0, l_ic, u_ic, hSendIc⟩ := hExSic
  have hNoInstSicJ0 : NoInstallation r (W.source e) s_ic j0 := by
    intro z hsicLeZ hzLtJ0 u_z q_z L_z f_z mode_z tl_z evZ hdZ
    obtain ⟨z1, hsicLeZ1, hz1LtJ0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
      first_installation_oe ⟨z, hsicLeZ, hzLtJ0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
    have hsicLtZ1 : s_ic < z1 := by
      rcases Nat.eq_or_lt_of_le hsicLeZ1 with rfl | hLt
      · rw [hSendIc] at evZ1; cases evZ1
      · exact hLt
    have hqZ1Eq : q_z1 = e :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := a) (le_refl a) hsicLtZ1 (hz1LtJ0.trans hj0LtA)
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendIc hNoInstZ1 evZ1 hdZ1
    subst q_z1
    obtain ⟨_, c_v0, hcv0LtJ0, u_cv0, hSendCv0, _, _⟩ :=
      inbox_connect_has_level_witness run (headJ0 ▸ List.mem_cons_self ..)
    have hNoExitV0 := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hj0LtA hcv0LtJ0 hEarlier forestA evJ0 headJ0 (Or.inr hMk0) hSendCv0
    obtain ⟨_, d_z1, hdz1Lt, _, hRecvZ1⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
    obtain ⟨s_v1, hsv1Lt, u_sv1, hSendSv1, _⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse e) run hRecvZ1
    obtain ⟨j_v1, hjv1LtSv1, u_jv1, q_v1, pkt_v1, tl_v1, evJv1, headJv1, hOrigJv1⟩ :=
      sent_initiate_has_origin run hSendSv1
    rw [W.source_reverse] at evJv1 headJv1 hOrigJv1
    obtain ⟨q_v0, hqv0LtCv0, actQv0, stQv0, evQv0, hAbsQv0, hWinQv0⟩ :=
      sent_connect_has_staging_snapshot run hSendCv0
    have hNotBrQv0 : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) ≠ .branch := by
      have hPost : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
      have hM := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
      rw [hPost] at hM
      have h := connect_generation_requires_unselected run evQv0 hAbsQv0 hM
      rwa [W.source_reverse] at h
    have hjv1LtJ0 : j_v1 < j0 := hjv1LtSv1.trans (hsv1Lt.trans (hdz1Lt.trans hz1LtJ0))
    have hjv1LtA : j_v1 < a := hjv1LtJ0.trans hj0LtA
    have hBrJv1 : HasBranch (r.stateAt (j_v1 + 1)) (W.target e) (W.reverse e) := by
      cases hOrigJv1 with
      | forward _ hBr _ => exact branch_persists run.2 (Nat.le_succ j_v1) hBr
      | absorb hLow _ =>
        have hP : r.stateAt (j_v1 + 1) = u_jv1 := by simp only [Path.stateAt, evJv1]
        rw [HasBranch, hP, service_head_effect run.2 evJv1 headJv1]
        dsimp [dispatch, receiveConnect]; simp only [hLow, ↓reduceIte]
        cases (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).core with
        | none => simp [select]
        | some _ =>
          by_cases hS : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).phase = .searching <;>
            simp [hS, emit, select]
      | announce _ hMk =>
        have hAdj1 : (CompletedJoinGraph W r (j_v1 + 1)).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e, rfl, rfl, j_v1, Nat.lt_succ_self j_v1, _, u_jv1, tl_v1, evJv1, headJv1, Or.inr hMk⟩
        have hF1 := forestA.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt hjv1LtA))
        have hL1 : InitiatesUseCompletedLinks W r (j_v1 + 1) :=
          fun t0 ht0 => (hEarlier t0 (ht0.trans_le (Nat.succ_le_of_lt hjv1LtA))).ext.boundary.completedInitiate
        exact (completed_link_marks_both_ends run distinct onePort hAdj1 hF1 hL1).2
    have hqv0LeJv1 : q_v0 ≤ j_v1 := by
      by_contra hLt
      exact hNotBrQv0 (branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrJv1)
    have hLevVJv1 : (r.stateAt j_v1 (.inl (W.target e))).level = k_0 := by
      have hLevCv0 : (r.stateAt c_v0 (.inl (W.target e))).level = k_0 := by
        have h := (sent_connect_advertises_level run hSendCv0).symm
        rwa [W.source_reverse] at h
      by_cases hLe : j_v1 ≤ c_v0
      · rcases Nat.eq_or_lt_of_le hqv0LeJv1 with rfl | hLt
        · have hNoQ : NoInstallation r (W.target e) q_v0 c_v0 := by
            intro t0 ht1 ht2 u0 p0 L0 f0 m0 tl0 ev0 hd0
            rcases Nat.eq_or_lt_of_le ht1 with rfl | hLt0
            · have hPost : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
              have hMem := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
              rw [hPost, W.source_reverse] at hMem
              rw [evQv0] at ev0; cases ev0
              have hOutE := internal_step_empty_outbox_oe run evQv0
              rw [service_head_effect run.2 evQv0 hd0] at hMem
              dsimp [dispatch, receiveInitiate] at hMem
              cases m0 with
              | settled =>
                simp only [hOutE, List.nil_append] at hMem
                rcases List.mem_map.mp hMem with ⟨_, _, hEq⟩; cases hEq
              | searching =>
                simp only [↓reduceIte] at hMem; dsimp [probe] at hMem
                cases hMin : least W.weight ((W.incident (W.target e)).filter fun p => (r.stateAt q_v0 (.inl (W.target e))).status p == .basic) with
                | none =>
                  simp only [hMin, relayReport] at hMem; split at hMem
                  · dsimp [emit] at hMem; rw [hOutE, List.nil_append] at hMem
                    rcases List.mem_append.mp hMem with h1 | h2
                    · rcases List.mem_map.mp h1 with ⟨_, _, hEq⟩; cases hEq
                    · simp at h2
                  · rw [hOutE, List.nil_append] at hMem
                    rcases List.mem_map.mp hMem with ⟨_, _, hEq⟩; cases hEq
                | some bp =>
                  simp only [hMin, emit] at hMem; rw [hOutE, List.nil_append] at hMem
                  rcases List.mem_append.mp hMem with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨_, _, hEq⟩; cases hEq
                  · simp at h2
            · have hMem := (hWinQv0 t0 hLt0 ht2.le).1
              rw [W.source_reverse, internal_step_empty_outbox_oe run ev0] at hMem; cases hMem
          exact (level_core_const_oe run hqv0LtCv0.le hNoQ).1.symm.trans hLevCv0
        · have hM2 := (hWinQv0 j_v1 hLt hLe).2.2.1
          rwa [W.source_reverse] at hM2
      · have hC := (level_core_const_oe run (Nat.le_of_not_ge hLe)
          (fun t0 ht1 ht2 => hNoExitV0.1 t0 ht1 (ht2.trans (hjv1LtJ0.trans (Nat.lt_succ_self j0))))).1
        exact hC.trans hLevCv0
    have hLz1LeJ0 : L_z1 ≤ k_0 := by
      have hPost : (r.stateAt (z1 + 1) (.inl (W.source e))).level = L_z1 := by
        have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
        rw [hP, service_head_effect run.2 evZ1 hdZ1]; exact dispatch_initiate_sets_level_oe _ _ _ _ _ _ _
      have hM := level_mono_le_oe run (W.source e) hEarlier (Nat.succ_le_of_lt hz1LtJ0) hj0LtA.le
      change (r.stateAt (z1 + 1) (.inl (W.source e))).level ≤ _ at hM
      omega
    cases hOrigJv1 with
    | forward _ _ _ =>
      have hStr := strict_initiate_wave_strict_install run (hEarlier j_v1 hjv1LtA).wave headJv1
      omega
    | announce _ _ =>
      have hWL1 : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).level =
          (r.stateAt j_v1 (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v1 (W.target e)
            (sleeping_core_invariant.stateAt run j_v1 (W.target e) hAsl))
      omega
    | absorb hLow1 _ =>
      have hWL1 : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).level =
          (r.stateAt j_v1 (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v1 (W.target e)
            (sleeping_core_invariant.stateAt run j_v1 (W.target e) hAsl))
      rw [hWL1, hLevVJv1] at hLow1
      have hDoneV1 : JoinCompletedAt W.toLinks r e j_v1 :=
        ⟨_, u_jv1, tl_v1, evJv1, headJv1, Or.inl (by rwa [hWL1, hLevVJv1])⟩
      have hAdjJ0' : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e, rfl, rfl, j_v1, hjv1LtJ0, hDoneV1⟩
      obtain ⟨j_c1, hjc1Lt, hCompOr1, hFreshC1⟩ := first_edge_completion_oe onePort hAdjJ0'
      have hjc1Eq : j_c1 = j_v1 := by
        rcases hCompOr1 with hAtV1 | hAtI1
        · obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtV1
          exact completed_connect_index_unique run evC1 headC1 hDoneC1 evJv1 headJv1
            (Or.inl (by rwa [hWL1, hLevVJv1]))
        · exfalso
          obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtI1
          have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
          have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
          generalize W.target (W.reverse e) = x at evC1 headC1 hDoneC1 h1
          generalize W.reverse (W.reverse e) = p0 at headC1 hDoneC1 h2
          subst h1; subst h2
          have hEq := completed_connect_index_unique run evC1 headC1 hDoneC1 evJ0 headJ0 (Or.inr hMk0)
          omega
      subst j_c1
      have hNotRejQv0 : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) ≠ .rejected :=
        (first_completed_edge_cannot_have_prior_rejection W run distinct hqv0LeJv1
          hDoneV1 hFreshC1 (forestA.anti (branch_graph_mono W run.2 hjv1LtA.le))
          (fun t0 ht0 => (hEarlier t0 (ht0.trans hjv1LtA)).ext.boundary.completedInitiate)).2
      have hBasicQv0 : (r.stateAt q_v0 (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
        rw [W.source_reverse]
        cases hSt : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) with
        | basic => rfl
        | branch => exact (hNotBrQv0 hSt).elim
        | rejected => exact (hNotRejQv0 hSt).elim
      have hPostQv0 : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
      have hMemQv0 := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
      rw [hPostQv0] at hMemQv0
      rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqv0LeJv1
          evQv0 hAbsQv0 hMemQv0 hBasicQv0
          (fun t0 ht0 => (hEarlier t0 (by omega)).ext.boundary.counts)
          (fun t0 ht0 => (hEarlier t0 (by omega)).ext.quietWave) with
        hLeI | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
      · rw [W.target_reverse] at hLeI
        obtain ⟨_, c_i1, _, u_ci1, hSendCi1, _, _⟩ :=
          inbox_connect_has_level_witness run (headJv1 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendCi1
        have hEqS := connect_send_index_unique run hSendIc hSendCi1
        rw [hEqS, hSendCi1] at hSendIc
        injection hSendIc with hP1; injection hP1 with hA1 _; injection hA1 with _ hPk1
        injection hPk1 with hLicEq
        have hLevSic : (r.stateAt s_ic (.inl (W.source e))).level = l_ic := by
          have h := (sent_connect_advertises_level run (hEqS.symm ▸ hSendCi1)).symm
          omega
        have hLevZ1Eq : (r.stateAt z1 (.inl (W.source e))).level = l_ic :=
          (level_core_const_oe run hsicLeZ1 hNoInstZ1).1.trans hLevSic
        have hMonoJv1Z1 := level_mono_le_oe run (W.source e) hEarlier
          (hjv1LtSv1.trans (hsv1Lt.trans hdz1Lt)).le (hz1LtJ0.trans hj0LtA).le
        omega
      · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
          (hEarlier d_drop (by omega)).wave _))
  have hNoInstJ0Zi : NoInstallation r (W.source e) j0 z_i :=
    no_installation_of_level_eq_oe run hEarlier hziLtA.le hLevEq
  have hNoInstSicZi : NoInstallation r (W.source e) s_ic z_i := by
    intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
    by_cases htLt : t0 < j0
    · exact hNoInstSicJ0 t0 ht1 htLt u0 q0 L0 f0 m0 tl0 ev0 hd0
    · exact hNoInstJ0Zi t0 (Nat.le_of_not_lt htLt) ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
  exact wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
    (j := a) (le_refl a) (hsicLtJ0.trans hj0LtZi) hziLtA
    hEarlier forestA hNoDoubleA hCRParA hFreshA
    hSendIc hNoInstSicZi evZi hdZi

/-- If `trace : WinningComparisonReportTrace W r j k_w` wins in `(l, some f)` (`0 < l`,
`k_w < a`) with `trace.parent = W.reverse e_core` (`W.source e_core = i`, `W.target e_core = j`),
then no `ChangeRootTrigger` at `(x, st)` (`st < a`) in `(l, some f)` can lie on `i`'s side of
`cut := (CompletedJoinGraph W r a).deleteEdges {s(i, j)}`. -/
private theorem trigger_cannot_lie_on_peer_side_oe
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f k_w : Nat} {i j : Node} {e_core : Port}
    (hlPos : 0 < l) (hkwLtA : k_w < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hSrcCore : W.source e_core = i) (hTgtCore : W.target e_core = j)
    (hAdjA : (CompletedJoinGraph W r a).Adj i j)
    (hWinJ : WinningParentReportAt r j k_w)
    (hLevJ : (r.stateAt k_w (.inl j)).level = l)
    (hCoreJ : (r.stateAt k_w (.inl j)).core = some f)
    (hParJ : (r.stateAt k_w (.inl j)).parent = some (W.reverse e_core)) :
    ∀ st, st < a → ∀ x u_x p_x m_x tl_x,
      ((CompletedJoinGraph W r a).deleteEdges {s(i, j)}).Reachable i x →
      r.events.get? st = some (.internal x (), u_x) →
      (r.stateAt st (.inl x)).inbox = (p_x, m_x) :: tl_x →
      ChangeRootTrigger (r.stateAt st (.inl x)) p_x m_x →
      (r.stateAt st (.inl x)).level = l →
      (r.stateAt st (.inl x)).core = some f → False := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hAcycH : (CompletedJoinGraph W r a).IsAcyclic := forestA.anti (completed_join_graph_le_branch W run a)
  have hBridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH hAdjA
  rw [SimpleGraph.isBridge_iff] at hBridge
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro hstLtA x u_x p_x m_x tl_x hReachX evSt hdSt hTrigSt hLevSt hCoreSt
    rcases hTrigSt with hCR | ⟨v_r, hRep, hParX, hNotSX, hImpX⟩
    · -- `m_x = .changeRoot`: apply `ChangeRootFromParentAt W r st`!
      subst hCR
      obtain ⟨hParX, orig_cr, hWireCr, hPktCr, s_rep, d_rep, a_bh, j_y, u_rep, u_drep, u_a, u_y, v_y,
        tail_a, labels_a, p_y, m_y, tail_y, hsLtD, hdLtA, haLtJy, hjyLtScr, hscrLtSt,
        hNoInstX, hNoInstY, hSendRep, hRecRep, hMatchRep, evA_bh, hOccA, hdA_bh, hNonParA,
        evJy, hdJy, hTrigJy, _⟩ := (hMaster st hstLtA).2.1 x p_x u_x tl_x evSt hdSt
      set y := W.target p_x
      have hpxSrc : W.source p_x = x := (inbox_packet_has_receive run st (hdSt ▸ List.mem_cons_self ..)).1
      -- Show `y` is in `(l, some f)` at `j_y`!
      have hDebA : ChildReportDebit r y a_bh := ⟨W.reverse p_x, some v_y, u_a, tail_a, evA_bh, hdA_bh, hNonParA⟩
      have hOrigA : CountedDebitOrigin W.toLinks r y a_bh :=
        Classical.choice ((hEarlier a_bh (by omega)).ext.boundary.origins y hDebA)
      have hPortEq : hOrigA.debit.port = W.reverse p_x := by
        have hL2 := hOrigA.debit.head; rw [hOccA] at hL2
        injection hL2 with hP2 _
        exact (Prod.mk.inj (Prod.mk.inj hP2).2).1.symm
      have hReqLtA : hOrigA.epoch.requestSend < a_bh := hOrigA.before
      have hAdjXY : (CompletedJoinGraph W r a).Adj x y := by
        have hEvS := hOrigA.epoch.sendEvent; rw [hPortEq] at hEvS
        have hAdj1 := (hEarlier hOrigA.epoch.requestSend (by omega)).ext.boundary.completedInitiate
          (W.reverse p_x) _ _ _ _ hEvS
        rw [W.source_reverse, W.target_reverse, hpxSrc] at hAdj1
        exact completed_join_graph_mono W (by omega) hAdj1.symm
      have hSendMatch : hOrigA.debit.sentAt = s_rep := by
        have hL1 := hOrigA.debit.head; rw [hOccA] at hL1
        injection hL1 with hPair _
        have hDelEq : hOrigA.debit.deliveredAt = d_rep := (Prod.mk.inj hPair).1.symm
        have hOrd1 : WireOccurrenceMatch r p_x hOrigA.debit.sentAt d_rep := by
          rw [← hDelEq, ← W.reverse_reverse p_x, ← hPortEq]
          exact hOrigA.debit.matchOrdinal
        have hSend1 := hOrigA.debit.sendEvent
        rw [hPortEq, W.reverse_reverse] at hSend1
        exact wire_occurrence_send_unique hSend1 hSendRep hOrd1 hMatchRep
      -- From `hOrigA.epoch`: `x` was at `(l, some f)` at `s_rep` (since `NoInstallation r x s_rep st`),
      -- so `hOrigA.epoch.level = l` and `hOrigA.epoch.core = f`!
      have hStateSrep := level_core_const_oe run (hsLtD.trans (hdLtA.trans (haLtJy.trans (hjyLtScr.trans hscrLtSt)))).le hNoInstX
      have hLevSrep : (r.stateAt s_rep (.inl x)).level = l := hStateSrep.1.symm.trans hLevSt
      have hCoreSrep : (r.stateAt s_rep (.inl x)).core = some f := hStateSrep.2.symm.trans hCoreSt
      have hStableX : NoInstallation r x (hOrigA.epoch.installation + 1) s_rep := by
        have hSt := hOrigA.epoch.stable
        rw [hSendMatch, hPortEq, W.target_reverse, hpxSrc] at hSt; exact hSt
      have hInstX := level_core_const_oe run (Nat.succ_le_of_lt (hSendMatch ▸ hOrigA.epoch.beforeReport)) hStableX
      have hPostInst : (r.stateAt (hOrigA.epoch.installation + 1) (.inl x)).level = hOrigA.epoch.level ∧
          (r.stateAt (hOrigA.epoch.installation + 1) (.inl x)).core = some hOrigA.epoch.core := by
        have hEvI := hOrigA.epoch.installationEvent
        have hHdI := inbox_occurrences_erase W.toLinks run (W.target hOrigA.debit.port) hOrigA.epoch.installation
        rw [hOrigA.epoch.installationHead, List.map_cons] at hHdI
        rw [hPortEq, W.target_reverse, hpxSrc] at hEvI hHdI
        have hP : r.stateAt (hOrigA.epoch.installation + 1) = hOrigA.epoch.installedState := by simp only [Path.stateAt, hEvI]
        rw [hP, service_head_effect run.2 hEvI hHdI.symm]
        exact ⟨dispatch_initiate_sets_level_oe .., dispatch_initiate_sets_core_oe ..⟩
      have hEpochLev : hOrigA.epoch.level = l := hPostInst.1.symm.trans (hInstX.1.symm.trans hLevSrep)
      have hEpochCore : hOrigA.epoch.core = f := Option.some.inj (hPostInst.2.symm.trans (hInstX.2.symm.trans hCoreSrep))
      -- `hOrigA.counted` gives `y` sent `(W.reverse p_x, .initiate l f .searching)` at `hOrigA.epoch.requestSend` with `level = l`!
      have hLevReq : (r.stateAt hOrigA.epoch.requestSend (.inl y)).level = l := by
        obtain ⟨e_c, l_c, f_c, t_c, hEvC, hSrcC, hLevC⟩ := hOrigA.counted
        rw [hOrigA.epoch.sendEvent] at hEvC
        injection hEvC with hP; injection hP with hAct _; injection hAct with _ hPkt; injection hPkt with hL _ _
        rw [← hL] at hLevC; exact hLevC.symm.trans hEpochLev
      have hCoreReq : (r.stateAt hOrigA.epoch.requestSend (.inl y)).core = some f := by
        have hEvS := hOrigA.epoch.sendEvent
        rw [hPortEq] at hEvS
        rcases sent_initiate_advertises_current_tag_or_successor run hEvS with ⟨hC, _⟩ | ⟨hS, _⟩
        · rw [W.source_reverse, hEpochCore] at hC; exact hC
        · rw [W.source_reverse, hEpochLev] at hS
          change l = (r.stateAt hOrigA.epoch.requestSend (.inl y)).level + 1 at hS; omega
      -- `NoInstallation r y hOrigA.epoch.requestSend a_bh` (from `hOrigA.epoch.requestSend < a_bh` and `reportsDue` / `metadata`?
      -- Even simpler: `CountedDebitOrigin` in `AsyncGHSWaveBoundaryConnectTracing.lean` has `hNoInstReqA` — or wait:
      -- `level(hOrigA.epoch.requestSend, y) = l` and `level(a_bh, y) = l`? Wait: we know `hOrigA.epoch.requestSend < a_bh < j_y < st`!
      -- Does `y` have `NoInstallation` between `requestSend` and `a_bh`?
      -- Check! If `y` exited `(l, some f)` at `z_y ∈ [requestSend, a_bh)`, then `level(a_bh, y) > l`, so `level(j_y, y) > l`!
      -- Wait: at `a_bh < j_y < st`, `y` debited `x`'s `Report` at `a_bh`! Could `y` have exited `(l, some f)` BEFORE `a_bh`?!
      -- NO!! If `y` exited `(l, some f)` at `z_y < a_bh < a`, then by `exit_gives_winning_report` (earlier GHS + 480 + 481),
      -- there is `k_w' < z_y < a_bh` with `WinningParentReportAt` in `(l, some f)`!
      -- By `wave_boundary_winning_report_excludes_counted_debit` (earlier GHS!), NO `CountedDebitOrigin` at `a_bh ≥ k_w'` can exist in `(l, some f)`!
      -- Contradiction with `hOrigA` at `a_bh`!!
      have hNoInstReqA : NoInstallation r y hOrigA.epoch.requestSend a_bh := by
        intro z hz1 hz2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        obtain ⟨z1, hreqLeZ1, hz1LtA, hNoZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
          first_installation_oe ⟨z, hz1, hz2, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
        have hStateZ1 := level_core_const_oe run hreqLeZ1 hNoZ1
        have hEx : ∃ m, m ≤ z1 ∧ ∃ w u_m q_m L_m f_m mode_m tl_m,
            (r.stateAt m (.inl w)).level = l ∧ (r.stateAt m (.inl w)).core = some f ∧
            r.events.get? m = some (.internal w (), u_m) ∧
            (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m :=
          ⟨z1, le_refl z1, y, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, hStateZ1.1.trans hLevReq, hStateZ1.2.trans hCoreReq, evZ1, hdZ1⟩
        classical
        let m_min := Nat.find hEx
        obtain ⟨hmMinLe, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min, hLMin, hCMin, evMin, hdMin⟩ := Nat.find_spec hEx
        have hMinP : ∀ m' < m_min, ∀ w' u' q' L' f'' mode'' tl',
            (r.stateAt m' (.inl w')).level = l → (r.stateAt m' (.inl w')).core = some f →
            r.events.get? m' = some (.internal w' (), u') →
            (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' → False :=
          fun m' hm' w' u' q' L' f'' mode'' tl' h1 h2 h3 h4 =>
            Nat.find_min hEx hm' ⟨(hm'.trans_le hmMinLe).le, w', u', q', L', f'', mode'', tl', h1, h2, h3, h4⟩
        obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
          wave_boundary_minimal_fragment_exit_at_connect run distinct onePort (j := a) (le_refl a)
            hEarlier forestA (fun k hk => (hMaster k hk).1) (fun k hk => (hMaster k hk).2.1)
            (fun k hk => (hMaster k hk).2.2) l hlPos f m_min w_min q_min u_min L_min f_min mode_min tl_min
            (by omega) hLMin hCMin evMin hdMin hMinP
        have hSrcQm : W.source q_min = w_min := (inbox_packet_has_receive run m_min (hdMin ▸ List.mem_cons_self ..)).1
        obtain ⟨k_w', hkw'LtSc, x_w', hWin', hLevW', hCoreW'⟩ :=
          wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a) (by omega) hlPos
            hEarlier (fun k hk => (hMaster k hk).2.1) hSendSc (by rwa [hSrcQm])
        exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort (j := a) (le_refl a)
          (by omega) (by omega) (by omega) hlPos hEarlier forestA (fun k hk => (hMaster k hk).1)
          (fun k hk => (hMaster k hk).2.1) (fun k hk => (hMaster k hk).2.2) hWin' hLevW' hCoreW'
          hOrigA hEpochLev hEpochCore
      have hNoInstReqJy : NoInstallation r y hOrigA.epoch.requestSend j_y := by
        intro z hz1 hz2
        by_cases hLt : z < a_bh
        · exact hNoInstReqA z hz1 hLt
        · exact hNoInstY z (Nat.le_of_not_lt hLt) hz2
      have hStateJy := level_core_const_oe run (hReqLtA.trans haLtJy).le hNoInstReqJy
      have hLevJy : (r.stateAt j_y (.inl y)).level = l := hStateJy.1.trans hLevReq
      have hCoreJy : (r.stateAt j_y (.inl y)).core = some f := hStateJy.2.trans hCoreReq
      by_cases hEdgeEq : s(x, y) = s(i, j)
      · rw [Sym2.eq_iff] at hEdgeEq
        rcases hEdgeEq with ⟨hXeqI, hYeqJ⟩ | ⟨hXeqJ, _⟩
        · have hpxEq : p_x = e_core := onePort (hpxSrc.trans (hXeqI.trans hSrcCore.symm)) (hYeqJ.trans hTgtCore.symm)
          have hParJyNe : (r.stateAt j_y (.inl j)).parent ≠ some (W.reverse e_core) := by
            have hMeta := metadata_preserved_without_installation run haLtJy.le hNoInstY
            rw [← hYeqJ, ← hpxEq, hMeta.2.2]; exact hNonParA
          have hLevJyJ : (r.stateAt j_y (.inl j)).level = l := hYeqJ ▸ hLevJy
          have hParJyEq : (r.stateAt j_y (.inl j)).parent = some (W.reverse e_core) := by
            rcases le_total j_y k_w with hLe | hLe
            · have hNo := no_installation_of_level_eq_oe run hEarlier hkwLtA.le (hLevJyJ.trans hLevJ.symm)
              have hMeta := metadata_preserved_without_installation run hLe hNo
              exact hMeta.2.2.symm.trans hParJ
            · have hNo := no_installation_of_level_eq_oe run hEarlier (by omega : j_y ≤ a) (hLevJ.trans hLevJyJ.symm)
              have hMeta := metadata_preserved_without_installation run hLe hNo
              exact hMeta.2.2.trans hParJ
          exact hParJyNe hParJyEq
        · exact hBridge (hXeqJ ▸ hReachX)
      · -- `s(x, y) ≠ s(i, j)`: `cut.Adj x y`, so `cut.Reachable i y`! Apply IH to `(y, j_y)`!
        have hCutXY : ((CompletedJoinGraph W r a).deleteEdges {s(i, j)}).Adj x y :=
          ⟨hAdjXY, by rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; exact fun h => hEdgeEq h.1⟩
        exact ih j_y (hjyLtScr.trans hscrLtSt) (by omega) y u_y p_y m_y tail_y
          (hReachX.trans hCutXY.reachable) evJy hdJy hTrigJy hLevJy hCoreJy
    · -- `WinningParentReportAt r x st`: by the preceding GHS lemma (`wave_boundary_at_most_one_winning_report_per_core`), `x = j`!
      have hWinX : WinningParentReportAt r x st := ⟨p_x, v_r, u_x, tl_x, evSt, hRep ▸ hdSt, hParX, hNotSX, hImpX⟩
      have hEq := wave_boundary_at_most_one_winning_report_per_core run distinct onePort
        hstLtA hkwLtA hEarlier forestA (hMaster st hstLtA).2.2 (hMaster k_w hkwLtA).2.2
        hWinX hWinJ hLevSt hLevJ hCoreSt hCoreJ
      rw [hEq.1] at hReachX
      exact hBridge hReachX

/-- Unconditional refutation of Component 5 (`origins` Case 2: late replacement
`epoch.requestSend < replacement.installation`) of `WaveBoundaryCertificate` at
the minimal failure index `a`. -/
theorem wave_boundary_origins_late_replacement_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat} {i : Node}
    (haPos : 0 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (debit : ReportDebitOccurrence W.toLinks r i a)
    (epoch : DebitRequestEpoch debit)
    {a0 : Nat} (ha0Lt : a0 < epoch.requestSend)
    (hAnnA0 : CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level)
    {q : Port} (hqSrc : W.source q = i) (hqNe : q ≠ debit.port)
    (replacement : ParentInstallation W.toLinks r a q)
    (hReqLtRep : epoch.requestSend < replacement.installation) : False := by
  classical
  set l := epoch.level
  set f := W.weight debit.port
  set j := W.target debit.port
  have hpSrc : W.source debit.port = i := by
    have hEr := inbox_occurrences_erase W.toLinks run i a
    rw [debit.head, List.map_cons] at hEr
    exact (inbox_packet_has_receive run a (hEr.symm ▸ List.mem_cons_self ..)).1
  have hReqLtA : epoch.requestSend < a := hReqLtRep.trans replacement.installedBeforeObservation
  have ha0LtA : a0 < a := ha0Lt.trans hReqLtA
  have hRepLtA : replacement.installation < a := replacement.installedBeforeObservation
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  -- Step 1: Unpack `hAnnA0`, get `0 < l`, `level(a0, i) = l - 1`, and `epoch.core = f`!
  obtain ⟨k_a0, tl_a0, u_a0, evA0, hdA0, hNotBasicA0, hReadyA0, hLA0⟩ := hAnnA0
  rw [hpSrc] at evA0 hdA0 hNotBasicA0 hReadyA0 hLA0
  have hlPos : 0 < l := by omega
  have hWLA0 : (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).level =
      (r.stateAt a0 (.inl i)).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run a0 i (sleeping_core_invariant.stateAt run a0 i hAsl))
  have hLevA0 : (r.stateAt a0 (.inl i)).level = l - 1 := by omega
  have hOutA0 : (debit.port, Packet.initiate l f .searching) ∈ (r.stateAt (a0 + 1) (.inl i)).outbox := by
    have hP : r.stateAt (a0 + 1) = u_a0 := by simp only [Path.stateAt, evA0]
    rw [hP, service_head_effect run.2 evA0 hdA0]
    dsimp [dispatch, receiveConnect]
    have hNotLt : ¬ k_a0 < (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).level := by omega
    simp only [hNotLt, ↓reduceIte, hNotBasicA0, emit]
    rw [← hLA0]; exact List.mem_append_right _ (List.mem_singleton_self ..)
  have hEpochPendReq : Packet.initiate l epoch.core epoch.mode ∈
      pendingOn W.toLinks (r.stateAt epoch.requestSend) debit.port := by
    unfold pendingOn; apply List.mem_append_right
    have hOut := sent_packet_in_outbox run epoch.sendEvent
    simp [portPayloads]; exact hOut
  have hEpochCore : epoch.core = f := by
    rcases staged_initiate_pending_or_consumed run (Nat.succ_le_of_lt ha0Lt) (by rwa [hpSrc]) with
      hPendReq | ⟨z_j, _, hzjLtReq, u_zj, tl_zj, evZj, hdZj⟩
    · have hInc := (hEarlier epoch.requestSend hReqLtA).wave.increasingWire debit.port
      have hEq := pairwise_lt_filterMap_unique initiateLevel? hInc hEpochPendReq hPendReq rfl rfl
      injection hEq
    · exfalso
      have hPostZj : (r.stateAt (z_j + 1) (.inl j)).level = l := by
        have hP : r.stateAt (z_j + 1) = u_zj := by simp only [Path.stateAt, evZj]
        rw [hP, service_head_effect run.2 evZj hdZj]; exact dispatch_initiate_sets_level_oe ..
      have hStrictReq := (hEarlier epoch.requestSend hReqLtA).wave.strictPending debit.port l epoch.core epoch.mode hEpochPendReq
      have hM := level_mono_le_oe run j hEarlier (Nat.succ_le_of_lt hzjLtReq) hReqLtA.le
      change (r.stateAt (z_j + 1) (.inl j)).level ≤ _ at hM
      change (r.stateAt epoch.requestSend (.inl j)).level < l at hStrictReq
      omega
  -- Step 2: `i` exits `l - 1` on `debit.port` strictly before `replacement.installation`, so `l < level(a, i)`!
  have hPostA0Lev : (r.stateAt (a0 + 1) (.inl i)).level = l - 1 := by
    have hP : r.stateAt (a0 + 1) = u_a0 := by simp only [Path.stateAt, evA0]
    rw [hP, service_head_effect run.2 evA0 hdA0]
    dsimp [dispatch, receiveConnect]
    have hNotLt : ¬ k_a0 < (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).level := by omega
    simp only [hNotLt, ↓reduceIte]
    split
    · dsimp [defer]; exact hWLA0.trans hLevA0
    · dsimp [emit]; exact hWLA0.trans hLevA0
  have hRepInst : ∃ u_r L_r f_r mode_r tl_r,
      r.events.get? replacement.installation = some (.internal i (), u_r) ∧
      (r.stateAt replacement.installation (.inl i)).inbox = (q, .initiate L_r f_r mode_r) :: tl_r := by
    have hAct := replacement.actual; rw [hqSrc] at hAct
    obtain ⟨u_r, L_r, f_r, mode_r, tl_r, evR, hdR⟩ := hAct
    exact ⟨u_r, L_r, f_r, mode_r, tl_r, evR, hdR⟩
  obtain ⟨u_r, L_r, f_r, mode_r, tl_r, evR, hdR⟩ := hRepInst
  have hExZi : ∃ z, a0 + 1 ≤ z ∧ z < a ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
      r.events.get? z = some (.internal i (), u_z) ∧
      (r.stateAt z (.inl i)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z :=
    ⟨replacement.installation, by omega, hRepLtA, u_r, q, L_r, f_r, mode_r, tl_r, evR, hdR⟩
  obtain ⟨z_i, ha01LeZi, hziLtA, hNoInstA0Zi, u_zi, q_zi, L_zi, f_zi, mode_zi, tl_zi, evZi, hdZi⟩ :=
    first_installation_oe hExZi
  have hLevZi : (r.stateAt z_i (.inl i)).level = l - 1 :=
    (level_core_const_oe run ha01LeZi hNoInstA0Zi).1.trans hPostA0Lev
  have hqZiEq : q_zi = debit.port := by
    rcases Nat.eq_zero_or_pos (l - 1) with hZero | hPos
    · have hCoreNone : (r.stateAt z_i (.inl i)).core = none := by
        cases hC : (r.stateAt z_i (.inl i)).core with
        | none => rfl
        | some f0 => exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
      have hBrDeb : HasBranch (r.stateAt z_i) i debit.port := by
        have hPostBr : HasBranch (r.stateAt (a0 + 1)) i debit.port := by
          have hP : r.stateAt (a0 + 1) = u_a0 := by simp only [Path.stateAt, evA0]
          rw [HasBranch, hP, service_head_effect run.2 evA0 hdA0]
          dsimp [dispatch, receiveConnect]
          have hNotLt : ¬ k_a0 < (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).level := by omega
          simp only [hNotLt, ↓reduceIte, hNotBasicA0, emit]
          have hNotRej : (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).status debit.port ≠ .rejected := by
            by_cases hAsl : (r.stateAt a0 (.inl i)).phase = .asleep
            · dsimp [wake]; simp only [hAsl, ↓reduceIte]
              split
              · exact coreless_port_not_rejected run a0 i (sleeping_core_invariant.stateAt run a0 i hAsl) debit.port
              · dsimp [emit, select, Function.update]; split
                · simp
                · exact coreless_port_not_rejected run a0 i (sleeping_core_invariant.stateAt run a0 i hAsl) debit.port
            · dsimp [wake]; simp only [hAsl, ↓reduceIte]
              have hCoreA0 : (r.stateAt a0 (.inl i)).core = none := by
                cases hC : (r.stateAt a0 (.inl i)).core with
                | none => rfl
                | some f0 => exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
              exact coreless_port_not_rejected run a0 i hCoreA0 debit.port
          cases hSt : (wake (W.incident i) W.weight {r.stateAt a0 (.inl i) with inbox := tl_a0}).status debit.port with
          | branch => rfl
          | basic => exact (hNotBasicA0 hSt).elim
          | rejected => exact (hNotRej hSt).elim
        exact branch_persists run.2 ha01LeZi hPostBr
      obtain ⟨s_c, hscLtZi, t_c, hSendSc⟩ :=
        wave_boundary_zero_exit_at_connect run distinct onePort hziLtA hEarlier forestA
          (hLevZi.trans hZero) evZi hdZi
      have hBrQzi : HasBranch (r.stateAt z_i) i q_zi := by
        have hSrcQ : W.source q_zi = i := (inbox_packet_has_receive run z_i (hdZi ▸ List.mem_cons_self ..)).1
        have hB := branch_persists run.2 hscLtZi.le (sent_connect_has_branch run hSendSc)
        rwa [hSrcQ] at hB
      exact Option.some.inj ((coreless_branch_is_wake_choice run hCoreNone hBrQzi).symm.trans
        (coreless_branch_is_wake_choice run hCoreNone hBrDeb))
    · exact announce_forces_exit_port_oe run distinct onePort
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self a0) ha01LeZi) hziLtA hEarlier forestA
        hpSrc evA0 hdA0 hReadyA0 hNotBasicA0 evZi hdZi (hLevA0.trans hLevZi.symm) (by rw [hLevZi]; exact hPos)
  subst q_zi
  have hziLtRep : z_i < replacement.installation := by
    have hLe : z_i ≤ replacement.installation := by
      by_contra hGt
      exact hNoInstA0Zi replacement.installation (by omega) (Nat.lt_of_not_ge hGt) u_r q L_r f_r mode_r tl_r evR hdR
    rcases Nat.eq_or_lt_of_le hLe with hEq | hLt
    · exfalso; rw [hEq] at hdZi; rw [hdR] at hdZi; injection hdZi with hPair _; injection hPair with hQ _
      exact hqNe hQ
    · exact hLt
  -- Strict level increases at `z_i` and `replacement.installation` give `l < level(a, i)`!
  have hStrictZi : l - 1 < L_zi := by
    have h := strict_initiate_wave_strict_install run (hEarlier z_i hziLtA).wave hdZi
    omega
  have hPostZiLev : (r.stateAt (z_i + 1) (.inl i)).level = L_zi := by
    have hP : r.stateAt (z_i + 1) = u_zi := by simp only [Path.stateAt, evZi]
    rw [hP, service_head_effect run.2 evZi hdZi]; exact dispatch_initiate_sets_level_oe ..
  have hLevRepGe : l ≤ (r.stateAt replacement.installation (.inl i)).level := by
    have hM := level_mono_le_oe run i hEarlier (Nat.succ_le_of_lt hziLtRep) hRepLtA.le
    change (r.stateAt (z_i + 1) (.inl i)).level ≤ _ at hM
    omega
  have hStrictRep : (r.stateAt replacement.installation (.inl i)).level < L_r :=
    strict_initiate_wave_strict_install run (hEarlier replacement.installation hRepLtA).wave hdR
  have hPostRepLev : (r.stateAt (replacement.installation + 1) (.inl i)).level = L_r := by
    have hP : r.stateAt (replacement.installation + 1) = u_r := by simp only [Path.stateAt, evR]
    rw [hP, service_head_effect run.2 evR hdR]; exact dispatch_initiate_sets_level_oe ..
  have hAboveI : l < (r.stateAt a (.inl i)).level := by
    have hM := level_mono_le_oe run i hEarlier (Nat.succ_le_of_lt hRepLtA) (le_refl a)
    change (r.stateAt (replacement.installation + 1) (.inl i)).level ≤ _ at hM
    omega
  -- Step 3: `j` is in `(l, some f)` at `debit.sentAt < a`; obtain `WinningParentReportAt r x_w k_w` in `(l, some f)`!
  have hSentLtA : debit.sentAt < a := debit.sendBeforeDelivery.trans debit.deliveryBeforeService
  have hStateJ_sent : (r.stateAt debit.sentAt (.inl j)).level = l ∧
      (r.stateAt debit.sentAt (.inl j)).core = some f := by
    have hPostE : (r.stateAt (epoch.installation + 1) (.inl j)).level = l ∧
        (r.stateAt (epoch.installation + 1) (.inl j)).core = some f := by
      have hEvI := epoch.installationEvent
      have hHdI := inbox_occurrences_erase W.toLinks run j epoch.installation
      rw [epoch.installationHead, List.map_cons] at hHdI
      have hP : r.stateAt (epoch.installation + 1) = epoch.installedState := by simp only [Path.stateAt, hEvI]
      rw [hP, service_head_effect run.2 hEvI hHdI.symm]
      exact ⟨dispatch_initiate_sets_level_oe .., (dispatch_initiate_sets_core_oe ..).trans (congrArg some hEpochCore)⟩
    have hSt := level_core_const_oe run (Nat.succ_le_of_lt epoch.beforeReport) epoch.stable
    exact ⟨hSt.1.trans hPostE.1, hSt.2.trans hPostE.2⟩
  have hWinEx : ∃ k_w < a, ∃ x_w, WinningParentReportAt r x_w k_w ∧
      (r.stateAt k_w (.inl x_w)).level = l ∧ (r.stateAt k_w (.inl x_w)).core = some f := by
    have hLevJGe : l ≤ (r.stateAt a (.inl j)).level := by
      have hM := level_mono_le_oe run j hEarlier hSentLtA.le (le_refl a)
      omega
    rcases Nat.eq_or_lt_of_le hLevJGe with hLevJEq | hLevJGt
    · -- `level(a, j) = l`: `j` stays in `(l, some f)` through `k = a - 1` and `a`, while `l < level(a, i)`!
      set k := a - 1
      have hka : k + 1 = a := Nat.sub_add_cancel haPos
      have hkLtA : k < a := by omega
      have hNoInstJ : NoInstallation r j debit.sentAt a :=
        no_installation_of_level_eq_oe run hEarlier (le_refl a) (hStateJ_sent.1.trans hLevJEq)
      have hSentLeK : debit.sentAt ≤ k := by omega
      have hStateJK := level_core_const_oe run hSentLeK (fun z h1 h2 => hNoInstJ z h1 (h2.trans hkLtA))
      have hAdjK : (CompletedJoinGraph W r k).Adj (W.source debit.port) (W.target debit.port) := by
        have hAdjReq := (hEarlier epoch.requestSend hReqLtA).ext.boundary.completedInitiate
          debit.port l epoch.core epoch.mode epoch.sendState epoch.sendEvent
        exact completed_join_graph_mono W (by omega : epoch.requestSend ≤ k) hAdjReq
      have hSide := wave_boundary_neighbor_above_forces_side_connect run distinct onePort hka hlPos
        hEarlier forestA (hStateJK.1.trans hStateJ_sent.1) (hStateJK.2.trans hStateJ_sent.2)
        hLevJEq.symm hAdjK (by rw [hpSrc]; exact hAboveI)
      have hConnectEx : ∃ s_c < a, ∃ q_c t_c,
          r.events.get? s_c = some (.send q_c (.connect l), t_c) ∧
          (r.stateAt s_c (.inl (W.source q_c))).core = some f := by
        rcases hSide with ⟨w, q_w, s_c, t_c, _, hscLtA, hSendSc, hSrcQw, hCoreSc⟩ | ⟨s_c, hscLtA, t_c, hSendSc, hCoreSc⟩
        · exact ⟨s_c, hscLtA, q_w, t_c, hSendSc, by rwa [hSrcQw]⟩
        · exact ⟨s_c, hscLtA, W.reverse debit.port, t_c, hSendSc, by rwa [W.source_reverse]⟩
      obtain ⟨s_c, hscLtA, q_c, t_c, hSendSc, hCoreSc⟩ := hConnectEx
      obtain ⟨k_w, hkwLtSc, x_w, hWin, hLevW, hCoreW⟩ :=
        wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a) hscLtA hlPos
          hEarlier (fun z hz => (hMaster z hz).2.1) hSendSc hCoreSc
      exact ⟨k_w, hkwLtSc.trans hscLtA, x_w, hWin, hLevW, hCoreW⟩
    · -- `l < level(a, j)`: `j` exits `(l, some f)` at some `m_j ∈ [debit.sentAt, a)`!
      have hExMj : ∃ z, debit.sentAt ≤ z ∧ z < a ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
          r.events.get? z = some (.internal j (), u_z) ∧
          (r.stateAt z (.inl j)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
        by_contra hNo
        have hNoI : NoInstallation r j debit.sentAt a := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
          hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
        have hEq := (level_core_const_oe run hSentLtA.le hNoI).1
        omega
      obtain ⟨m_j, hSentLeMj, hmjLtA, hNoInstJMj, u_mj, q_mj, L_mj, f_mj, mode_mj, tl_mj, evMj, hdMj⟩ :=
        first_installation_oe hExMj
      have hStateMj := level_core_const_oe run hSentLeMj hNoInstJMj
      have hEx : ∃ m, m ≤ m_j ∧ ∃ w u_m q_m L_m f_m mode_m tl_m,
          (r.stateAt m (.inl w)).level = l ∧ (r.stateAt m (.inl w)).core = some f ∧
          r.events.get? m = some (.internal w (), u_m) ∧
          (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m :=
        ⟨m_j, le_refl m_j, j, u_mj, q_mj, L_mj, f_mj, mode_mj, tl_mj,
          hStateMj.1.trans hStateJ_sent.1, hStateMj.2.trans hStateJ_sent.2, evMj, hdMj⟩
      let m_min := Nat.find hEx
      obtain ⟨hmMinLe, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min, hLMin, hCMin, evMin, hdMin⟩ := Nat.find_spec hEx
      have hMinP : ∀ m' < m_min, ∀ w' u' q' L' f'' mode'' tl',
          (r.stateAt m' (.inl w')).level = l → (r.stateAt m' (.inl w')).core = some f →
          r.events.get? m' = some (.internal w' (), u') →
          (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' → False :=
        fun m' hm' w' u' q' L' f'' mode'' tl' h1 h2 h3 h4 =>
          Nat.find_min hEx hm' ⟨(hm'.trans_le hmMinLe).le, w', u', q', L', f'', mode'', tl', h1, h2, h3, h4⟩
      obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
        wave_boundary_minimal_fragment_exit_at_connect run distinct onePort (j := a) (le_refl a)
          hEarlier forestA (fun k hk => (hMaster k hk).1) (fun k hk => (hMaster k hk).2.1)
          (fun k hk => (hMaster k hk).2.2) l hlPos f m_min w_min q_min u_min L_min f_min mode_min tl_min
          (hmMinLe.trans_lt hmjLtA) hLMin hCMin evMin hdMin hMinP
      have hSrcQm : W.source q_min = w_min := (inbox_packet_has_receive run m_min (hdMin ▸ List.mem_cons_self ..)).1
      obtain ⟨k_w, hkwLtSc, x_w, hWin, hLevW, hCoreW⟩ :=
        wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a)
          (hscLtMin.trans (hmMinLe.trans_lt hmjLtA)) hlPos hEarlier (fun k hk => (hMaster k hk).2.1)
          hSendSc (by rwa [hSrcQm])
      exact ⟨k_w, (hkwLtSc.trans hscLtMin).trans (hmMinLe.trans_lt hmjLtA), x_w, hWin, hLevW, hCoreW⟩
  -- Step 4: By earlier GHS + earlier GHS (`wave_boundary_winning_report_is_core_edge`) + `distinct`, `x_w ∈ {i, j}`!
  obtain ⟨k_w, hkwLtA, x_w, hWin, hLevW, hCoreW⟩ := hWinEx
  obtain ⟨trace, _, _⟩ := wave_boundary_winning_report_both_searching run hkwLtA hEarlier hWin
  have hWtEq : W.weight trace.parent = W.weight debit.port := by
    have h1 := wave_boundary_winning_report_is_core_edge run distinct onePort hkwLtA
      hEarlier forestA (hMaster k_w hkwLtA).2.2 trace
    have h2 : trace.localInstall.core = f := by
      have hC := trace.localInstall.coreAtObservation
      rw [trace.owner, hCoreW] at hC; exact Option.some.inj hC.symm
    exact h1.trans h2
  have hGraphEdge : ∀ e0 : Port, s(W.source e0, W.target e0) ∈ W.graph.edgeSet := fun e0 =>
    (W.adjacent_iff _ _).mpr ⟨e0, rfl, rfl⟩
  have hEdgeEq : s(W.source trace.parent, W.target trace.parent) = s(W.source debit.port, W.target debit.port) :=
    distinct (hGraphEdge trace.parent) (hGraphEdge debit.port) (by simpa only [← W.correct_weight] using hWtEq)
  rw [hpSrc, Sym2.eq_iff] at hEdgeEq
  rcases hEdgeEq with ⟨hSrcI, hTgtJ⟩ | ⟨hSrcJ, hTgtI⟩
  · -- Subcase 4a: `x_w = i`! `j` sent `trace.peerSend` and `debit.sentAt` in `(l, some f)`, so `trace.peerSend = debit.sentAt`!
    have hParEq : trace.parent = debit.port := onePort (hSrcI.trans hpSrc.symm) hTgtJ
    have hPeerState := wave_boundary_winning_report_peer_level_core run distinct onePort hkwLtA
      hEarlier forestA (hMaster k_w hkwLtA).2.2 trace
    have hSendEq : trace.peerSend = debit.sentAt := by
      have hLevPeer : (r.stateAt trace.peerSend (.inl j)).level = l := by
        have h1 := hPeerState.1
        rw [hTgtJ, trace.owner, hLevW] at h1; exact h1
      exact report_send_unique_in_epoch run
        ((trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison).trans hkwLtA) hSentLtA hEarlier
        (by rw [W.source_reverse, hTgtJ]) (by rw [W.source_reverse])
        trace.peerSent debit.sendEvent (hLevPeer.trans hStateJ_sent.1.symm)
    have hDelEq : trace.peerDelivery = debit.deliveredAt := by
      have h1 := trace.ordinal; rw [hParEq] at h1
      have hRec1 := trace.peerDelivered; rw [hParEq] at hRec1
      rcases lt_trichotomy trace.peerDelivery debit.deliveredAt with hLt | hEq | hGt
      · exfalso; have h := wire_occurrence_send_lt_of_receive_lt hLt hRec1 h1 debit.matchOrdinal; omega
      · exact hEq
      · exfalso; have h := wire_occurrence_send_lt_of_receive_lt hGt debit.deliveryEvent debit.matchOrdinal h1; omega
    -- At `k_w < a`, `i` popped `(trace.peerDelivery, debit.port, .report trace.value)` (since `phase ≠ .searching`),
    -- contradicting `debit.head` at `a` via `consumed_head_label_cannot_recur`!
    have hNotInA : trace.peerDelivery ∉ inboxDeliveryLabels W.toLinks r i a := by
      have hEvKw := trace.comparison; rw [hSrcI] at hEvKw
      obtain ⟨rest_kw, hLabKw⟩ := trace.labeled
      rw [hSrcI] at hLabKw
      have hNotSKw : (r.stateAt k_w (.inl i)).phase ≠ .searching := by
        obtain ⟨p_w, v_w, u_w, tl_w, evW, hdW, hParW, hNotSW, _⟩ := hWin
        rw [← hSrcI, trace.owner]; exact hNotSW
      have hPopped : (trace.rootState (.inl i)).inbox = rest_kw.map Prod.snd := by
        have hEr := inbox_occurrences_erase W.toLinks run i k_w
        rw [hLabKw, List.map_cons] at hEr
        rw [service_head_effect run.2 hEvKw hEr.symm]
        dsimp [dispatch, receiveReport]
        have hObsP := trace.observedParent; rw [hSrcI] at hObsP
        simp only [hObsP, not_true_eq_false, ↓reduceIte, hNotSKw]
        split
        · dsimp [followBest]; split
          · rfl
          · split <;> rfl
        · split <;> rfl
      exact consumed_head_label_cannot_recur hEvKw hLabKw hPopped hkwLtA
    have hInA : debit.deliveredAt ∈ inboxDeliveryLabels W.toLinks r i a := by
      unfold inboxDeliveryLabels; rw [debit.head]; exact List.mem_cons_self ..
    exact hNotInA (hDelEq ▸ hInA)
  · -- Subcase 4b: `x_w = j`!
    have hParEq : trace.parent = W.reverse debit.port :=
      onePort (hSrcJ.trans (W.source_reverse debit.port).symm) (hTgtI.trans ((W.target_reverse debit.port).trans hpSrc).symm)
    have hAdjA : (CompletedJoinGraph W r a).Adj i j := by
      have hAdjReq := (hEarlier epoch.requestSend hReqLtA).ext.boundary.completedInitiate
        debit.port l epoch.core epoch.mode epoch.sendState epoch.sendEvent
      rw [hpSrc] at hAdjReq
      exact completed_join_graph_mono W hReqLtA.le hAdjReq
    set H := CompletedJoinGraph W r a
    set cut := H.deleteEdges {s(i, j)}
    have hAcycH : H.IsAcyclic := forestA.anti (completed_join_graph_le_branch W run a)
    have hBridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH hAdjA
    rw [SimpleGraph.isBridge_iff] at hBridge
    have hPeerState := wave_boundary_winning_report_peer_level_core run distinct onePort hkwLtA
      hEarlier forestA (hMaster k_w hkwLtA).2.2 trace
    have hPeerSendLtKw : trace.peerSend < k_w := trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison
    have hPeerSendLtA : trace.peerSend < a := hPeerSendLtKw.trans hkwLtA
    have hLevIPeer : (r.stateAt trace.peerSend (.inl i)).level = l := by
      rw [← hTgtI]; exact hPeerState.1.trans (by rw [trace.owner]; exact hLevW)
    have hCoreIPeer : (r.stateAt trace.peerSend (.inl i)).core = some f := by
      have h2 : trace.localInstall.core = f := by
        have hC := trace.localInstall.coreAtObservation; rw [trace.owner, hCoreW] at hC; exact Option.some.inj hC.symm
      have hP2 := hPeerState.2; rw [hTgtI, h2] at hP2; exact hP2
    -- Since `i` is in `(l, some f)` at `trace.peerSend < a` and `l < level(a, i)`, `i` exits `(l, some f)` at `< a`!
    have hExSide : ∃ m, m < a ∧ ∃ w u_m q_m L_m f_m mode_m tl_m,
        cut.Reachable i w ∧ (r.stateAt m (.inl w)).level = l ∧ (r.stateAt m (.inl w)).core = some f ∧
        r.events.get? m = some (.internal w (), u_m) ∧
        (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m := by
      have hExI : ∃ z, trace.peerSend ≤ z ∧ z < a ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
          r.events.get? z = some (.internal i (), u_z) ∧
          (r.stateAt z (.inl i)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
        by_contra hNo
        have hNoI : NoInstallation r i trace.peerSend a := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
          hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
        have hEq := (level_core_const_oe run hPeerSendLtA.le hNoI).1
        omega
      obtain ⟨z_e, hpsLeZe, hzeLtA, hNoZe, u_ze, q_ze, L_ze, f_ze, mode_ze, tl_ze, evZe, hdZe⟩ :=
        first_installation_oe hExI
      have hStZe := level_core_const_oe run hpsLeZe hNoZe
      exact ⟨z_e, hzeLtA, i, u_ze, q_ze, L_ze, f_ze, mode_ze, tl_ze, SimpleGraph.Reachable.refl i,
        hStZe.1.trans hLevIPeer, hStZe.2.trans hCoreIPeer, evZe, hdZe⟩
    let m_min := Nat.find hExSide
    obtain ⟨hmMinLtA, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min,
      hReachMin, hLevMin, hCoreMin, evMin, hdMin⟩ := Nat.find_spec hExSide
    have hSrcQmin : W.source q_min = w_min := (inbox_packet_has_receive run m_min (hdMin ▸ List.mem_cons_self ..)).1
    -- Show `W.target q_min` is on `i`'s side of `cut` (it CANNOT be `j` via `debit.port` because `debit` blocks any post-`k_w` Initiate on `debit.port`!).
    have hTgtNeJ_or_not_core : s(w_min, W.target q_min) ≠ s(i, j) := by
      intro hEqS
      rw [Sym2.eq_iff] at hEqS
      rcases hEqS with ⟨hWminEq, hTgtQ⟩ | ⟨hWminEq, _⟩
      · have hqMinEq : q_min = debit.port := onePort ((hSrcQmin.trans hWminEq).trans hpSrc.symm) hTgtQ
        subst hqMinEq
        have hLevMinI : (r.stateAt m_min (.inl i)).level = l := hWminEq ▸ hLevMin
        have hdMinI : (r.stateAt m_min (.inl i)).inbox = (debit.port, .initiate L_min f_min mode_min) :: tl_min :=
          hWminEq ▸ hdMin
        have hStrictMin : l < L_min := by
          have h := strict_initiate_wave_strict_install run (hEarlier m_min hmMinLtA).wave hdMinI
          omega
        have hErMin := inbox_occurrences_erase W.toLinks run i m_min
        rw [hdMinI] at hErMin
        cases hOccMin : inboxOccurrences W.toLinks r i m_min with
        | nil => rw [hOccMin] at hErMin; cases hErMin
        | cons occHd occTl =>
          obtain ⟨d_hi, q_occ, pkt_occ⟩ := occHd
          rw [hOccMin, List.map_cons] at hErMin
          injection hErMin with hPairOcc _
          injection hPairOcc with hqOcc hpktOcc
          subst q_occ; subst pkt_occ
          obtain ⟨hdhiLtMin, u_dhi, hRecHi, _⟩ :=
            inbox_occurrence_label_is_delivery W.toLinks (hOccMin ▸ List.mem_cons_self ..)
          obtain ⟨s_hi, hshiLtDhi, u_shi, hSendHi, hMatchHi⟩ := receive_has_wire_occurrence run hRecHi
          have hshiLtMin : s_hi < m_min := hshiLtDhi.trans hdhiLtMin
          have hshiLtA : s_hi < a := hshiLtMin.trans hmMinLtA
          -- Helper: `j` CANNOT announce `l + 1` on `W.reverse debit.port` at any `j_ann < a`.
          have hNoAnnAboveL : ∀ {m_s : Nat}, m_s < a → (r.stateAt m_s (.inl j)).level ≤ l →
              r.events.get? m_s = some (.send (W.reverse debit.port) (.initiate L_min f_min mode_min), u_shi) → False := by
            intro m_s hmsLtA hLevMs hSendMs
            obtain ⟨j_ann, hjAnnLtMs, u_ann, evAnn, hOutWinAnn, hCasesAnn⟩ := sent_initiate_handler_cases run hSendMs
            rcases hCasesAnn with ⟨hLeq, _⟩ | ⟨k_c, tl_ann, hdAnn, hCompAnn, hCompCases⟩
            · rw [W.source_reverse] at hLeq; change L_min = (r.stateAt m_s (.inl j)).level at hLeq; omega
            · rcases hCompCases with ⟨_, hLeq⟩ | ⟨hReadyAnn, hLAnn, _, _⟩
              · rw [W.source_reverse] at hLeq; change L_min = (r.stateAt m_s (.inl j)).level at hLeq; omega
              · rw [W.source_reverse] at evAnn hdAnn hOutWinAnn hCompAnn hReadyAnn hLAnn
                obtain ⟨_, c_i, hciLtAnn, u_ci, hSendCi, _, _⟩ := inbox_connect_has_level_witness run (hdAnn ▸ List.mem_cons_self ..)
                rw [W.reverse_reverse] at hSendCi
                have hWL : (wake (W.incident j) W.weight {r.stateAt j_ann (.inl j) with inbox := tl_ann}).level =
                    (r.stateAt j_ann (.inl j)).level :=
                  wake_keeps_level_of_sleep_zero (fun hAsl =>
                    coreless_level_invariant.stateAt run j_ann j (sleeping_core_invariant.stateAt run j_ann j hAsl))
                have hLevAnnEq : (r.stateAt j_ann (.inl j)).level = l := by
                  have hStepPost : (r.stateAt (j_ann + 1) (.inl j)).level = (r.stateAt j_ann (.inl j)).level := by
                    have hP : r.stateAt (j_ann + 1) = u_ann := by simp only [Path.stateAt, evAnn]
                    rw [hP, service_head_effect run.2 evAnn hdAnn]
                    dsimp [dispatch, receiveConnect]
                    split
                    · rename_i hLtC
                      change k_c < (wake (W.incident j) W.weight {r.stateAt j_ann (.inl j) with inbox := tl_ann}).level at hLtC
                      change (wake (W.incident j) W.weight {r.stateAt j_ann (.inl j) with inbox := tl_ann}).level ≤ k_c at hReadyAnn
                      omega
                    · split
                      · dsimp [defer]; exact hWL
                      · dsimp [emit]; exact hWL
                  have hNoInstAnn : NoInstallation r j (j_ann + 1) m_s := by
                    intro z hz1 hz2 _ _ _ _ _ _ evZ _
                    have hMem := hOutWinAnn z (Nat.lt_of_succ_le hz1) hz2.le
                    rw [internal_step_empty_outbox_oe run evZ] at hMem; simp at hMem
                  have hEqMs := (level_core_const_oe run (Nat.succ_le_of_lt hjAnnLtMs) hNoInstAnn).1.trans hStepPost
                  change L_min = (r.stateAt m_s (.inl j)).level + 1 at hLAnn
                  omega
                have hNotBasicAnn : (wake (W.incident j) W.weight {r.stateAt j_ann (.inl j) with inbox := tl_ann}).status (W.reverse debit.port) ≠ .basic := by
                  rcases hCompAnn with hL | hM
                  · omega
                  · exact hM
                have hkcEq : k_c = l := by
                  have hTag := wave_boundary_announce_tag_eq run distinct onePort (hjAnnLtMs.trans hmsLtA)
                    hEarlier forestA (by rw [W.source_reverse]; exact evAnn) (by rw [W.source_reverse]; exact hdAnn)
                    (Or.inr (by rw [W.source_reverse]; exact hNotBasicAnn))
                    (by rw [W.source_reverse]; exact hWL ▸ hReadyAnn)
                  rw [W.source_reverse] at hTag
                  exact hTag.trans hLevAnnEq
                -- `c_i` sends `(debit.port, .connect l)` at `i`, so `st_ci` staged it when `status(st_ci, i, debit.port) ≠ .branch`
                -- and `level(st_ci + 1, i) = l > l - 1 = level(a0 + 1, i)`, contradicting `HasBranch (a0 + 1) i debit.port`!
                obtain ⟨st_ci, hstCiLt, actStCi, uStCi, evStCi, hNotOutStCi, hWinStCi⟩ :=
                  sent_connect_has_staging_snapshot run hSendCi
                have hPostStCi : r.stateAt (st_ci + 1) = uStCi := by simp only [Path.stateAt, evStCi]
                have hInStCi := (hWinStCi (st_ci + 1) (Nat.lt_succ_self st_ci) (Nat.succ_le_of_lt hstCiLt)).1
                rw [hPostStCi] at hInStCi
                have hNotBrStCi : (r.stateAt st_ci (.inl i)).status debit.port ≠ .branch := by
                  have h := connect_generation_requires_unselected run evStCi hNotOutStCi hInStCi
                  rwa [hpSrc] at h
                have hLevStCi1 : (r.stateAt (st_ci + 1) (.inl i)).level = l := by
                  have h := (hWinStCi (st_ci + 1) (Nat.lt_succ_self st_ci) (Nat.succ_le_of_lt hstCiLt)).2.2.1
                  rw [hpSrc] at h; exact h.trans hkcEq
                have ha01LeStCi : a0 + 1 ≤ st_ci := by
                  by_contra hLt
                  have hStCi1LeA01 : st_ci + 1 ≤ a0 + 1 := by omega
                  have hM := level_mono_le_oe run i hEarlier hStCi1LeA01 ha0LtA
                  omega
                have hBrA01 : HasBranch (r.stateAt (a0 + 1)) i debit.port := by
                  have hAdjA01 : (CompletedJoinGraph W r (a0 + 1)).Adj i j :=
                    Or.inr ⟨W.reverse debit.port, W.source_reverse debit.port, by rw [W.target_reverse, hpSrc],
                      a0, Nat.lt_succ_self a0, k_a0, u_a0, tl_a0,
                      by rw [W.target_reverse, hpSrc]; exact evA0,
                      by rw [W.target_reverse, hpSrc, W.reverse_reverse]; exact hdA0,
                      by
                        have h1 : W.target (W.reverse debit.port) = i := (W.target_reverse debit.port).trans hpSrc
                        have h2 : W.reverse (W.reverse debit.port) = debit.port := W.reverse_reverse debit.port
                        generalize W.target (W.reverse debit.port) = x at h1 ⊢
                        generalize W.reverse (W.reverse debit.port) = p0 at h2 ⊢
                        subst h1; subst h2; exact Or.inr hNotBasicA0⟩
                  have hF := forestA.anti (branch_graph_mono W run.2 ha0LtA)
                  have hL : InitiatesUseCompletedLinks W r (a0 + 1) :=
                    fun z hz => (hEarlier z (hz.trans_le ha0LtA)).ext.boundary.completedInitiate
                  have hB := (completed_link_marks_both_ends run distinct onePort (by rw [hpSrc]; exact hAdjA01) hF hL).1
                  rwa [hpSrc] at hB
                exact hNotBrStCi (branch_persists run.2 ha01LeStCi hBrA01)
          have hkwLtShi : k_w < s_hi := by
            by_contra hLe
            have hLevShiLe : (r.stateAt s_hi (.inl j)).level ≤ l := by
              have hM := level_mono_le_oe run j hEarlier (Nat.le_of_not_lt hLe) hkwLtA.le
              have hXwEqJ : x_w = j := trace.owner.symm.trans hSrcJ
              have hLJ : (r.stateAt k_w (.inl j)).level = l := hXwEqJ ▸ hLevW
              omega
            exact hNoAnnAboveL hshiLtA hLevShiLe hSendHi
          have hSentLtShi : debit.sentAt < s_hi := by
            by_contra hLe
            have hLevShiLe : (r.stateAt s_hi (.inl j)).level ≤ l := by
              have hM := level_mono_le_oe run j hEarlier (Nat.le_of_not_lt hLe) hSentLtA.le
              omega
            exact hNoAnnAboveL hshiLtA hLevShiLe hSendHi
          -- By `wire_occurrence_receive_lt_of_send_lt`, `debit.deliveredAt < d_hi`!
          have hdDebLtDhi : debit.deliveredAt < d_hi :=
            wire_occurrence_receive_lt_of_send_lt hSentLtShi debit.sendEvent debit.matchOrdinal hMatchHi
          -- `debit.deliveredAt ∈ inboxDeliveryLabels W.toLinks r i d_hi` (since it's in `a > d_hi > debit.deliveredAt`!).
          have hDebInDhi : debit.deliveredAt ∈ inboxDeliveryLabels W.toLinks r i d_hi := by
            by_contra hAbs
            have hStillAbs := inbox_delivery_label_absence_persists (G := W.toLinks) (r := r) (i := i)
              hdDebLtDhi (hdhiLtMin.trans hmMinLtA).le hAbs
            apply hStillAbs
            unfold inboxDeliveryLabels; rw [debit.head]; exact List.mem_cons_self ..
          -- Also `d_hi ∉ inboxDeliveryLabels W.toLinks r i d_hi` (by `inbox_delivery_label_precedes_observation`!).
          have hdhiNotInDhi : d_hi ∉ inboxDeliveryLabels W.toLinks r i d_hi :=
            fun hM => Nat.lt_irrefl d_hi (inbox_delivery_label_precedes_observation W.toLinks hM)
          -- At `d_hi + 1`, `inboxDeliveryLabels W.toLinks r i (d_hi + 1) = inboxDeliveryLabels ... d_hi ++ [d_hi]`,
          -- so `debit.deliveredAt` appears BEFORE `d_hi` in `inboxDeliveryLabels W.toLinks r i (d_hi + 1)`!
          -- Show by induction on `t ∈ [d_hi + 1, m_min]` that `∃ pre mid suf, inboxDeliveryLabels ... t = pre ++ debit.deliveredAt :: mid ++ d_hi :: suf`!
          have hNotS_i : ∀ t, trace.peerSend ≤ t → t < m_min → (r.stateAt t (.inl i)).phase ≠ .searching := by
            intro t ht1 ht2
            have hNoI : NoInstallation r i trace.peerSend m_min := by
              intro z hz1 hz2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
              obtain ⟨z1, hpsLeZ1, hz1LtMin, hNoZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
                first_installation_oe ⟨z, hz1, hz2, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
              have hStZ1 := level_core_const_oe run hpsLeZ1 hNoZ1
              exact Nat.find_min hExSide hz1LtMin ⟨hz1LtMin.trans hmMinLtA, i, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1,
                SimpleGraph.Reachable.refl i, hStZ1.1.trans hLevIPeer, hStZ1.2.trans hCoreIPeer, evZ1, hdZ1⟩
            have hSnapI := sent_report_has_ready_minimum run trace.peerSent
            rw [W.source_reverse, hTgtI] at hSnapI
            exact not_searching_persists_without_installation run ht1 (fun z h1 h2 => hNoI z h1 (h2.trans ht2))
              (by rw [hSnapI.2.2.2.1]; simp)
          have hBeforeInb : ∀ t, d_hi + 1 ≤ t → t ≤ m_min →
              ∃ pre mid suf, inboxDeliveryLabels W.toLinks r i t = pre ++ debit.deliveredAt :: mid ++ d_hi :: suf := by
            intro t ht1 ht2
            have hInd : ∀ d, d_hi + 1 + d ≤ m_min →
                ∃ pre mid suf, inboxDeliveryLabels W.toLinks r i (d_hi + 1 + d) =
                  pre ++ debit.deliveredAt :: mid ++ d_hi :: suf := by
              intro d; induction d with
              | zero =>
                intro _
                obtain ⟨pre, suf, hSplit⟩ := List.append_of_mem hDebInDhi
                refine ⟨pre, suf, [], ?_⟩
                have hStep : inboxOccurrences W.toLinks r i (d_hi + 1) =
                    inboxOccurrences W.toLinks r i d_hi ++ [(d_hi, debit.port, .initiate L_min f_min mode_min)] := by
                  simp [inboxOccurrences, hRecHi, W.target_reverse, hpSrc, W.reverse_reverse]
                unfold inboxDeliveryLabels; rw [hStep, List.map_append]
                change inboxDeliveryLabels W.toLinks r i d_hi ++ [d_hi] = _
                rw [hSplit]
              | succ d ih =>
                intro hd
                obtain ⟨pre, mid, suf, hPrev⟩ := ih (by omega)
                have htLo : trace.peerSend ≤ d_hi + 1 + d := by omega
                have htHi : d_hi + 1 + d < m_min := by omega
                cases hEv : r.events.get? (d_hi + 1 + d) with
                | none =>
                  refine ⟨pre, mid, suf, ?_⟩
                  have hEq : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) =
                      inboxOccurrences W.toLinks r i (d_hi + 1 + d) := by
                    rw [← Nat.add_assoc]; simp [inboxOccurrences, hEv]
                  unfold inboxDeliveryLabels; rw [hEq]; exact hPrev
                | some next =>
                  obtain ⟨act, u⟩ := next
                  cases act with
                  | receive q_k pkt_k =>
                    by_cases hTgt : W.target q_k = i
                    · refine ⟨pre, mid, suf ++ [d_hi + 1 + d], ?_⟩
                      have hEq : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) =
                          inboxOccurrences W.toLinks r i (d_hi + 1 + d) ++ [(d_hi + 1 + d, W.reverse q_k, pkt_k)] := by
                        rw [← Nat.add_assoc]; simp [inboxOccurrences, hEv, hTgt]
                      unfold inboxDeliveryLabels; rw [hEq, List.map_append]
                      change inboxDeliveryLabels W.toLinks r i (d_hi + 1 + d) ++ [d_hi + 1 + d] = _
                      rw [hPrev]; simp [List.append_assoc]
                    · refine ⟨pre, mid, suf, ?_⟩
                      have hEq : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) =
                          inboxOccurrences W.toLinks r i (d_hi + 1 + d) := by
                        rw [← Nat.add_assoc]; simp [inboxOccurrences, hEv, hTgt]
                      unfold inboxDeliveryLabels; rw [hEq]; exact hPrev
                  | send _ _ | invoke _ _ | respond _ _ | stop _ =>
                    refine ⟨pre, mid, suf, ?_⟩
                    have hEq : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) =
                        inboxOccurrences W.toLinks r i (d_hi + 1 + d) := by
                      rw [← Nat.add_assoc]; simp [inboxOccurrences, hEv]
                    unfold inboxDeliveryLabels; rw [hEq]; exact hPrev
                  | internal y _ =>
                    by_cases hy : y = i
                    · subst y
                      cases hOcc : inboxOccurrences W.toLinks r i (d_hi + 1 + d) with
                      | nil =>
                        exfalso; unfold inboxDeliveryLabels at hPrev; rw [hOcc] at hPrev
                        cases pre <;> simp at hPrev
                      | cons oh ot =>
                        obtain ⟨d0, p0, m0⟩ := oh
                        have hMapPrev : d0 :: ot.map Prod.fst = pre ++ debit.deliveredAt :: mid ++ d_hi :: suf := by
                          unfold inboxDeliveryLabels at hPrev; rw [hOcc, List.map_cons] at hPrev; exact hPrev
                        cases pre with
                        | nil =>
                          exfalso
                          simp only [List.nil_append] at hMapPrev
                          injection hMapPrev with hd0Eq _
                          subst hd0Eq
                          obtain ⟨_, u0, hEv0, _⟩ :=
                            inbox_occurrence_label_is_delivery W.toLinks (hOcc ▸ List.mem_cons_self ..)
                          rw [debit.deliveryEvent] at hEv0
                          injection hEv0 with hP0; injection hP0 with hA0 _; injection hA0 with hQ0 hM0
                          have hp0Eq : p0 = debit.port := by
                            have h := congrArg W.reverse hQ0
                            rw [W.reverse_reverse, W.reverse_reverse] at h
                            exact h.symm
                          subst p0; subst m0
                          have hEr := inbox_occurrences_erase W.toLinks run i (d_hi + 1 + d)
                          rw [hOcc, List.map_cons] at hEr
                          have hNotS := hNotS_i (d_hi + 1 + d) htLo htHi
                          have hPopped : (u (.inl i)).inbox = ot.map Prod.snd := by
                            rw [service_head_effect run.2 hEv hEr.symm]
                            dsimp [dispatch, receiveReport]
                            split
                            · have hRelay : ∀ s : State Port, (relayReport s).inbox = s.inbox := by
                                intro s; dsimp [relayReport]; split; · split <;> rfl
                                · rfl
                              have hUpd : ∀ (s : State Port) e v, (updateBest s e v).inbox = s.inbox := by
                                intro s e v; dsimp [updateBest]; split <;> rfl
                              rw [hRelay, hUpd]
                            · split
                              · dsimp [followBest]; split; · rfl
                                · split <;> rfl
                              · split <;> rfl
                          have hNotInA := consumed_head_label_cannot_recur hEv hOcc hPopped (htHi.trans hmMinLtA)
                          apply hNotInA; unfold inboxDeliveryLabels; rw [debit.head]; exact List.mem_cons_self ..
                        | cons pHd pTl =>
                          simp only [List.cons_append, List.cons.injEq] at hMapPrev
                          obtain ⟨rfl, hTlEq⟩ := hMapPrev
                          -- Whether `d0` is popped or deferred to the tail, `debit.deliveredAt` remains strictly before `d_hi`!
                          have hStepOcc : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) = ot ∨
                              inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) = ot ++ [(d0, p0, m0)] := by
                            rw [← Nat.add_assoc]; simp only [inboxOccurrences, hEv, hOcc, ↓reduceIte]
                            split <;> simp
                          rcases hStepOcc with hPop | hDef
                          · refine ⟨pTl, mid, suf, ?_⟩
                            unfold inboxDeliveryLabels; rw [hPop]; exact hTlEq
                          · refine ⟨pTl, mid, suf ++ [d0], ?_⟩
                            unfold inboxDeliveryLabels; rw [hDef, List.map_append, hTlEq]; simp [List.append_assoc]
                    · refine ⟨pre, mid, suf, ?_⟩
                      have hEq : inboxOccurrences W.toLinks r i (d_hi + 1 + (d + 1)) =
                          inboxOccurrences W.toLinks r i (d_hi + 1 + d) := by
                        rw [← Nat.add_assoc]; simp [inboxOccurrences, hEv, hy]
                      unfold inboxDeliveryLabels; rw [hEq]; exact hPrev
            have hR := hInd (t - (d_hi + 1)) (by omega)
            have hSub : d_hi + 1 + (t - (d_hi + 1)) = t := by omega
            rwa [hSub] at hR
          obtain ⟨pre, mid, suf, hMinSplit⟩ := hBeforeInb m_min (Nat.succ_le_of_lt hdhiLtMin) (le_refl m_min)
          have hNodup := inbox_delivery_labels_nodup W.toLinks r i m_min
          have hHeadMin : inboxDeliveryLabels W.toLinks r i m_min = d_hi :: occTl.map Prod.fst := by
            unfold inboxDeliveryLabels; rw [hOccMin, List.map_cons]
          rw [hHeadMin] at hMinSplit hNodup
          cases pre with
          | nil =>
            simp only [List.nil_append] at hMinSplit
            injection hMinSplit with hEq _
            omega
          | cons pHd pTl =>
            simp only [List.cons_append, List.cons.injEq] at hMinSplit
            obtain ⟨rfl, hTlEq⟩ := hMinSplit
            rw [List.nodup_cons] at hNodup
            exact hNodup.1 (by rw [hTlEq]; simp)
      · rw [hWminEq] at hReachMin; exact hBridge hReachMin
    -- Therefore `W.target q_min` is ALSO on `i`'s side of `cut`, so `W.target q_min` NEVER exited `(l, some f)` before `m_min`!
    have hAdjQmin : H.Adj w_min (W.target q_min) := by
      obtain ⟨_, d_q, hdqLt, _, hRecQ⟩ := inbox_packet_has_receive run m_min (hdMin ▸ List.mem_cons_self ..)
      obtain ⟨s_q, hsqLt, u_q, hSendQ, _⟩ := receive_has_ordered_send_prefix run hRecQ
      have hAdj1 := (hEarlier s_q (hsqLt.trans (hdqLt.trans hmMinLtA))).ext.boundary.completedInitiate
        (W.reverse q_min) L_min f_min mode_min u_q hSendQ
      rw [W.source_reverse, W.target_reverse, hSrcQmin] at hAdj1
      exact completed_join_graph_mono W (hsqLt.trans (hdqLt.trans hmMinLtA)).le hAdj1.symm
    have hCutQmin : cut.Adj w_min (W.target q_min) :=
      ⟨hAdjQmin, by rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; exact fun h => hTgtNeJ_or_not_core h.1⟩
    have hReachTgt : cut.Reachable i (W.target q_min) := hReachMin.trans hCutQmin.reachable
    have hMinPeer : ∀ m' < m_min, ∀ u' q' L' f'' mode'' tl',
        (r.stateAt m' (.inl (W.target q_min))).level = l →
        (r.stateAt m' (.inl (W.target q_min))).core = some f →
        r.events.get? m' = some (.internal (W.target q_min) (), u') →
        (r.stateAt m' (.inl (W.target q_min))).inbox = (q', .initiate L' f'' mode'') :: tl' → False :=
      fun m' hm' u' q' L' f'' mode'' tl' h1 h2 h3 h4 =>
        Nat.find_min hExSide hm' ⟨hm'.trans hmMinLtA, W.target q_min, u', q', L', f'', mode'', tl', hReachTgt, h1, h2, h3, h4⟩
    -- By earlier GHS (`wave_boundary_exit_at_connect_of_peer_no_exit`), `w_min` sent `(q_min, .connect l)` at `s_c < m_min < a`!
    obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
      wave_boundary_exit_at_connect_of_peer_no_exit run distinct onePort hlPos hmMinLtA
        hEarlier forestA hLevMin hCoreMin evMin hdMin hMinPeer
    -- Trace `hSendSc` to its `ChangeRootTrigger` staging `st_c < s_c < a` at `w_min` in `(l, some f)`!
    obtain ⟨st_c, hstcLtSc, actStc, uStc, evStc, hNotOutStc, hWinStc⟩ :=
      sent_connect_has_staging_snapshot run hSendSc
    have hPostStc : r.stateAt (st_c + 1) = uStc := by simp only [Path.stateAt, evStc]
    have hInStc := (hWinStc (st_c + 1) (Nat.lt_succ_self st_c) (Nat.succ_le_of_lt hstcLtSc)).1
    rw [hPostStc] at hInStc
    rcases actual_connect_generation run evStc hNotOutStc hInStc with
      ⟨_, hW⟩ | ⟨p_c, pkt_c, tl_c, hActEq, hdStc, hCauseStc⟩
    · have := hW.2.2; omega
    · subst actStc
      have hTrigStc : ChangeRootTrigger (r.stateAt st_c (.inl w_min)) p_c pkt_c ∧
          l = (r.stateAt st_c (.inl w_min)).level := by
        rw [hSrcQmin] at hCauseStc
        cases hCauseStc with
        | wakingConnect hW => have := hW.2.2; omega
        | wakingTest hW => have := hW.2.2; omega
        | changeRoot hF => exact ⟨Or.inl rfl, hF.2.2⟩
        | parentReport hF hPar hNotS hImp => exact ⟨Or.inr ⟨_, rfl, hPar, hNotS, hImp⟩, hF.2.2⟩
      have hNoInstStcSc : NoInstallation r w_min st_c s_c := by
        intro z hz1 hz2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        rcases Nat.eq_or_lt_of_le hz1 with rfl | hLt
        · rw [hSrcQmin] at evStc hdStc
          rw [evStc] at evZ; injection evZ with hP; injection hP with _ hU; subst hU
          rw [hdStc] at hdZ; injection hdZ with hPair _; injection hPair with _ hpktEq
          rw [hpktEq] at hTrigStc
          rcases hTrigStc.1 with hC | ⟨_, hC, _⟩ <;> cases hC
        · have hMem := (hWinStc z hLt hz2.le).1
          rw [hSrcQmin, internal_step_empty_outbox_oe run evZ] at hMem; simp at hMem
      have hCoreStc : (r.stateAt st_c (.inl w_min)).core = some f :=
        (level_core_const_oe run hstcLtSc.le hNoInstStcSc).2.symm.trans hCoreSc
      have hXwEqJ : x_w = j := trace.owner.symm.trans hSrcJ
      have hWinJ : WinningParentReportAt r j k_w := hXwEqJ ▸ hWin
      have hLevJ : (r.stateAt k_w (.inl j)).level = l := hXwEqJ ▸ hLevW
      have hCoreJ : (r.stateAt k_w (.inl j)).core = some f := hXwEqJ ▸ hCoreW
      have hParJ : (r.stateAt k_w (.inl j)).parent = some (W.reverse debit.port) := by
        have hObs := trace.observedParent; rw [hSrcJ, hParEq] at hObs; exact hObs
      exact trigger_cannot_lie_on_peer_side_oe run distinct onePort hlPos hkwLtA hEarlier forestA
        hpSrc rfl hAdjA hWinJ hLevJ hCoreJ hParJ
        st_c (hstcLtSc.trans (hscLtMin.trans hmMinLtA)) w_min uStc p_c pkt_c tl_c hReachMin
        (by rwa [hSrcQmin] at evStc) (by rwa [hSrcQmin] at hdStc) hTrigStc.1 hTrigStc.2.symm hCoreStc

/-- Master Wave-Boundary Failure Reduction V8: eliminates Component 5 (`origins`
Case 2) losslessly from `first_wave_boundary_failure_v7`, leaving ONLY **1
residual arm**: Component 3 (`staging`). -/
theorem first_wave_boundary_failure_v8 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      (∃ e' tag', FreshConnectStaging W r e' tag' a ∧
        WinningConnectAt W r e' a ∧
        (r.stateAt a (.inl (W.source e'))).level = tag' ∧
        (tag' < completedLevels W r a (W.source e') ∨
          ((r.stateAt a (.inl (W.source e'))).status e' = .basic ∧
            ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target e') ∧
            (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e') (W.source q) ∧
              ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target q) ∧
              W.weight q < W.weight e') ∧
            ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
              (candidateWeight (r.stateAt a (.inl (W.source e'))).bestWeight ≤
                candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
                ChangeRootWeightObstruction W.toLinks r a a) ∧
              ((CompletedJoinGraph W r a).Reachable (W.source e') root ∨
                ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                  MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
                    (W.source p) (W.target p) ∧
                  (((CompletedJoinGraph W r a).Reachable (W.source e') (W.source p) ∧
                      ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                      W.weight p < W.weight e') ∨
                   ((CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                      ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p))))))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hSubT, hArms⟩ :=
    first_wave_boundary_failure_v7 run minimum distinct onePort fails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hSubT
  refine ⟨a, haPos, haLe, hEarlier, hSubT, ?_⟩
  rcases hArms with hC3 | ⟨i, debit, epoch, a0, ha0Lt, hAnnA0, q, hqSrc, hqNe, replacement, _, _, hReqLtRep⟩
  · exact hC3
  · exact (wave_boundary_origins_late_replacement_impossible run distinct onePort haPos hEarlier forestA
      debit epoch ha0Lt hAnnA0 hqSrc hqNe replacement hReqLtRep).elim


end DistributedAlgorithms.GHS.Protocol

