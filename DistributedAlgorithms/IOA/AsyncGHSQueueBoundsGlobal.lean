import DistributedAlgorithms.IOA.AsyncGHSTimeBound
import DistributedAlgorithms.IOA.AsyncGHSWireTimeBound
import DistributedAlgorithms.IOA.AsyncGHSGlobalCorollaries
import DistributedAlgorithms.IOA.AsyncGHSFullMessageBound

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Unconditional global packet upper bound valid at every prefix `n` of every
initialized asynchronous GHS execution (no fairness, liveness, `settled`, or
`noHalt` required). -/
def GlobalPacketBound (N P : Nat) : Nat :=
  4 * (P * (Nat.log 2 N + 2)) + 2 * (N - 1) + 2 * P + N * (Nat.log 2 N + 1)

private def isInitiatePacket : Packet → Bool
  | .initiate _ _ _ => true
  | _ => false

/-- Static outbox-length bound: `handle` runs only when `outbox = []` and stages
at most `(W.incident i).length + 1` packets (`receiveInitiate` + `probe`/`relayReport`);
`wake` stages at most 1 packet. -/
theorem outbox_length_le_incident_succ
    (run : r.IsExecution (network W.toLinks)) (i : Node) (n : Nat) :
    (r.stateAt n (.inl i)).outbox.length ≤ (W.incident i).length + 1 := by
  induction n with
  | zero =>
    have h0 : (r.stateAt 0 (.inl i)).outbox = [] := by
      change (r.start (.inl i)).outbox = []; rw [run.1 (.inl i)]; rfl
    simp [h0]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa only [Path.stateAt, hEv] using ih
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hPart := (run.2 k act u hEv).2 (.inl i)
      unfold Participates at hPart; split at hPart
      · rw [hPart]; exact ih
      · cases act with
        | send _ _ =>
          rcases hPart with ⟨_, _, rest, hOut, hEq⟩
          rw [hEq]; dsimp only
          have hLe : rest.length ≤ (r.stateAt k (.inl i)).outbox.length := by rw [hOut]; simp
          exact hLe.trans ih
        | receive _ _ | stop _ =>
          rcases hPart with ⟨_, hEq⟩; rw [hEq]; exact ih
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq]
          unfold wakeInput wake
          by_cases hStp : (r.stateAt k (.inl i)).stopped = true
          · simp only [hStp, ↓reduceIte]; exact ih
          · simp only [hStp]
            by_cases hAs : (r.stateAt k (.inl i)).phase = .asleep
            · simp only [hAs, ↓reduceIte]
              have hEmpty := (sleeping_quiet_at run k i hAs).1
              cases least W.weight (W.incident i) with
              | none => simp [hEmpty]
              | some _ => simp [emit, select, hEmpty]
            · simp only [hAs, ↓reduceIte]; exact ih
        | internal y x' =>
          cases x'
          rcases hPart with ⟨hEqY, _, _, hNeI, hOutE, hEqH⟩
          subst y
          obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
          rw [hEqH]; unfold handle; rw [hInb]
          let s0 : State Port := {r.stateAt k (.inl i) with inbox := tl}
          change (dispatch (W.incident i) W.weight s0 q pkt).outbox.length ≤ (W.incident i).length + 1
          have hs0Out : s0.outbox = [] := hOutE
          have hWkLen : (wake (W.incident i) W.weight s0).outbox.length ≤ 1 := by
            unfold wake; by_cases hAs : s0.phase = .asleep
            · simp only [hAs, ↓reduceIte]
              cases least W.weight (W.incident i) with
              | none => simp [hs0Out]
              | some _ => simp [emit, select, hs0Out]
            · simp only [hAs, ↓reduceIte]; simp [hs0Out]
          have hRelLen : ∀ s : State Port, (relayReport s).outbox.length ≤ s.outbox.length + 1 := by
            intro s; unfold relayReport; split_ifs
            · cases s.parent <;> simp [emit]
            · exact Nat.le_succ _
          have hPrLen : ∀ s : State Port,
              (probe (W.incident i) W.weight s).outbox.length ≤ s.outbox.length + 1 := by
            intro s; unfold probe
            cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident i)) with
            | none => exact hRelLen {s with testing := none}
            | some _ => simp [emit]
          have hFolLen : ∀ s : State Port, (followBest s).outbox.length ≤ s.outbox.length + 1 := by
            intro s; unfold followBest
            cases s.bestHop with
            | none => exact Nat.le_succ _
            | some _ => dsimp only; split_ifs <;> simp [emit, select]
          have hIncPos : 1 ≤ (W.incident i).length := by
            obtain ⟨d0, _, _, _, hOcc0, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInb
            obtain ⟨_, _, _, hTgt0⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc0 ▸ List.mem_cons_self ..)
            have hSrcQ : W.source q = i := by rwa [W.target_reverse] at hTgt0
            have hMemQ : q ∈ W.incident i := (W.incident_exact i q).mpr hSrcQ
            exact List.length_pos_of_mem hMemQ
          cases pkt with
          | initiate l f mode =>
            unfold dispatch receiveInitiate; dsimp only
            have hFil : (List.filter (fun e => e != q && s0.status e == Status.branch) (W.incident i)).length ≤
                (W.incident i).length := List.length_filter_le ..
            cases mode with
            | searching =>
              simp only [↓reduceIte, hs0Out, List.nil_append]
              have h1 := hPrLen {s0 with
                level := l, core := some f, phase := .searching, parent := some q,
                bestHop := none, bestWeight := none,
                reportsDue := s0.reportsDue + (List.filter (fun e => e != q && s0.status e == Status.branch) (W.incident i)).length,
                outbox := (List.filter (fun e => e != q && s0.status e == Status.branch) (W.incident i)).map (fun e => (e, Packet.initiate l f .searching))}
              simp only [List.length_map] at h1
              exact h1.trans (Nat.add_le_add_right hFil 1)
            | settled =>
              simp only [reduceCtorEq, ↓reduceIte, hs0Out, List.nil_append, List.length_map]
              omega
          | connect lC =>
            unfold dispatch receiveConnect; dsimp only
            by_cases hLtC : lC < (wake (W.incident i) W.weight s0).level
            · rw [ite_eq_left hLtC]
              cases (wake (W.incident i) W.weight s0).core with
              | none => dsimp only [select]; omega
              | some _ => dsimp only; split_ifs <;> (simp only [emit, select, List.length_append, List.length_singleton]; omega)
            · rw [ite_eq_right hLtC]
              by_cases hBas : (wake (W.incident i) W.weight s0).status q = .basic
              · rw [ite_eq_left hBas]; dsimp only [defer]; omega
              · rw [ite_eq_right hBas]; simp only [emit, List.length_append, List.length_singleton]; omega
          | test lT fT =>
            unfold dispatch receiveTest; dsimp only
            by_cases hLtT : lT > (wake (W.incident i) W.weight s0).level
            · rw [ite_eq_left hLtT]; dsimp only [defer]; omega
            · rw [ite_eq_right hLtT]
              by_cases hNeC : fT ≠ (wake (W.incident i) W.weight s0).core
              · rw [ite_eq_left hNeC]; simp only [emit, List.length_append, List.length_singleton]; omega
              · rw [ite_eq_right hNeC]
                have hRjOut : (rejectBasic (wake (W.incident i) W.weight s0) q).outbox =
                    (wake (W.incident i) W.weight s0).outbox := by unfold rejectBasic; split_ifs <;> rfl
                by_cases hSlot : (wake (W.incident i) W.weight s0).testing = some q
                · rw [ite_eq_left hSlot]
                  have h1 := hPrLen (rejectBasic (wake (W.incident i) W.weight s0) q)
                  rw [hRjOut] at h1; omega
                · rw [ite_eq_right hSlot]; simp only [emit, List.length_append, List.length_singleton, hRjOut]; omega
          | accept =>
            unfold dispatch
            have h1 := hRelLen (updateBest {s0 with testing := none} q (some (W.weight q)))
            have hUp : (updateBest {s0 with testing := none} q (some (W.weight q))).outbox = [] := by
              unfold updateBest; split_ifs <;> exact hs0Out
            rw [hUp] at h1; simp only [List.length_nil, Nat.zero_add] at h1
            exact h1.trans (Nat.le_add_left 1 _)
          | reject =>
            unfold dispatch
            have h1 := hPrLen (rejectBasic s0 q)
            have hRj : (rejectBasic s0 q).outbox = [] := by
              unfold rejectBasic; split_ifs <;> exact hs0Out
            rw [hRj] at h1; simp only [List.length_nil, Nat.zero_add] at h1
            exact h1.trans (Nat.le_add_left 1 _)
          | report wR =>
            unfold dispatch receiveReport; dsimp only
            by_cases hNP : s0.parent ≠ some q
            · rw [ite_eq_left hNP]
              have h1 := hRelLen (updateBest {s0 with reportsDue := s0.reportsDue - 1} q wR)
              have hUp : (updateBest {s0 with reportsDue := s0.reportsDue - 1} q wR).outbox = [] := by
                unfold updateBest; split_ifs <;> exact hs0Out
              rw [hUp] at h1; simp at h1; omega
            · rw [ite_eq_right hNP]
              by_cases hS : s0.phase = .searching
              · rw [ite_eq_left hS]; dsimp only [defer]; rw [hs0Out]; simp
              · rw [ite_eq_right hS]
                by_cases hImp : improves s0.bestWeight wR = true
                · rw [ite_eq_left hImp]; have h1 := hFolLen s0; rw [hs0Out] at h1; simp at h1; omega
                · rw [ite_eq_right hImp]
                  by_cases hH : wR = none ∧ s0.bestWeight = none
                  · rw [ite_eq_left hH]; rw [hs0Out]; simp
                  · rw [ite_eq_right hH]; rw [hs0Out]; simp
          | changeRoot =>
            unfold dispatch; have h1 := hFolLen s0; rw [hs0Out] at h1
            simp only [List.length_nil, Nat.zero_add] at h1
            exact h1.trans (Nat.le_add_left 1 _)

/-- Corollary: `outbox.length ≤ Fintype.card Port + 1` at every state `n`. -/
theorem outbox_length_le_card_ports_succ [Fintype Port]
    (run : r.IsExecution (network W.toLinks)) (i : Node) (n : Nat) :
    (r.stateAt n (.inl i)).outbox.length ≤ Fintype.card Port + 1 := by
  have h1 := outbox_length_le_incident_succ run i n
  have hNodup : (W.incident i).Nodup := W.incident_nodup i
  have hLe : (W.incident i).length ≤ Fintype.card Port := by
    have hSub : (W.incident i).toFinset.card ≤ Fintype.card Port := Finset.card_le_univ _
    rwa [List.toFinset_card_of_nodup hNodup] at hSub
  omega

private theorem outbox_initiate_count_le_one_unique_send
    (run : r.IsExecution (network W.toLinks)) {i : Node} {j a1 a2 : Nat} {p : Port} {m1 m2 : Packet} {t1 t2}
    (hj1 : j < a1) (hj2 : j < a2) (ha12 : a1 < a2)
    (hI1 : isInitiatePacket m1 = true) (hI2 : isInitiatePacket m2 = true)
    (hSend1 : r.events.get? a1 = some (.send p m1, t1))
    (hSend2 : r.events.get? a2 = some (.send p m2, t2))
    (hWin1 : ∀ k, j < k → k ≤ a1 → (p, m1) ∈ (r.stateAt k (.inl i)).outbox)
    (hWin2 : ∀ k, j < k → k ≤ a2 → (p, m2) ∈ (r.stateAt k (.inl i)).outbox)
    (hNoHand : ∀ k, j < k → k < a2 → ¬ HandlerAt r i k)
    (hOne : ((r.stateAt (j + 1) (.inl i)).outbox.filter (fun x => x.1 == p && isInitiatePacket x.2)).length ≤ 1) :
    False := by
  let pred : Port × Packet → Bool := fun x => x.1 == p && isInitiatePacket x.2
  have hAwK : ∀ k, j + 1 ≤ k → k ≤ a2 → (r.stateAt k (.inl i)).phase ≠ .asleep := by
    intro k hk1 hk2 hAs
    have hE := (sleeping_quiet_at run k i hAs).1
    have hM := hWin2 k (by omega) hk2
    rw [hE] at hM; cases hM
  have hDec : ∀ k, j + 1 ≤ k → k ≤ a2 →
      ((r.stateAt k (.inl i)).outbox.filter pred).length + (if a1 < k then 1 else 0) ≤
      ((r.stateAt (j + 1) (.inl i)).outbox.filter pred).length := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => simp [show ¬ a1 < j + 1 by omega]
    | succ m hm ih =>
      have hIH := ih (by omega)
      have hAwM := hAwK m hm (by omega)
      cases hEv : r.events.get? m with
      | none =>
        have hEq : r.stateAt (m + 1) = r.stateAt m := by simp only [Path.stateAt, hEv]
        rw [hEq]
        by_cases hEqA1 : m = a1
        · subst hEqA1; rw [hSend1] at hEv; cases hEv
        · have hIte : (if a1 < m + 1 then 1 else 0) = (if a1 < m then 1 else 0) := by split_ifs <;> omega
          rw [hIte]; exact hIH
      | some ap =>
        rcases ap with ⟨act, u⟩
        have hPost : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart := (run.2 m act u hEv).2 (.inl i)
        unfold Participates at hPart; split at hPart
        · rw [hPart]
          by_cases hEqA1 : m = a1
          · subst m
            rw [hSend1] at hEv; cases Option.some.inj hEv
            have hSrcP : W.source p = i := outbox_packet_at_source run (hWin1 a1 hj1 le_rfl)
            exfalso
            have hNotAbs : (process W.toLinks i).role (.send p m1) ≠ .absent := by
              simp [process, PointToPoint.role, PointToPoint.control, hSrcP]
            exact hNotAbs (by assumption)
          · have hIte : (if a1 < m + 1 then 1 else 0) = (if a1 < m then 1 else 0) := by split_ifs <;> omega
            rw [hIte]; exact hIH
        · cases act with
          | send q mq =>
            rcases hPart with ⟨_, _, rest, hOut, hEq⟩
            rw [hEq]; dsimp only
            by_cases hEqA1 : m = a1
            · subst hEqA1
              rw [hSend1] at hEv
              have hEqQ : q = p := (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hEv)).1).1.symm
              have hEqM : mq = m1 := (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hEv)).1).2.symm
              subst hEqQ; subst hEqM
              rw [hOut] at hIH
              have hPred1 : pred (q, mq) = true := by simp [pred, hI1]
              simp only [List.filter_cons, hPred1, ↓reduceIte, List.length_cons] at hIH
              simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte] at hIH ⊢
              omega
            · have hIte : (if a1 < m + 1 then 1 else 0) = (if a1 < m then 1 else 0) := by split_ifs <;> omega
              rw [hIte]
              have hLe : (rest.filter pred).length ≤ ((r.stateAt m (.inl i)).outbox.filter pred).length := by
                rw [hOut]; simp only [List.filter_cons]; split_ifs <;> simp
              omega
          | receive _ _ | stop _ =>
            rcases hPart with ⟨_, hEq⟩; rw [hEq]
            by_cases hEqA1 : m = a1
            · subst hEqA1; rw [hSend1] at hEv; cases hEv
            · have hIte : (if a1 < m + 1 then 1 else 0) = (if a1 < m then 1 else 0) := by split_ifs <;> omega
              rw [hIte]; exact hIH
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq]
            have hEqO : (wakeInput W.toLinks i (r.stateAt m (.inl i))).outbox =
                (r.stateAt m (.inl i)).outbox := by
              unfold wakeInput wake
              by_cases hStp : (r.stateAt m (.inl i)).stopped = true
              · simp [hStp]
              · simp [hStp, hAwM]
            rw [hEqO]
            by_cases hEqA1 : m = a1
            · subst hEqA1; rw [hSend1] at hEv; cases hEv
            · have hIte : (if a1 < m + 1 then 1 else 0) = (if a1 < m then 1 else 0) := by split_ifs <;> omega
              rw [hIte]; exact hIH
          | internal y x' =>
            cases x'; rcases hPart with ⟨hEqY, _, _, _, _, _⟩; subst y
            exact (hNoHand m (by omega) (by omega) ⟨u, hEv⟩).elim
  have hAtA2 := hDec a2 (by omega) le_rfl
  simp only [ha12, ↓reduceIte] at hAtA2
  have hMemA2 : (p, m2) ∈ (r.stateAt a2 (.inl i)).outbox := hWin2 a2 hj2 le_rfl
  have hPosA2 : 0 < ((r.stateAt a2 (.inl i)).outbox.filter pred).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hMemA2, by simp [pred, hI2]⟩)
  dsimp only [pred] at hAtA2 hPosA2
  omega

private theorem nodup_filter_eq_length_le_one {α : Type} [DecidableEq α] {l : List α}
    (hNd : l.Nodup) (a : α) : (l.filter (fun x => x == a)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdTl⟩
    simp only [List.filter_cons]
    by_cases hEq : hd = a
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hZero : tl.filter (fun x => x == hd) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hB; rw [beq_iff_eq] at hB; subst hB; exact hNotMem hx
      rw [hZero]; simp
    · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
      exact ih hNdTl

/-- Unconditional upper bound on `InitiateSends r n` for EVERY initialized
execution `r` and EVERY prefix `n : Nat` (no fairness, liveness, `settled`, or
`noHalt` required): `Nat.card (InitiateSends r n) ≤ |Port| * (⌊log₂ N⌋ + 2)`. -/
theorem initiate_sends_le_ports_mul_log_add_two [Fintype Port] [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat) :
    Nat.card (InitiateSends r n) ≤ Fintype.card Port * (Nat.log 2 (Fintype.card Node) + 2) := by
  classical
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : ∀ m, (BranchGraph W (r.stateAt m)).IsAcyclic :=
    fun m => minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort m)
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (y : Node), a ≤ b →
      (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hNoDrop m y)
  let L := Nat.log 2 (Fintype.card Node)
  let pOf (a : InitiateSends r n) : Port := a.property.choose
  have hClassify : ∀ a : InitiateSends r n,
      ∃ tag : Fin (L + 2), ∃ j < a.val.val, ∃ u,
        r.events.get? j = some (.internal (W.source (pOf a)) (), u) ∧
        (∃ l f m t, r.events.get? a.val.val = some (.send (pOf a) (.initiate l f m), t) ∧
          (∀ k, j < k → k ≤ a.val.val → (pOf a, Packet.initiate l f m) ∈ (r.stateAt k (.inl (W.source (pOf a)))).outbox)) ∧
        ((tag.val = 0 ∧ JoinCompletedAt W.toLinks r (W.reverse (pOf a)) j) ∨
         (0 < tag.val ∧ (r.stateAt (j + 1) (.inl (W.source (pOf a)))).level = tag.val ∧
           ∃ q l f m tl, q ≠ pOf a ∧ (r.stateAt j (.inl (W.source (pOf a)))).inbox = (q, .initiate l f m) :: tl)) := by
    intro a
    obtain ⟨l, f, m, t, hSend⟩ := a.property.choose_spec
    obtain ⟨j, hjLt, u, hEvJ, hWinJ, hCases⟩ := sent_initiate_handler_cases_with_branch run hSend
    rcases hCases with ⟨_, _, ⟨q, tl, hNe, hHd⟩⟩ | ⟨k_c, tl_c, hHdC, hComp, _⟩
    · have hSt := hStrict j (W.source (pOf a)) q l f m tl u hEvJ hHd
      have hLevLe : (r.stateAt (j + 1) (.inl (W.source (pOf a)))).level ≤ L :=
        installed_level_le_log2_card run (j + 1) (hForest (j + 1)) ((hCert (j + 1)).ext.boundary.upper _)
      refine ⟨⟨(r.stateAt (j + 1) (.inl (W.source (pOf a)))).level,
          Nat.lt_succ_of_le (hLevLe.trans (Nat.le_succ _))⟩,
        j, hjLt, u, hEvJ, ⟨l, f, m, t, hSend, hWinJ⟩,
        Or.inr ⟨Nat.zero_lt_of_lt hSt, rfl, q, l, f, m, tl, hNe, hHd⟩⟩
    · have hJoin : JoinCompletedAt W.toLinks r (W.reverse (pOf a)) j := by
        refine ⟨k_c, u, tl_c, ?_, ?_, ?_⟩
        · rwa [W.target_reverse]
        · rwa [W.target_reverse, W.reverse_reverse]
        · rwa [W.target_reverse, W.reverse_reverse]
      exact ⟨⟨0, by omega⟩, j, hjLt, u, hEvJ, ⟨l, f, m, t, hSend, hWinJ⟩, Or.inl ⟨rfl, hJoin⟩⟩
  let map (a : InitiateSends r n) : Port × Fin (L + 2) := (pOf a, (hClassify a).choose)
  have hInj : Function.Injective map := by
    intro a b hEq
    have hPeq : pOf a = pOf b := congrArg Prod.fst hEq
    have hTeq : (hClassify a).choose = (hClassify b).choose := congrArg Prod.snd hEq
    obtain ⟨ja, hjaLt, ua, hEvA, ⟨la, fa, ma, ta, hSendA, hWinA⟩, hTagA⟩ := (hClassify a).choose_spec
    obtain ⟨jb, hjbLt, ub, hEvB, ⟨lb, fb, mb, tb, hSendB, hWinB⟩, hTagB⟩ := (hClassify b).choose_spec
    rw [← hPeq] at hEvB hSendB hWinB
    have hJeq : ja = jb := by
      rcases hTagA with ⟨_, hJoinA⟩ | ⟨_, hLevA, qa, la', fa', ma', tla, _, hHdA⟩
      · rcases hTagB with ⟨_, hJoinB⟩ | ⟨hPosB, _, _, _, _, _, _, _, _⟩
        · have hJoinB' : JoinCompletedAt W.toLinks r (W.reverse (pOf a)) jb := by rw [hPeq]; exact hJoinB
          rcases hJoinA with ⟨ka, ua', tla', hEvA', hHdA', hCompA'⟩
          rcases hJoinB' with ⟨kb, ub', tlb', hEvB', hHdB', hCompB'⟩
          exact completed_connect_index_unique run hEvA' hHdA' hCompA' hEvB' hHdB' hCompB'
        · rw [← hTeq] at hPosB; omega
      · rcases hTagB with ⟨hZ2, _⟩ | ⟨_, hLevB, qb, lb', fb', mb', tlb, _, hHdB⟩
        · rw [← hTeq] at hZ2; omega
        · have hLevB' : (r.stateAt (jb + 1) (.inl (W.source (pOf a)))).level = (hClassify b).choose.val := by
            rw [hPeq]; exact hLevB
          have hHdB' : (r.stateAt jb (.inl (W.source (pOf a)))).inbox = (qb, .initiate lb' fb' mb') :: tlb := by
            rw [hPeq]; exact hHdB
          have hEqLev : (r.stateAt (ja + 1) (.inl (W.source (pOf a)))).level =
              (r.stateAt (jb + 1) (.inl (W.source (pOf a)))).level :=
            hLevA.trans ((congrArg Fin.val hTeq).trans hLevB'.symm)
          rcases lt_trichotomy ja jb with hLt | hEqJ | hGt
          · have hM := hNoDropMono (W.source (pOf a)) (show ja + 1 ≤ jb by omega)
            have hS := hStrict jb (W.source (pOf a)) qb lb' fb' mb' tlb ub hEvB hHdB'
            omega
          · exact hEqJ
          · have hM := hNoDropMono (W.source (pOf a)) (show jb + 1 ≤ ja by omega)
            have hS := hStrict ja (W.source (pOf a)) qa la' fa' ma' tla ua hEvA hHdA
            omega
    subst hJeq
    have hOneP : ((r.stateAt (ja + 1) (.inl (W.source (pOf a)))).outbox.filter
        (fun x => x.1 == pOf a && isInitiatePacket x.2)).length ≤ 1 := by
      have hPost : r.stateAt (ja + 1) = ua := by simp only [Path.stateAt, hEvA]
      rw [hPost]
      have hPart := (run.2 ja (.internal (W.source (pOf a)) ()) ua hEvA).2 (.inl (W.source (pOf a)))
      have hLoc : localStep W.toLinks (W.source (pOf a)) (r.stateAt ja (.inl (W.source (pOf a))))
          (.internal (W.source (pOf a)) ()) (ua (.inl (W.source (pOf a)))) := by
        unfold Participates at hPart; split at hPart
        · simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control] at *
        · exact hPart
      rcases hLoc with ⟨_, _, _, _, hOutE, hEqH⟩
      rcases hTagA with ⟨_, hJoinA⟩ | ⟨_, _, qa, la', fa', ma', tla, _, hHdA⟩
      · rcases hJoinA with ⟨kc, _, tlc, _, hHdC, _⟩
        rw [W.target_reverse, W.reverse_reverse] at hHdC
        rw [hEqH]; unfold handle; rw [hHdC]
        let s0 : State Port := {r.stateAt ja (.inl (W.source (pOf a))) with inbox := tlc}
        change ((dispatch (W.incident (W.source (pOf a))) W.weight s0 (pOf a) (.connect kc)).outbox.filter
          (fun x => x.1 == pOf a && isInitiatePacket x.2)).length ≤ 1
        have hs0Out : s0.outbox = [] := hOutE
        have hWkZero : ((wake (W.incident (W.source (pOf a))) W.weight s0).outbox.filter
            (fun x => x.1 == pOf a && isInitiatePacket x.2)).length = 0 := by
          unfold wake; by_cases hAs : s0.phase = .asleep
          · rw [ite_eq_left hAs]
            cases least W.weight (W.incident (W.source (pOf a))) with
            | none => simp [hs0Out]
            | some _ => simp [emit, select, hs0Out, isInitiatePacket]
          · rw [ite_eq_right hAs]; simp [hs0Out]
        unfold dispatch receiveConnect; dsimp only
        by_cases hLtC : kc < (wake (W.incident (W.source (pOf a))) W.weight s0).level
        · rw [ite_eq_left hLtC]
          cases (wake (W.incident (W.source (pOf a))) W.weight s0).core with
          | none => dsimp only [select]; omega
          | some _ =>
            dsimp only; split_ifs <;>
              (simp only [emit, select, List.filter_append, List.length_append, hWkZero, Nat.zero_add];
               simp [isInitiatePacket])
        · rw [ite_eq_right hLtC]
          by_cases hBas : (wake (W.incident (W.source (pOf a))) W.weight s0).status (pOf a) = .basic
          · rw [ite_eq_left hBas]; dsimp only [defer]; omega
          · rw [ite_eq_right hBas]
            simp only [emit, List.filter_append, List.length_append, hWkZero, Nat.zero_add]
            simp [isInitiatePacket]
      · rw [hEqH]; unfold handle; rw [hHdA]
        let s0 : State Port := {r.stateAt ja (.inl (W.source (pOf a))) with inbox := tla}
        change ((dispatch (W.incident (W.source (pOf a))) W.weight s0 qa (.initiate la' fa' ma')).outbox.filter
          (fun x => x.1 == pOf a && isInitiatePacket x.2)).length ≤ 1
        have hs0Out : s0.outbox = [] := hOutE
        have hRelKeep : ∀ s : State Port,
            ((relayReport s).outbox.filter (fun x => x.1 == pOf a && isInitiatePacket x.2)).length =
            (s.outbox.filter (fun x => x.1 == pOf a && isInitiatePacket x.2)).length := by
          intro s; unfold relayReport; split_ifs
          · cases s.parent with
            | none => rfl
            | some _ => simp [emit, List.filter_append, isInitiatePacket]
          · rfl
        have hPrKeep : ∀ s : State Port,
            ((probe (W.incident (W.source (pOf a))) W.weight s).outbox.filter
              (fun x => x.1 == pOf a && isInitiatePacket x.2)).length =
            (s.outbox.filter (fun x => x.1 == pOf a && isInitiatePacket x.2)).length := by
          intro s; unfold probe
          cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident (W.source (pOf a)))) with
          | none => exact hRelKeep {s with testing := none}
          | some _ => simp [emit, List.filter_append, isInitiatePacket]
        have hChildLe : ∀ (children : List Port), children.Nodup →
            ((children.map (fun e => (e, Packet.initiate la' fa' ma'))).filter
              (fun x => x.1 == pOf a && isInitiatePacket x.2)).length ≤ 1 := by
          intro children hNd
          rw [List.filter_map]
          have hComp : ((fun x : Port × Packet => x.1 == pOf a && isInitiatePacket x.2) ∘
              fun e => (e, Packet.initiate la' fa' ma')) = (fun e => e == pOf a) := by
            funext e; simp [isInitiatePacket]
          rw [hComp, List.length_map]
          exact nodup_filter_eq_length_le_one hNd (pOf a)
        unfold dispatch receiveInitiate; dsimp only
        have hNdCh : (List.filter (fun e => e != qa && s0.status e == Status.branch)
            (W.incident (W.source (pOf a)))).Nodup := (W.incident_nodup (W.source (pOf a))).filter _
        cases ma' with
        | searching =>
          simp only [↓reduceIte, hs0Out, List.nil_append]
          rw [hPrKeep]
          exact hChildLe _ hNdCh
        | settled =>
          simp only [reduceCtorEq, ↓reduceIte, hs0Out, List.nil_append]
          exact hChildLe _ hNdCh
    rcases lt_trichotomy a.val.val b.val.val with hLt | hEqV | hGt
    · exfalso
      have hNoH : ∀ k, ja < k → k < b.val.val → ¬ HandlerAt r (W.source (pOf a)) k := by
        intro k hk1 hk2 ⟨u', hEvK⟩
        have hPartK := (run.2 k (.internal (W.source (pOf a)) ()) u' hEvK).2 (.inl (W.source (pOf a)))
        unfold Participates at hPartK; split at hPartK
        · simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control] at *
        · have hOutE := hPartK.2.2.2.2.1
          have hM := hWinB k hk1 hk2.le
          rw [hOutE] at hM; cases hM
      exact outbox_initiate_count_le_one_unique_send run hjaLt hjbLt hLt rfl rfl hSendA hSendB hWinA hWinB hNoH hOneP
    · exact Subtype.ext (Fin.ext hEqV)
    · exfalso
      have hNoH : ∀ k, ja < k → k < a.val.val → ¬ HandlerAt r (W.source (pOf a)) k := by
        intro k hk1 hk2 ⟨u', hEvK⟩
        have hPartK := (run.2 k (.internal (W.source (pOf a)) ()) u' hEvK).2 (.inl (W.source (pOf a)))
        unfold Participates at hPartK; split at hPartK
        · simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control] at *
        · have hOutE := hPartK.2.2.2.2.1
          have hM := hWinA k hk1 hk2.le
          rw [hOutE] at hM; cases hM
      exact outbox_initiate_count_le_one_unique_send run hjbLt hjaLt hGt rfl rfl hSendB hSendA hWinB hWinA hNoH hOneP
  have : Fintype (InitiateSends r n) := by unfold InitiateSends; infer_instance
  have hCard := Nat.card_le_card_of_injective map hInj
  simpa [L, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] using hCard

omit [DecidableEq Node] [DecidableEq Port] in
private theorem physical_packets_split_counts'
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :
    Nat.card (PhysicalPacketSends r n) ≤
      Nat.card (SearchPacketSends r n) + Nat.card (ChangeRootSends r n) := by
  classical
  let index : SearchPacketSends r n ⊕ ChangeRootSends r n → Fin n :=
    Sum.elim Subtype.val Subtype.val
  have splitPacket (a : PhysicalPacketSends r n) : ∃ c, index c = a.val := by
    obtain ⟨p, m, t, event⟩ := a.property
    by_cases routing : m = .changeRoot
    · exact ⟨.inr ⟨a.val, p, t, routing ▸ event⟩, rfl⟩
    · exact ⟨.inl ⟨a.val, p, m, t, event, routing⟩, rfl⟩
  let map (a : PhysicalPacketSends r n) := (splitPacket a).choose
  have injective : Function.Injective map := by
    intro a b same
    exact Subtype.ext ((splitPacket a).choose_spec.symm.trans
      ((congrArg index same).trans (splitPacket b).choose_spec))
  have : Fintype (SearchPacketSends r n) := by unfold SearchPacketSends; infer_instance
  have : Fintype (ChangeRootSends r n) := by unfold ChangeRootSends; infer_instance
  have result := Nat.card_le_card_of_injective map injective
  rwa [Nat.card_sum] at result

/-- Unconditional global physical packet count bound for EVERY initialized
execution `r` and EVERY prefix `n : Nat` (no fairness, liveness, `settled`, or
`noHalt` required). -/
theorem physical_packet_sends_le_global_bound [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat) :
    Nat.card (PhysicalPacketSends r n) ≤
      GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort n)
  have hInit := initiate_sends_le_ports_mul_log_add_two run minimum distinct onePort n
  have hSearch := physical_search_packets_le_of_initiate_bound W run onePort hForest
    (fun k _ => (hCert k).ext.boundary.counts)
    (fun k _ i hD => wave_boundary_positive_reportsDue_global run minimum distinct onePort k i hD)
    hInit
  have hChange := changeRoot_sends_le_card_mul_log2_succ_global run minimum distinct onePort n
  have hSplit := physical_packets_split_counts' r n
  unfold GlobalPacketBound
  omega

/-- Unconditional wire-FIFO length bound at every step `n` of every initialized
execution `r` (no `noHalt` or `fair` required). -/
theorem wire_length_le_global_packet_bound [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (p : Port) (n : Nat) :
    (wirePackets (r.stateAt n) p).length ≤
      GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
  have hLe : (wirePackets (r.stateAt n) p).length ≤ Nat.card (PhysicalPacketSends r n) := by
    classical
    induction n with
    | zero =>
      have h0 : wirePackets (r.stateAt 0) p = [] := run.1 (.inr p)
      simp [h0]
    | succ k ih =>
      have : Fintype (PhysicalPacketSends r k) := by unfold PhysicalPacketSends; infer_instance
      have : Fintype (PhysicalPacketSends r (k + 1)) := by unfold PhysicalPacketSends; infer_instance
      have hSub : Nat.card (PhysicalPacketSends r k) ≤ Nat.card (PhysicalPacketSends r (k + 1)) := by
        let f : PhysicalPacketSends r k → PhysicalPacketSends r (k + 1) := fun x => ⟨Fin.castSucc x.1, x.2⟩
        exact Nat.card_le_card_of_injective f (fun a b hab =>
          Subtype.ext (Fin.ext (congrArg (fun x => x.1.1) hab)))
      cases hEv : r.events.get? k with
      | none =>
        have hEq : r.stateAt (k + 1) = r.stateAt k := by simp only [Path.stateAt, hEv]
        rw [hEq]; exact ih.trans hSub
      | some ap =>
        rcases ap with ⟨act, t⟩
        have hPost : r.stateAt (k + 1) = t := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
            (r.stateAt k (.inr p)) act (t (.inr p)) := (run.2 k act t hEv).2 (.inr p)
        unfold Participates at hPart; split at hPart
        · have hEq : wirePackets t p = wirePackets (r.stateAt k) p := hPart
          rw [hEq]; exact ih.trans hSub
        · cases act with
          | send q m =>
            by_cases hEqP : q = p
            · subst hEqP
              have hStep : wirePackets t q = wirePackets (r.stateAt k) q ++ [m] := by
                simpa [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
              rw [hStep, List.length_append, List.length_singleton]
              let g : PhysicalPacketSends r k ⊕ Unit → PhysicalPacketSends r (k + 1)
                | .inl x => ⟨Fin.castSucc x.1, x.2⟩
                | .inr () => ⟨Fin.last k, q, m, t, hEv⟩
              have hInjG : Function.Injective g := by
                intro a b hab
                cases a with
                | inl x =>
                  cases b with
                  | inl y => exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg (fun z => z.1.1) hab)))
                  | inr _ => have hVal : x.1.val = k := congrArg (fun z => z.1.1) hab; omega
                | inr _ =>
                  cases b with
                  | inl y => have hVal : k = y.1.val := congrArg (fun z => z.1.1) hab; omega
                  | inr _ => rfl
              have hCard := Nat.card_le_card_of_injective g hInjG
              rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hCard
              exact (Nat.add_le_add_right ih 1).trans hCard
            · exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, hEqP] at hPart
          | receive q m =>
            by_cases hEqP : q = p
            · subst hEqP
              have hStep : wirePackets (r.stateAt k) q = m :: wirePackets t q := by
                simpa [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
              have hLen : (wirePackets t q).length ≤ (wirePackets (r.stateAt k) q).length := by rw [hStep]; simp
              exact hLen.trans (ih.trans hSub)
            · exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, hEqP] at hPart
          | internal _ _ | invoke _ _ | respond _ _ | stop _ =>
            exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] at hPart
  exact hLe.trans (physical_packet_sends_le_global_bound run minimum distinct onePort n)

/-- Unconditional inbox-length bound at every step `n` of every initialized
execution `r`: every entry in `inbox(n, i)` is labeled by a distinct delivery
index `d < n` (`inboxOccurrences`), each matching a distinct physical send
index `a < d < n` (`receive_has_wire_occurrence` + `wire_occurrence_send_ne_of_receive_lt`),
so `inbox.length ≤ Nat.card (PhysicalPacketSends r n) ≤ GlobalPacketBound N P`. -/
theorem inbox_length_le_global_packet_bound [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (i : Node) (n : Nat) :
    (r.stateAt n (.inl i)).inbox.length ≤
      GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
  classical
  -- Track `inboxOccurrences W.toLinks r i n` has `Nodup` on delivery indices `.1`
  have hNodup : ((inboxOccurrences W.toLinks r i n).map Prod.fst).Nodup := by
    induction n with
    | zero => simp [inboxOccurrences]
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none => simpa only [inboxOccurrences, hEv] using ih
      | some ap =>
        rcases ap with ⟨act, u⟩
        cases act with
        | send _ _ | invoke _ _ | respond _ _ | stop _ =>
          simpa only [inboxOccurrences, hEv] using ih
        | receive p m =>
          by_cases hT : W.target p = i
          · simp only [inboxOccurrences, hEv, ite_eq_left hT, List.map_append, List.map_singleton,
              List.nodup_append, List.nodup_singleton, List.mem_singleton]
            refine ⟨ih, trivial, fun x hx b hEq => ?_⟩
            subst hEq
            intro hXk; subst hXk
            obtain ⟨⟨d, q, msg⟩, hMem, hFst⟩ := List.mem_map.mp hx
            dsimp only at hFst; subst hFst
            have hLt := (inbox_occurrence_label_is_delivery W.toLinks hMem).1
            omega
          · simpa only [inboxOccurrences, hEv, ite_eq_right hT] using ih
        | internal j x =>
          cases x
          by_cases hJ : j = i
          · subst hJ
            simp only [inboxOccurrences, hEv, ite_true]
            split_ifs
            · cases hOcc : inboxOccurrences W.toLinks r j k with
              | nil => simp
              | cons hd tl =>
                rw [hOcc, List.map_cons, List.nodup_cons] at ih
                simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.map_append,
                  List.map_cons, List.map_nil, List.nodup_append, List.nodup_singleton, List.mem_singleton]
                refine ⟨ih.2, trivial, fun x hx b hEq => ?_⟩
                subst hEq; intro hEq2; subst hEq2; exact ih.1 hx
            · cases hOcc : inboxOccurrences W.toLinks r j k with
              | nil => simp
              | cons hd tl =>
                rw [hOcc, List.map_cons, List.nodup_cons] at ih
                exact ih.2
          · simpa only [inboxOccurrences, hEv, ite_eq_right hJ] using ih
  have hLenEq : (r.stateAt n (.inl i)).inbox.length = (inboxOccurrences W.toLinks r i n).length := by
    have := congrArg List.length (inbox_occurrences_erase W.toLinks run i n)
    simpa using this.symm
  -- Map each index `idx : Fin (inboxOccurrences ...).length` to its send index in `PhysicalPacketSends r n`!
  let occ := inboxOccurrences W.toLinks r i n
  have hEachSend : ∀ idx : Fin occ.length,
      ∃ a : PhysicalPacketSends r n, ∃ p m t u,
        r.events.get? a.val.val = some (.send p m, u) ∧
        r.events.get? (occ[idx.val]).1 = some (.receive p m, t) ∧
        WireOccurrenceMatch r p a.val.val (occ[idx.val]).1 := by
    intro idx
    have hMem : occ[idx.val] ∈ occ := List.getElem_mem idx.isLt
    rcases hEntry : occ[idx.val] with ⟨d, q, msg⟩
    rw [hEntry] at hMem
    obtain ⟨hdLt, t, hRecv, _⟩ := inbox_occurrence_label_is_delivery W.toLinks hMem
    obtain ⟨a, haLtD, u, hSend, hMatch⟩ := receive_has_wire_occurrence run hRecv
    exact ⟨⟨⟨a, haLtD.trans hdLt⟩, W.reverse q, msg, u, hSend⟩, W.reverse q, msg, t, u, hSend, hRecv, hMatch⟩
  let f : Fin occ.length → PhysicalPacketSends r n := fun idx => (hEachSend idx).choose
  have hInj : Function.Injective f := by
    intro x y hEq
    obtain ⟨px, mx, tx, ux, hSx, hRx, hMx⟩ := (hEachSend x).choose_spec
    obtain ⟨py, my, ty, uy, hSy, hRy, hMy⟩ := (hEachSend y).choose_spec
    have hAeq : (f x).val.val = (f y).val.val := congrArg (fun z => z.1.1) hEq
    have hSameP : px = py := by
      have hS1 : r.events.get? (f x).val.val = some (.send px mx, ux) := hSx
      have hS2 : r.events.get? (f x).val.val = some (.send py my, uy) := hAeq ▸ hSy
      rw [hS1] at hS2
      exact (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hS2)).1).1
    subst hSameP
    have hDeq : (occ[x.val]).1 = (occ[y.val]).1 := by
      rcases lt_trichotomy (occ[x.val]).1 (occ[y.val]).1 with hLt | hE | hGt
      · exact (wire_occurrence_send_ne_of_receive_lt hLt hRx hMx hMy hAeq).elim
      · exact hE
      · exact (wire_occurrence_send_ne_of_receive_lt hGt hRy hMy hMx hAeq.symm).elim
    have hFinEq : (⟨x.val, by simp⟩ : Fin (occ.map Prod.fst).length) = ⟨y.val, by simp⟩ :=
      (List.nodup_iff_injective_getElem.mp hNodup) (by simpa using hDeq)
    exact Fin.ext (by have := congrArg Fin.val hFinEq; simpa using this)
  have : Fintype (PhysicalPacketSends r n) := by unfold PhysicalPacketSends; infer_instance
  have hCard := Nat.card_le_card_of_injective f hInj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hCard
  rw [hLenEq]
  exact hCard.trans (physical_packet_sends_le_global_bound run minimum distinct onePort n)

section TimedHopPrimitives

variable [Countable Node] [Countable Port]
variable {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}

/-- Static send-and-deliver latency cap for any packet staged in `outbox`. -/
def StaticSendDeliverCap (N P : Nat) (ell d : Duration) : ℝ≥0 :=
  (P + 1) • ell.val + (GlobalPacketBound N P + 1) • d.val

/-- Static inbox-turn latency cap for any packet buffered in `inbox`. -/
def StaticInboxTurnCap (N P : Nat) (ell ellH : Duration) : ℝ≥0 :=
  (GlobalPacketBound N P + 1) • ((P + 1) • ell.val + ellH.val)

/-- Combined static single-hop latency cap (outbox send + FIFO wire delivery +
inbox head turn at receiver). -/
def StaticHopCap (N P : Nat) (ell ellH d : Duration) : ℝ≥0 :=
  StaticSendDeliverCap N P ell d + StaticInboxTurnCap N P ell ellH

omit [DecidableEq Node] [Countable Node] [Countable Port] in
private theorem linkReceived_step_receive {p : Port} {k : Nat} {m : Packet} {u : Config Node Port}
    (hEv : r.events.get? k = some (.receive p m, u)) :
    (PointToPoint.linkReceived r p (k + 1)).length = (PointToPoint.linkReceived r p k).length + 1 := by
  have signatureDecode (a : Action Node Port) :
      signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) a =
        (PointToPoint.port p a).isSome := by
    cases a <;> simp [signature, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
    all_goals split <;> simp_all
  have count : r.localCount (PointToPoint.fifo p) (k + 1) =
      r.localCount (PointToPoint.fifo p) k + 1 := by
    simp [Path.localCount, Word.rank, signatureDecode, hEv, PointToPoint.port]
  have present : signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) (.receive p m) = true := by
    simp [signature, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
  have localEvent : (PointToPoint.linkPath r p).events.get?
      (r.localCount (PointToPoint.fifo p) k) = some (.receive p m, u (.inr p)) :=
    (r.project_event_iff (PointToPoint.fifo p) (fun s => s (.inr p)) ..).2
      ⟨k, u, hEv, present, rfl, rfl⟩
  have portEvent : (LabeledFIFO.portPath (PointToPoint.port p) (PointToPoint.linkPath r p)).events.get?
      (r.localCount (PointToPoint.fifo p) k) = some ((.receive, m), u (.inr p)) := by
    simp [LabeledFIFO.portPath, localEvent, Option.map, PointToPoint.port]; rfl
  simp [PointToPoint.linkReceived, count, ReliableFIFO.received, portEvent]

omit [DecidableEq Node] [Countable Node] [Countable Port] in
private theorem linkReceived_step_other {p : Port} {k : Nat}
    (hNo : ∀ m u, r.events.get? k ≠ some (.receive p m, u)) :
    (PointToPoint.linkReceived r p (k + 1)).length = (PointToPoint.linkReceived r p k).length := by
  have signatureDecode (a : Action Node Port) :
      signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) a =
        (PointToPoint.port p a).isSome := by
    cases a <;> simp [signature, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
    all_goals split <;> simp_all
  have count : r.localCount (PointToPoint.fifo p) (k + 1) =
      r.localCount (PointToPoint.fifo p) k +
        if (r.events.get? k).any (fun e => (PointToPoint.port p e.1).isSome) then 1 else 0 := by
    simp [Path.localCount, Word.rank, signatureDecode]
  cases hEv : r.events.get? k with
  | none =>
    simp [hEv] at count
    simp [PointToPoint.linkReceived, count]
  | some ap =>
    rcases ap with ⟨act, u⟩
    cases hDec : PointToPoint.port p act with
    | none =>
      simp [hEv, hDec] at count
      simp [PointToPoint.linkReceived, count]
    | some pp =>
      rcases pp with ⟨kind, m⟩
      cases kind with
      | receive =>
        exfalso
        have hEqAct : act = .receive p m := by
          cases act <;> simp [PointToPoint.port] at hDec
          · rcases hDec with ⟨rfl, rfl⟩; rfl
        exact hNo m u (hEqAct ▸ hEv)
      | send =>
        simp [hEv, hDec] at count
        have present : signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) act = true := by
          rw [signatureDecode, hDec]; rfl
        have localEvent : (PointToPoint.linkPath r p).events.get?
            (r.localCount (PointToPoint.fifo p) k) = some (act, u (.inr p)) :=
          (r.project_event_iff (PointToPoint.fifo p) (fun s => s (.inr p)) ..).2
            ⟨k, u, hEv, present, rfl, rfl⟩
        have portEvent : (LabeledFIFO.portPath (PointToPoint.port p) (PointToPoint.linkPath r p)).events.get?
            (r.localCount (PointToPoint.fifo p) k) = some ((.send, m), u (.inr p)) := by
          simp [LabeledFIFO.portPath, localEvent, Option.map, hDec]; rfl
        simp [PointToPoint.linkReceived, count, ReliableFIFO.received, portEvent]
      | pass =>
        simp [hEv, hDec] at count
        have present : signature (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port)) act = true := by
          rw [signatureDecode, hDec]; rfl
        have localEvent : (PointToPoint.linkPath r p).events.get?
            (r.localCount (PointToPoint.fifo p) k) = some (act, u (.inr p)) :=
          (r.project_event_iff (PointToPoint.fifo p) (fun s => s (.inr p)) ..).2
            ⟨k, u, hEv, present, rfl, rfl⟩
        have portEvent : (LabeledFIFO.portPath (PointToPoint.port p) (PointToPoint.linkPath r p)).events.get?
            (r.localCount (PointToPoint.fifo p) k) = some ((.pass, m), u (.inr p)) := by
          simp [LabeledFIFO.portPath, localEvent, Option.map, hDec]; rfl
        simp [PointToPoint.linkReceived, count, ReliableFIFO.received, portEvent]

omit [DecidableEq Node] [Countable Node] [Countable Port] in
private theorem linkReceived_eq_of_no_receive {p : Port} {a b : Nat} (hab : a ≤ b)
    (noRecv : ∀ k, a ≤ k → k < b → ¬ ∃ m t, r.events.get? k = some (.receive p m, t)) :
    (PointToPoint.linkReceived r p b).length = (PointToPoint.linkReceived r p a).length := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [linkReceived_step_other (fun m u hEv => noRecv k hk (Nat.lt_succ_self k) ⟨m, u, hEv⟩)]
    exact ih (fun m hm1 hm2 => noRecv m hm1 (Nat.lt_succ_of_lt hm2))

omit [Countable Node] [Countable Port] in
private theorem wire_prefix_of_no_receive (run : r.IsExecution (network W.toLinks))
    {p : Port} {a b : Nat} (hab : a ≤ b)
    (noRecv : ∀ k, a ≤ k → k < b → ¬ ∃ m t, r.events.get? k = some (.receive p m, t)) :
    ∃ extra, wirePackets (r.stateAt b) p = wirePackets (r.stateAt a) p ++ extra := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k hk ih =>
    obtain ⟨extra, hEq⟩ := ih (fun m hm1 hm2 => noRecv m hm1 (Nat.lt_succ_of_lt hm2))
    cases hEv : r.events.get? k with
    | none =>
      have hS : r.stateAt (k + 1) = r.stateAt k := by simp only [Path.stateAt, hEv]
      exact ⟨extra, by rw [hS, hEq]⟩
    | some ap =>
      rcases ap with ⟨act, t⟩
      have hPost : r.stateAt (k + 1) = t := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
          (r.stateAt k (.inr p)) act (t (.inr p)) := (run.2 k act t hEv).2 (.inr p)
      unfold Participates at hPart; split at hPart
      · exact ⟨extra, by change t (.inr p) = _; rw [hPart]; exact hEq⟩
      · cases act with
        | send q m =>
          by_cases hEqP : q = p
          · subst hEqP
            have hStep : wirePackets t q = wirePackets (r.stateAt k) q ++ [m] := by
              simpa [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
            exact ⟨extra ++ [m], by rw [hStep, hEq, List.append_assoc]⟩
          · exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, hEqP] at hPart
        | receive q m =>
          by_cases hEqP : q = p
          · subst hEqP; exact (noRecv k hk (Nat.lt_succ_self k) ⟨m, t, hEv⟩).elim
          · exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, hEqP] at hPart
        | internal _ _ | invoke _ _ | respond _ _ | stop _ =>
          exfalso; simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] at hPart

private theorem ghs_wire_prefix_delivery_deadline_with_match
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {p : Port} {d : Duration}
    (cap : bound (wireDeliveryTask W.toLinks p) = some d) :
    ∀ pref : List Packet, ∀ n packet tail,
      wirePackets (r.stateAt n) p = pref ++ packet :: tail →
      ∃ j ≥ n, ∃ t, r.events.get? j = some (.receive p packet, t) ∧
        (PointToPoint.linkReceived r p j).length = (PointToPoint.linkReceived r p n).length + pref.length ∧
        time (j + 1) ≤ time n + (pref.length + 1) • d.val := by
  classical
  intro pref
  induction pref with
  | nil =>
    intro n packet tail hHead
    simp only [List.nil_append] at hHead
    obtain ⟨j, nj, t, _, hEv, hDue, _⟩ := ghs_wire_head_delivery_deadline run clock cap hHead
    have hEx : ∃ k, n ≤ k ∧ ∃ m u, r.events.get? k = some (.receive p m, u) := ⟨j, nj, packet, t, hEv⟩
    let j0 := Nat.find hEx
    obtain ⟨nj0, m0, u0, hEv0⟩ := Nat.find_spec hEx
    have hj0Le : j0 ≤ j := Nat.find_min' hEx ⟨nj, packet, t, hEv⟩
    have hNoR : ∀ k, n ≤ k → k < j0 → ¬ ∃ m u, r.events.get? k = some (.receive p m, u) :=
      fun k hk1 hk2 hR => Nat.find_min hEx hk2 ⟨hk1, hR⟩
    obtain ⟨extra, hPref⟩ := wire_prefix_of_no_receive run nj0 hNoR
    rw [hHead] at hPref
    have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
        (r.stateAt j0 (.inr p)) (.receive p m0) (u0 (.inr p)) := (run.2 j0 (.receive p m0) u0 hEv0).2 (.inr p)
    have hStep : wirePackets (r.stateAt j0) p = m0 :: wirePackets u0 p := by
      simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
    rw [hPref] at hStep
    have hEqM : m0 = packet := (List.cons.inj hStep).1.symm
    subst hEqM
    have hHist := linkReceived_eq_of_no_receive nj0 hNoR
    refine ⟨j0, nj0, u0, hEv0, by rw [hHist]; simp, ?_⟩
    exact (clock.mono (Nat.succ_le_succ hj0Le)).trans (by simpa using hDue)
  | cons hd tl ih =>
    intro n packet tail hHead
    simp only [List.cons_append] at hHead
    obtain ⟨j, nj, t, _, hEv, hDue, _⟩ := ghs_wire_head_delivery_deadline run clock cap hHead
    have hEx : ∃ k, n ≤ k ∧ ∃ m u, r.events.get? k = some (.receive p m, u) := ⟨j, nj, hd, t, hEv⟩
    let j0 := Nat.find hEx
    obtain ⟨nj0, m0, u0, hEv0⟩ := Nat.find_spec hEx
    have hj0Le : j0 ≤ j := Nat.find_min' hEx ⟨nj, hd, t, hEv⟩
    have hNoR : ∀ k, n ≤ k → k < j0 → ¬ ∃ m u, r.events.get? k = some (.receive p m, u) :=
      fun k hk1 hk2 hR => Nat.find_min hEx hk2 ⟨hk1, hR⟩
    obtain ⟨extra, hPref⟩ := wire_prefix_of_no_receive run nj0 hNoR
    rw [hHead] at hPref
    have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
        (r.stateAt j0 (.inr p)) (.receive p m0) (u0 (.inr p)) := (run.2 j0 (.receive p m0) u0 hEv0).2 (.inr p)
    have hStep : wirePackets (r.stateAt j0) p = m0 :: wirePackets u0 p := by
      simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
    rw [hPref] at hStep
    have hParts := List.cons.inj hStep
    have hPost0 : r.stateAt (j0 + 1) = u0 := by dsimp only [Path.stateAt]; rw [hEv0]
    have hWireNext : wirePackets (r.stateAt (j0 + 1)) p = tl ++ packet :: (tail ++ extra) := by
      rw [hPost0, ← hParts.2]; simp [List.append_assoc]
    obtain ⟨j2, hj02, t2, hEv2, hHist2, hDue2⟩ := ih (j0 + 1) packet (tail ++ extra) hWireNext
    have hHist0 := linkReceived_eq_of_no_receive nj0 hNoR
    have hHistSucc : (PointToPoint.linkReceived r p (j0 + 1)).length = (PointToPoint.linkReceived r p n).length + 1 := by
      rw [linkReceived_step_receive hEv0, hHist0]
    have hDue0 : time (j0 + 1) ≤ time n + d.val := (clock.mono (Nat.succ_le_succ hj0Le)).trans hDue
    refine ⟨j2, (nj0.trans (Nat.le_succ j0)).trans hj02, t2, hEv2, ?_, ?_⟩
    · rw [hHist2, hHistSucc]; simp; omega
    · calc
        time (j2 + 1) ≤ time (j0 + 1) + (tl.length + 1) • d.val := hDue2
        _ ≤ (time n + d.val) + (tl.length + 1) • d.val := add_le_add hDue0 le_rfl
        _ = time n + ((hd :: tl).length + 1) • d.val := by
          simp only [List.length_cons]; rw [add_assoc, add_comm d.val, ← succ_nsmul]

private theorem ghs_outbox_prefix_send_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {i : Node} {ell : Duration}
    (sendCaps : ∀ p, W.source p = i → bound (sendTask W.toLinks p) = some ell)
    (live : ∀ m, (r.stateAt m (.inl i)).stopped = false) :
    ∀ pref : List (Port × Packet), ∀ n p pkt tail,
      (r.stateAt n (.inl i)).outbox = pref ++ (p, pkt) :: tail →
      ∃ a ≥ n, ∃ t, r.events.get? a = some (.send p pkt, t) ∧
        time (a + 1) ≤ time n + (pref.length + 1) • ell.val := by
  intro pref
  induction pref with
  | nil =>
    intro n p pkt tail hOut
    simp only [List.nil_append] at hOut
    have hSrc : W.source p = i := outbox_packet_at_source run (hOut ▸ List.mem_cons_self ..)
    have hOut' : (r.stateAt n (.inl (W.source p))).outbox = (p, pkt) :: tail := hSrc.symm ▸ hOut
    obtain ⟨a, na, t, hEv, hDue, _⟩ :=
      ghs_outbox_head_send_deadline run clock (sendCaps p hSrc) (fun k _ => hSrc.symm ▸ live k) hOut'
    exact ⟨a, na, t, hEv, by simpa using hDue⟩
  | cons hd tl ih =>
    intro n p pkt tail hOut
    rcases hd with ⟨q, mq⟩
    simp only [List.cons_append] at hOut
    have hSrc : W.source q = i := outbox_packet_at_source run (hOut ▸ List.mem_cons_self ..)
    have hOut' : (r.stateAt n (.inl (W.source q))).outbox = (q, mq) :: (tl ++ (p, pkt) :: tail) :=
      hSrc.symm ▸ hOut
    obtain ⟨a1, na1, t1, hEv1, hDue1, hPost1⟩ :=
      ghs_outbox_head_send_deadline run clock (sendCaps q hSrc) (fun k _ => hSrc.symm ▸ live k) hOut'
    have hPost1' : (r.stateAt (a1 + 1) (.inl i)).outbox = tl ++ (p, pkt) :: tail := hSrc ▸ hPost1
    obtain ⟨a2, ha12, t2, hEv2, hDue2⟩ := ih (a1 + 1) p pkt tail hPost1'
    refine ⟨a2, (na1.trans (Nat.le_succ a1)).trans ha12, t2, hEv2, ?_⟩
    calc
      time (a2 + 1) ≤ time (a1 + 1) + (tl.length + 1) • ell.val := hDue2
      _ ≤ (time n + ell.val) + (tl.length + 1) • ell.val := add_le_add hDue1 le_rfl
      _ = time n + (((q, mq) :: tl).length + 1) • ell.val := by
        simp only [List.length_cons]; rw [add_assoc, add_comm ell.val, ← succ_nsmul]

/-- **Static send-and-deliver deadline** for any member `(p, pkt) ∈ outbox(n, i)`:
physically sent at `a ≥ n` and delivered at `dIdx > a` with exact
`WireOccurrenceMatch r p a dIdx` by `time n + StaticSendDeliverCap N P ell d`. -/
theorem ghs_outbox_member_send_and_deliver_deadline
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {i : Node} {n : Nat} {p : Port} {pkt : Packet}
    (hMem : (p, pkt) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ a ≥ n, ∃ dIdx > a, ∃ t u,
      r.events.get? a = some (.send p pkt, t) ∧
      r.events.get? dIdx = some (.receive p pkt, u) ∧
      WireOccurrenceMatch r p a dIdx ∧
      time (dIdx + 1) ≤ time n + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d := by
  obtain ⟨pref, tail, hSplit⟩ := List.append_of_mem hMem
  have hPrefLe : pref.length + 1 ≤ Fintype.card Port + 1 := by
    have hOutLe := outbox_length_le_card_ports_succ run i n
    rw [hSplit, List.length_append, List.length_cons] at hOutLe; omega
  obtain ⟨a, na, t, hSend, hDueA⟩ :=
    ghs_outbox_prefix_send_deadline run clock (fun q _ => sendCaps q) (fun m => live m i) pref n p pkt tail hSplit
  have hWirePost : wirePackets (r.stateAt (a + 1)) p = wirePackets (r.stateAt a) p ++ pkt :: [] := by
    have hPost : r.stateAt (a + 1) = t := by simp only [Path.stateAt, hSend]
    rw [hPost]
    have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
        (r.stateAt a (.inr p)) (.send p pkt) (t (.inr p)) := (run.2 a (.send p pkt) t hSend).2 (.inr p)
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart
  obtain ⟨dIdx, haD, u, hRecv, hHistD, hDueD⟩ :=
    ghs_wire_prefix_delivery_deadline_with_match run clock (wireCaps p) (wirePackets (r.stateAt a) p) (a + 1) pkt [] hWirePost
  have hMatch : WireOccurrenceMatch r p a dIdx := by
    apply wire_match_of_link_ordinals run
    have hBal := congrArg List.length (PointToPoint.link_queue_balance (endpoints W.toLinks) r p run a)
    rw [List.length_append] at hBal
    have hInSucc : (PointToPoint.linkReceived r p (a + 1)).length = (PointToPoint.linkReceived r p a).length :=
      linkReceived_step_other (fun m u hR => by rw [hSend] at hR; cases hR)
    change (PointToPoint.linkReceived r p a).length + (wirePackets (r.stateAt a) p).length =
      (PointToPoint.linkSent r p a).length at hBal
    omega
  have hWireLe := wire_length_le_global_packet_bound run minimum distinct onePort p a
  refine ⟨a, na, dIdx, Nat.lt_of_succ_le haD, t, u, hSend, hRecv, hMatch, ?_⟩
  unfold StaticSendDeliverCap
  calc
    time (dIdx + 1) ≤ time (a + 1) + ((wirePackets (r.stateAt a) p).length + 1) • d.val := hDueD
    _ ≤ (time n + (pref.length + 1) • ell.val) + (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val :=
      add_le_add hDueA (nsmul_le_nsmul_left zero_le (Nat.add_le_add_right hWireLe 1))
    _ ≤ (time n + (Fintype.card Port + 1) • ell.val) + (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val :=
      add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left zero_le hPrefLe)) le_rfl
    _ = time n + ((Fintype.card Port + 1) • ell.val + (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val) :=
      add_assoc ..

omit [DecidableEq Port] [Countable Node] [Countable Port] in
private theorem inbox_occurrences_append_of_no_handler'
    {i : Node} {a b : Nat} (hab : a ≤ b)
    (noHand : ∀ m, a ≤ m → m < b → ¬ HandlerAt r i m) :
    inboxOccurrences W.toLinks r i a <+: inboxOccurrences W.toLinks r i b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih =>
    have hPre := ih (fun k hk1 hk2 => noHand k hk1 (Nat.lt_succ_of_lt hk2))
    have hNotH : ¬ HandlerAt r i m := noHand m hm (Nat.lt_succ_self m)
    cases hEv : r.events.get? m with
    | none => simpa only [inboxOccurrences, hEv] using hPre
    | some ap =>
      rcases ap with ⟨act, t⟩
      cases act with
      | internal j x =>
        cases x
        by_cases hEq : j = i
        · subst hEq; exact (hNotH ⟨t, hEv⟩).elim
        · simpa only [inboxOccurrences, hEv, ite_eq_right hEq] using hPre
      | receive p msg =>
        by_cases hEq : W.target p = i
        · simp only [inboxOccurrences, hEv, ite_eq_left hEq]
          exact hPre.trans (List.prefix_append _ _)
        · simpa only [inboxOccurrences, hEv, ite_eq_right hEq] using hPre
      | send _ _ | invoke _ _ | respond _ _ | stop _ =>
        simpa only [inboxOccurrences, hEv] using hPre

omit [DecidableEq Port] [Countable Node] [Countable Port] in
private theorem inbox_occurrences_shift_at_handler'
    {i : Node} {j k : Nat} {entry : Nat × Port × Packet}
    (hand : HandlerAt r i j)
    (atPos : (inboxOccurrences W.toLinks r i j)[k + 1]? = some entry) :
    (inboxOccurrences W.toLinks r i (j + 1))[k]? = some entry := by
  obtain ⟨t, hEv⟩ := hand
  have hLt : k + 1 < (inboxOccurrences W.toLinks r i j).length :=
    (List.getElem?_eq_some_iff.mp atPos).1
  cases hOcc : inboxOccurrences W.toLinks r i j with
  | nil => rw [hOcc] at hLt; simp at hLt
  | cons hd tl =>
    rw [hOcc] at atPos hLt
    simp only [List.getElem?_cons_succ] at atPos
    have hKlt : k < tl.length := (List.getElem?_eq_some_iff.mp atPos).1
    simp only [inboxOccurrences, hEv, ite_true, hOcc, List.tail_cons]
    split_ifs
    · rw [List.getElem?_append_left hKlt]; exact atPos
    · exact atPos

/-- **Static inbox-turn deadline** (halt-aware): if `(d, p, m)` is buffered in
`inboxOccurrences W.toLinks r i n` at index `idx`, and `i` is live and stays
awake, then within `StaticInboxTurnCap N P ell ellH` either `i` halts OR
`(d, p, m)` reaches the head of `i`'s inbox and gets a handler turn. -/
theorem ghs_inbox_occurrence_head_turn_deadline
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {i : Node} {n idx : Nat} {dIdx : Nat} {p : Port} {pkt : Packet}
    (awake : ∀ m ≥ n, (r.stateAt m (.inl i)).phase ≠ .asleep)
    (hAt : (inboxOccurrences W.toLinks r i n)[idx]? = some (dIdx, p, pkt)) :
    (∃ h ≥ n, time h ≤ time n + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH ∧
      (r.stateAt h (.inl i)).phase = .halted) ∨
    (∃ j ≥ n, ∃ v tail labels,
      r.events.get? j = some (.internal i (), v) ∧
      (r.stateAt j (.inl i)).inbox = (p, pkt) :: tail ∧
      inboxOccurrences W.toLinks r i j = (dIdx, p, pkt) :: labels ∧
      time (j + 1) ≤ time n + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := by
  classical
  let turnCap : ℝ≥0 := (Fintype.card Port + 1) • ell.val + ellH.val
  have hStep : ∀ k m, n ≤ m →
      (inboxOccurrences W.toLinks r i m)[k]? = some (dIdx, p, pkt) →
      (∃ h ≥ m, time h ≤ time m + (k + 1) • turnCap ∧ (r.stateAt h (.inl i)).phase = .halted) ∨
      (∃ j ≥ m, ∃ v tail labels,
        r.events.get? j = some (.internal i (), v) ∧
        (r.stateAt j (.inl i)).inbox = (p, pkt) :: tail ∧
        inboxOccurrences W.toLinks r i j = (dIdx, p, pkt) :: labels ∧
        time (j + 1) ≤ time m + (k + 1) • turnCap) := by
    intro k
    induction k with
    | zero =>
      intro m nm hAt0
      by_cases hHalt : (r.stateAt m (.inl i)).phase = .halted
      · exact Or.inl ⟨m, le_rfl, le_add_of_nonneg_right zero_le, hHalt⟩
      · have hNonEmpty : (r.stateAt m (.inl i)).inbox ≠ [] := by
          intro hNil
          have hLen := congrArg List.length (inbox_occurrences_erase W.toLinks run i m)
          rw [hNil] at hLen; simp only [List.length_map, List.length_nil] at hLen
          have hLt := (List.getElem?_eq_some_iff.mp hAt0).1; omega
        obtain ⟨j, mj, v, hEv, hDue⟩ :=
          ghs_waiting_handle_deadline run clock (fun q _ => sendCaps q) (handleCaps i)
            (awake m nm) hHalt hNonEmpty rfl (fun t => live t i)
        have hOutLe := outbox_length_le_card_ports_succ run i m
        have hDue' : time (j + 1) ≤ time m + turnCap := by
          calc
            time (j + 1) ≤ time m + (r.stateAt m (.inl i)).outbox.length • ell.val + ellH.val := hDue
            _ ≤ time m + (Fintype.card Port + 1) • ell.val + ellH.val :=
              add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left zero_le hOutLe)) le_rfl
            _ = time m + turnCap := by simp [turnCap, add_assoc]
        have hEx : ∃ h, m ≤ h ∧ HandlerAt r i h := ⟨j, mj, v, hEv⟩
        let j0 := Nat.find hEx
        obtain ⟨mj0, v0, hEv0⟩ := Nat.find_spec hEx
        have hj0Le : j0 ≤ j := Nat.find_min' hEx ⟨mj, v, hEv⟩
        have hNoH : ∀ h, m ≤ h → h < j0 → ¬ HandlerAt r i h :=
          fun h hm1 hm2 hH => Nat.find_min hEx hm2 ⟨hm1, hH⟩
        obtain ⟨extra, hPref⟩ := inbox_occurrences_append_of_no_handler' (W := W) mj0 hNoH
        have hLt0 : 0 < (inboxOccurrences W.toLinks r i m).length :=
          (List.getElem?_eq_some_iff.mp hAt0).1
        have hAtJ0 : (inboxOccurrences W.toLinks r i j0)[0]? = some (dIdx, p, pkt) := by
          rw [← hPref, List.getElem?_append_left hLt0]; exact hAt0
        cases hOcc0 : inboxOccurrences W.toLinks r i j0 with
        | nil => rw [hOcc0] at hAtJ0; simp at hAtJ0
        | cons hd tl =>
          rw [hOcc0] at hAtJ0
          have hEqHd : hd = (dIdx, p, pkt) := Option.some.inj hAtJ0
          subst hEqHd
          have hErase := inbox_occurrences_erase W.toLinks run i j0
          rw [hOcc0] at hErase
          refine Or.inr ⟨j0, mj0, v0, tl.map Prod.snd, tl, hEv0, hErase.symm, hOcc0, ?_⟩
          exact (clock.mono (Nat.succ_le_succ hj0Le)).trans (by simpa using hDue')
    | succ k' ih =>
      intro m nm hAtS
      by_cases hHalt : (r.stateAt m (.inl i)).phase = .halted
      · exact Or.inl ⟨m, le_rfl, le_add_of_nonneg_right zero_le, hHalt⟩
      · have hNonEmpty : (r.stateAt m (.inl i)).inbox ≠ [] := by
          intro hNil
          have hLen := congrArg List.length (inbox_occurrences_erase W.toLinks run i m)
          rw [hNil] at hLen; simp only [List.length_map, List.length_nil] at hLen
          have hLt := (List.getElem?_eq_some_iff.mp hAtS).1; omega
        obtain ⟨j, mj, v, hEv, hDue⟩ :=
          ghs_waiting_handle_deadline run clock (fun q _ => sendCaps q) (handleCaps i)
            (awake m nm) hHalt hNonEmpty rfl (fun t => live t i)
        have hOutLe := outbox_length_le_card_ports_succ run i m
        have hDue' : time (j + 1) ≤ time m + turnCap := by
          calc
            time (j + 1) ≤ time m + (r.stateAt m (.inl i)).outbox.length • ell.val + ellH.val := hDue
            _ ≤ time m + (Fintype.card Port + 1) • ell.val + ellH.val :=
              add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left zero_le hOutLe)) le_rfl
            _ = time m + turnCap := by simp [turnCap, add_assoc]
        have hEx : ∃ h, m ≤ h ∧ HandlerAt r i h := ⟨j, mj, v, hEv⟩
        let j0 := Nat.find hEx
        obtain ⟨mj0, v0, hEv0⟩ := Nat.find_spec hEx
        have hj0Le : j0 ≤ j := Nat.find_min' hEx ⟨mj, v, hEv⟩
        have hNoH : ∀ h, m ≤ h → h < j0 → ¬ HandlerAt r i h :=
          fun h hm1 hm2 hH => Nat.find_min hEx hm2 ⟨hm1, hH⟩
        obtain ⟨extra, hPref⟩ := inbox_occurrences_append_of_no_handler' (W := W) mj0 hNoH
        have hLtS : k' + 1 < (inboxOccurrences W.toLinks r i m).length :=
          (List.getElem?_eq_some_iff.mp hAtS).1
        have hAtJ0 : (inboxOccurrences W.toLinks r i j0)[k' + 1]? = some (dIdx, p, pkt) := by
          rw [← hPref, List.getElem?_append_left hLtS]; exact hAtS
        have hShifted := inbox_occurrences_shift_at_handler' (W := W) ⟨v0, hEv0⟩ hAtJ0
        have hDue0 : time (j0 + 1) ≤ time m + turnCap := (clock.mono (Nat.succ_le_succ hj0Le)).trans hDue'
        rcases ih (j0 + 1) (nm.trans (mj0.trans (Nat.le_succ j0))) hShifted with
          ⟨h, hjh, hTh, hH⟩ | ⟨j2, hj2, v2, tl2, lab2, hEv2, hHd2, hOcc2, hT2⟩
        · refine Or.inl ⟨h, (mj0.trans (Nat.le_succ j0)).trans hjh, ?_, hH⟩
          calc
            time h ≤ time (j0 + 1) + (k' + 1) • turnCap := hTh
            _ ≤ (time m + turnCap) + (k' + 1) • turnCap := add_le_add hDue0 le_rfl
            _ = time m + (k' + 1 + 1) • turnCap := by rw [add_assoc, add_comm turnCap, ← succ_nsmul]
        · refine Or.inr ⟨j2, (mj0.trans (Nat.le_succ j0)).trans hj2, v2, tl2, lab2, hEv2, hHd2, hOcc2, ?_⟩
          calc
            time (j2 + 1) ≤ time (j0 + 1) + (k' + 1) • turnCap := hT2
            _ ≤ (time m + turnCap) + (k' + 1) • turnCap := add_le_add hDue0 le_rfl
            _ = time m + (k' + 1 + 1) • turnCap := by rw [add_assoc, add_comm turnCap, ← succ_nsmul]
  have hIdxLt : idx < GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
    have h1 := (List.getElem?_eq_some_iff.mp hAt).1
    have h2 := congrArg List.length (inbox_occurrences_erase W.toLinks run i n)
    have h3 := inbox_length_le_global_packet_bound run minimum distinct onePort i n
    simp only [List.length_map] at h2; omega
  have hBound : (idx + 1) • turnCap ≤ StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH :=
    nsmul_le_nsmul_left zero_le (by omega)
  rcases hStep idx n le_rfl hAt with ⟨h, nh, hTh, hH⟩ | ⟨j, nj, v, tl, lab, hEv, hHd, hOcc, hTj⟩
  · exact Or.inl ⟨h, nh, hTh.trans (add_le_add le_rfl hBound), hH⟩
  · exact Or.inr ⟨j, nj, v, tl, lab, hEv, hHd, hOcc, hTj.trans (add_le_add le_rfl hBound)⟩

/-- **Combined static single-hop deadline** (halt-aware): any `(p, pkt)` staged
in `outbox(n, i)` either hits a halt at `W.target p` within `StaticHopCap`, OR
is sent at `a ≥ n`, delivered at `dIdx > a` with `WireOccurrenceMatch r p a dIdx`,
and reaches the head of `W.target p`'s inbox at `j > dIdx` with
`time (j + 1) ≤ time n + StaticHopCap N P ell ellH d`. -/
theorem ghs_outbox_member_hop_turn_deadline
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {i : Node} {n : Nat} {p : Port} {pkt : Packet}
    (awakeTgt : ∀ m ≥ n, (r.stateAt m (.inl (W.target p))).phase ≠ .asleep)
    (hMem : (p, pkt) ∈ (r.stateAt n (.inl i)).outbox) :
    (∃ h ≥ n, time h ≤ time n + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      (r.stateAt h (.inl (W.target p))).phase = .halted) ∨
    (∃ a ≥ n, ∃ dIdx > a, ∃ j > dIdx, ∃ t u v tail labels,
      r.events.get? a = some (.send p pkt, t) ∧
      r.events.get? dIdx = some (.receive p pkt, u) ∧
      WireOccurrenceMatch r p a dIdx ∧
      r.events.get? j = some (.internal (W.target p) (), v) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, pkt) :: tail ∧
      inboxOccurrences W.toLinks r (W.target p) j = (dIdx, W.reverse p, pkt) :: labels ∧
      time (j + 1) ≤ time n + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d) := by
  obtain ⟨a, na, dIdx, haD, t, u, hSend, hRecv, hMatch, hDueD⟩ :=
    ghs_outbox_member_send_and_deliver_deadline run clock minimum distinct onePort sendCaps wireCaps live hMem
  have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks run (W.target p) dIdx)
  simp only [List.length_map] at hLenD
  have hAtPos : (inboxOccurrences W.toLinks r (W.target p) (dIdx + 1))[(r.stateAt dIdx (.inl (W.target p))).inbox.length]? =
      some (dIdx, W.reverse p, pkt) := by
    simp only [inboxOccurrences, hRecv, ite_true, ← hLenD]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
      (fun m hm => awakeTgt m (by omega)) hAtPos with
    ⟨h, hdh, hTh, hH⟩ | ⟨j, hdj, v, tl, lab, hEv, hHd, hOcc, hTj⟩
  · refine Or.inl ⟨h, by omega, ?_, hH⟩
    unfold StaticHopCap
    calc
      time h ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTh
      _ ≤ (time n + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
          StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueD le_rfl
      _ = time n + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
          StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
  · refine Or.inr ⟨a, na, dIdx, haD, j, Nat.lt_of_succ_le hdj, t, u, v, tl, lab,
      hSend, hRecv, hMatch, hEv, hHd, hOcc, ?_⟩
    unfold StaticHopCap
    calc
      time (j + 1) ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTj
      _ ≤ (time n + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
          StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueD le_rfl
      _ = time n + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
          StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..

end TimedHopPrimitives


end DistributedAlgorithms.GHS.Protocol

