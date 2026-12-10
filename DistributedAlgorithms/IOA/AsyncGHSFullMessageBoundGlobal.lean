import DistributedAlgorithms.IOA.AsyncGHSGlobalCorollaries
import DistributedAlgorithms.IOA.AsyncGHSForestInitiateFiniteness
import DistributedAlgorithms.IOA.AsyncGHSConnectFair

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem physical_packet_sends_mono {m n : Nat} (hle : m ≤ n) :
    Nat.card (PhysicalPacketSends r m) ≤ Nat.card (PhysicalPacketSends r n) := by
  classical
  let f : PhysicalPacketSends r m → PhysicalPacketSends r n :=
    fun x => ⟨Fin.castLE hle x.1, x.2⟩
  have hInj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (Fin.ext (congrArg (fun x => x.1.1) hab))
  have : Fintype (PhysicalPacketSends r n) := by unfold PhysicalPacketSends; infer_instance
  exact Nat.card_le_card_of_injective f hInj

omit [DecidableEq Port] in
private theorem inbox_occurrences_append_of_no_handler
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

omit [DecidableEq Port] in
private theorem inbox_occurrences_shift_at_handler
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

omit [DecidableEq Port] in
private theorem handler_turn_inbox_occurrences_head
    {i : Node} {first index j : Nat} {entry : Nat × Port × Packet}
    (turn : HandlerTurn r i first index j)
    (atPos : (inboxOccurrences W.toLinks r i first)[index]? = some entry) :
    ∃ labels, inboxOccurrences W.toLinks r i j = entry :: labels := by
  induction turn generalizing entry with
  | @first start j hLe hNoH hHand =>
    have hPre := inbox_occurrences_append_of_no_handler (W := W) hLe hNoH
    obtain ⟨extra, hEq⟩ := hPre
    have hLt : 0 < (inboxOccurrences W.toLinks r i start).length :=
      (List.getElem?_eq_some_iff.mp atPos).1
    have hAt0 : (inboxOccurrences W.toLinks r i j)[0]? = some entry := by
      rw [← hEq, List.getElem?_append_left hLt]; exact atPos
    cases hOcc : inboxOccurrences W.toLinks r i j with
    | nil => rw [hOcc] at hAt0; simp at hAt0
    | cons hd tl =>
      rw [hOcc] at hAt0
      have hEqE : hd = entry := Option.some.inj hAt0
      exact ⟨tl, hEqE ▸ rfl⟩
  | @next start first1 j rank hHead hTail ihHead ihTail =>
    cases hHead with
    | first hLe hNoH hHand =>
      have hPre := inbox_occurrences_append_of_no_handler (W := W) hLe hNoH
      obtain ⟨extra, hEq⟩ := hPre
      have hLt : rank + 1 < (inboxOccurrences W.toLinks r i start).length :=
        (List.getElem?_eq_some_iff.mp atPos).1
      have hAtF : (inboxOccurrences W.toLinks r i first1)[rank + 1]? = some entry := by
        rw [← hEq, List.getElem?_append_left hLt]; exact atPos
      have hShifted := inbox_occurrences_shift_at_handler (W := W) hHand hAtF
      exact ihTail hShifted

private theorem awake_persists_of_execution
    (run : r.IsExecution (network W.toLinks)) {i : Node} {a b : Nat} (hab : a ≤ b)
    (hAw : (r.stateAt a (.inl i)).phase ≠ .asleep) :
    (r.stateAt b (.inl i)).phase ≠ .asleep := by
  induction b, hab using Nat.le_induction with
  | base => exact hAw
  | succ m hm ih =>
    intro hAs
    cases hEv : r.events.get? m with
    | none => exact ih (by simpa [Path.stateAt, hEv] using hAs)
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost] at hAs
      have hPart := (run.2 m act u hEv).2 (.inl i)
      unfold Participates at hPart; split at hPart
      · exact ih (hPart ▸ hAs)
      · cases act with
        | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq] at hAs; exact ih hAs
        | receive _ _ | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAs; exact ih hAs
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAs
          unfold wakeInput wake at hAs
          by_cases hStp : (r.stateAt m (.inl i)).stopped = true
          · simp only [hStp, ↓reduceIte] at hAs; exact ih hAs
          · simp only [hStp] at hAs
            by_cases hAsM : (r.stateAt m (.inl i)).phase = .asleep
            · exact ih hAsM
            · simp only [hAsM, ↓reduceIte] at hAs; exact ih hAs
        | internal y x' =>
          cases x'
          rcases hPart with ⟨hEqY, _, _, hNeI, _, hEqH⟩
          subst y
          obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
          rw [hEqH] at hAs; unfold handle at hAs; rw [hInb] at hAs
          let s0 : State Port := {r.stateAt m (.inl i) with inbox := tl}
          have hWk : (wake (W.incident i) W.weight s0).phase ≠ .asleep := by
            intro hW; unfold wake at hW
            by_cases hAsM : s0.phase = .asleep
            · exact ih hAsM
            · rw [ite_eq_right hAsM] at hW; exact ih hW
          have hRel : ∀ s : State Port, s.phase ≠ .asleep → (relayReport s).phase ≠ .asleep := by
            intro s hs; unfold relayReport; split_ifs
            · cases s.parent with
              | none => exact hs
              | some _ => simp [emit]
            · exact hs
          have hPr : ∀ s : State Port, s.phase ≠ .asleep →
              (probe (W.incident i) W.weight s).phase ≠ .asleep := by
            intro s hs; unfold probe
            cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident i)) with
            | none => exact hRel {s with testing := none} hs
            | some _ => exact hs
          have hFol : ∀ s : State Port, s.phase ≠ .asleep → (followBest s).phase ≠ .asleep := by
            intro s hs; unfold followBest
            cases s.bestHop with
            | none => exact hs
            | some pB => dsimp only; split_ifs <;> exact hs
          cases pkt with
          | initiate _ _ m0 =>
            unfold dispatch receiveInitiate at hAs; dsimp only at hAs
            cases m0 with
            | searching => exact hPr _ (by simp) hAs
            | settled => simp at hAs
          | connect lC =>
            unfold dispatch receiveConnect at hAs; dsimp only at hAs
            by_cases hLtC : lC < (wake (W.incident i) W.weight s0).level
            · rw [ite_eq_left hLtC] at hAs
              cases hC : (wake (W.incident i) W.weight s0).core with
              | none => rw [hC] at hAs; exact hWk hAs
              | some _ =>
                rw [hC] at hAs; dsimp only at hAs
                by_cases hSC : (wake (W.incident i) W.weight s0).phase = .searching
                · rw [ite_eq_left hSC] at hAs; exact hWk hAs
                · rw [ite_eq_right hSC] at hAs; exact hWk hAs
            · rw [ite_eq_right hLtC] at hAs
              by_cases hBasC : (wake (W.incident i) W.weight s0).status q = .basic
              · rw [ite_eq_left hBasC] at hAs; exact hWk hAs
              · rw [ite_eq_right hBasC] at hAs; exact hWk hAs
          | test lT fT =>
            unfold dispatch receiveTest at hAs; dsimp only at hAs
            by_cases hLtT : lT > (wake (W.incident i) W.weight s0).level
            · rw [ite_eq_left hLtT] at hAs; exact hWk hAs
            · rw [ite_eq_right hLtT] at hAs
              by_cases hNeC : fT ≠ (wake (W.incident i) W.weight s0).core
              · rw [ite_eq_left hNeC] at hAs; exact hWk hAs
              · rw [ite_eq_right hNeC] at hAs
                by_cases hEqSlot : (wake (W.incident i) W.weight s0).testing = some q
                · rw [ite_eq_left hEqSlot] at hAs
                  exact hPr _ (by unfold rejectBasic; split_ifs <;> exact hWk) hAs
                · rw [ite_eq_right hEqSlot] at hAs; simp only [emit] at hAs
                  unfold rejectBasic at hAs; split_ifs at hAs <;> exact hWk hAs
          | accept => exact hRel _ (by unfold updateBest; split_ifs <;> exact ih) hAs
          | reject => exact hPr _ (by unfold rejectBasic; split_ifs <;> exact ih) hAs
          | report wR =>
            unfold dispatch receiveReport at hAs; dsimp only at hAs
            by_cases hNP : s0.parent ≠ some q
            · rw [ite_eq_left hNP] at hAs
              exact hRel _ (by unfold updateBest; split_ifs <;> exact ih) hAs
            · rw [ite_eq_right hNP] at hAs
              by_cases hST : s0.phase = .searching
              · rw [ite_eq_left hST] at hAs; exact ih hAs
              · rw [ite_eq_right hST] at hAs
                by_cases hImpR : improves s0.bestWeight wR = true
                · rw [ite_eq_left hImpR] at hAs; exact hFol s0 ih hAs
                · rw [ite_eq_right hImpR] at hAs
                  by_cases hHaltR : wR = none ∧ s0.bestWeight = none
                  · rw [ite_eq_left hHaltR] at hAs; cases hAs
                  · rw [ite_eq_right hHaltR] at hAs; exact ih hAs
          | changeRoot => unfold dispatch at hAs; dsimp only at hAs; exact hFol s0 ih hAs

private theorem awake_of_completed_join_adj
    (run : r.IsExecution (network W.toLinks)) {a : Nat} {u v : Node}
    (hAdj : (CompletedJoinGraph W r a).Adj u v) :
    (r.stateAt a (.inl v)).phase ≠ .asleep := by
  have hJoinAwake : ∀ {e c}, c < a → JoinCompletedAt W.toLinks r e c →
      (r.stateAt a (.inl (W.source e))).phase ≠ .asleep ∧
      (r.stateAt a (.inl (W.target e))).phase ≠ .asleep := by
    intro e c hcLt hJoin
    constructor
    · have hBr := branch_persists run.2 hcLt.le (hJoin.sender_branch run)
      intro hAs
      have hBas := (sleeping_quiet_at run a (W.source e) hAs).2.2 e
      unfold HasBranch at hBr; rw [hBr] at hBas; cases hBas
    · rcases hJoin with ⟨l_c, u_c, tl_c, hEvC, hHdC, _⟩
      have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hAwC1 : (r.stateAt (c + 1) (.inl (W.target e))).phase ≠ .asleep := by
        rw [hPostC, service_head_effect run.2 hEvC hHdC]
        intro hAs
        unfold dispatch receiveConnect at hAs; dsimp only at hAs
        have hWkNe : (wake (W.incident (W.target e)) W.weight
            {r.stateAt c (.inl (W.target e)) with inbox := tl_c}).phase ≠ .asleep := by
          unfold wake; split_ifs
          · cases least W.weight (W.incident (W.target e)) <;> simp [emit, select]
          · assumption
        by_cases hLtC : l_c < (wake (W.incident (W.target e)) W.weight
            {r.stateAt c (.inl (W.target e)) with inbox := tl_c}).level
        · rw [ite_eq_left hLtC] at hAs
          cases hCore : (wake (W.incident (W.target e)) W.weight
              {r.stateAt c (.inl (W.target e)) with inbox := tl_c}).core with
          | none => rw [hCore] at hAs; exact hWkNe hAs
          | some _ =>
            rw [hCore] at hAs; dsimp only at hAs
            by_cases hSC : (wake (W.incident (W.target e)) W.weight
                {r.stateAt c (.inl (W.target e)) with inbox := tl_c}).phase = .searching
            · rw [ite_eq_left hSC] at hAs; exact hWkNe hAs
            · rw [ite_eq_right hSC] at hAs; exact hWkNe hAs
        · rw [ite_eq_right hLtC] at hAs
          by_cases hBasC : (wake (W.incident (W.target e)) W.weight
              {r.stateAt c (.inl (W.target e)) with inbox := tl_c}).status (W.reverse e) = .basic
          · rw [ite_eq_left hBasC] at hAs; exact hWkNe hAs
          · rw [ite_eq_right hBasC] at hAs; exact hWkNe hAs
      exact awake_persists_of_execution run (Nat.succ_le_of_lt hcLt) hAwC1
  rcases hAdj with ⟨e, _, hT, ⟨c, hcLt, hJoin⟩⟩ | ⟨e, hS, _, ⟨c, hcLt, hJoin⟩⟩
  · rw [← hT]; exact (hJoinAwake hcLt hJoin).2
  · rw [← hS]; exact (hJoinAwake hcLt hJoin).1

/-- **Unconditional §15.5.6 `5N log N + 2|E|` physical packet bound** for every
finite prefix `n` of any live non-halted fair asynchronous GHS execution on a
finite graph with distinct edge weights and unique oriented ports.
Discharges `settled` via `initiate_send_indices_bounded_of_branch_forest` +
fair FIFO delivery + `fair_received_initiate_installs` + prefix monotonicity. -/
theorem physical_packets_le_five_n_log_n_of_no_halt_global
    [Fintype Port] [Fintype Node] [Nonempty Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (noHalt : ∀ j i, (r.stateAt j (.inl i)).phase ≠ .halted)
    (n : Nat) :
    Nat.card (PhysicalPacketSends r n) ≤
      5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port := by
  classical
  have hCert := wave_boundary_certificate_global fair.1 minimum distinct onePort
  have hForest : ∀ m, (BranchGraph W (r.stateAt m)).IsAcyclic :=
    fun m => minimum.1.2.2.anti (branch_graph_le_mst_global fair.1 minimum distinct onePort m)
  obtain ⟨bound, hBound⟩ := initiate_send_indices_bounded_of_branch_forest W fair live onePort hForest
  have hEachSettled : ∀ a, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a p l f mode t hSend
    obtain ⟨d, haLtD, u, hRecv, hOrd⟩ :=
      PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks) r p fair hSend
    have hAdjA := (hCert a).ext.boundary.completedInitiate p l f mode t hSend
    have hAwA : (r.stateAt a (.inl (W.target p))).phase ≠ .asleep :=
      awake_of_completed_join_adj fair.1 hAdjA
    have hAwAfter : ∀ h, d < h → (r.stateAt h (.inl (W.target p))).phase ≠ .asleep :=
      fun h hd => awake_persists_of_execution fair.1 (by omega) hAwA
    obtain ⟨k, hdLtK, v, tail, hEvK, hHdK, hTurn, _, _, _⟩ :=
      fair_received_initiate_installs fair hRecv
        (fun h _ => live h (W.target p)) hAwAfter (fun h _ => noHalt h (W.target p))
    have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks fair.1 (W.target p) d)
    simp only [List.length_map] at hLenD
    have hAtPos : (inboxOccurrences W.toLinks r (W.target p) (d + 1))[(r.stateAt d (.inl (W.target p))).inbox.length]? =
        some (d, W.reverse p, .initiate l f mode) := by
      simp only [inboxOccurrences, hRecv, ite_true, ← hLenD]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    obtain ⟨labels, hOccK⟩ := handler_turn_inbox_occurrences_head hTurn hAtPos
    exact ⟨d, k, u, v, tail, labels, haLtD, hdLtK, hRecv, wire_match_of_link_ordinals fair.1 hOrd, hEvK, hHdK, hOccK⟩
  have hBoundEach : ∀ a : Nat, ∃ K : Nat, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < K ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a
    by_cases hEx : ∃ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode), t)
    · obtain ⟨p0, l0, f0, m0, t0, hS0⟩ := hEx
      obtain ⟨d0, k0, u0, v0, tail0, labels0, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hEachSettled a p0 l0 f0 m0 t0 hS0
      refine ⟨k0 + 1, fun p l f mode t hSend => ?_⟩
      have hEq : p0 = p ∧ l0 = l ∧ f0 = f ∧ m0 = mode := by
        rw [hSend] at hS0
        have hAct := (Prod.mk.inj (Option.some.inj hS0)).1
        have hP := (PointToPoint.Action.send.inj hAct).1.symm
        have hPkt := Packet.initiate.inj (PointToPoint.Action.send.inj hAct).2
        exact ⟨hP, hPkt.1.symm, hPkt.2.1.symm, hPkt.2.2.symm⟩
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨d0, k0, u0, v0, tail0, labels0, h1, h2, Nat.lt_succ_self k0, h3, h4, h5, h6, h7⟩
    · exact ⟨0, fun p l f mode t hSend => (hEx ⟨p, l, f, mode, t, hSend⟩).elim⟩
  let kOf (a : Nat) : Nat := (hBoundEach a).choose
  let N : Nat := max n (max bound ((Finset.range bound).sup kOf))
  have hSettledN : ∀ a < N, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < N ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a _ p l f mode t hSend
    have haLtB : a < bound := hBound a ⟨p, l, f, mode, t, hSend⟩
    obtain ⟨d, k, u, v, tail, labels, h1, h2, hkLt, h3, h4, h5, h6, h7⟩ :=
      (hBoundEach a).choose_spec p l f mode t hSend
    have hkLeSup : kOf a ≤ (Finset.range bound).sup kOf :=
      Finset.le_sup (f := kOf) (Finset.mem_range.mpr haLtB)
    exact ⟨d, k, u, v, tail, labels, h1, h2, by dsimp only [N, kOf] at hkLeSup ⊢; omega, h3, h4, h5, h6, h7⟩
  exact (physical_packet_sends_mono (le_max_left n _)).trans
    (physical_packets_le_five_n_log_n_of_settled_global fair.1 minimum distinct onePort hSettledN)


end DistributedAlgorithms.GHS.Protocol

