import DistributedAlgorithms.IOA.AsyncGHSStrictInitiateWave
import DistributedAlgorithms.IOA.AsyncGHSInitiateOrigin
import DistributedAlgorithms.IOA.AsyncGHSReportMinimum
import DistributedAlgorithms.IOA.AsyncGHSInboxOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private lemma portPayloads_append (e : Port) (a b : List (Port × Packet)) :
    portPayloads e (a ++ b) = portPayloads e a ++ portPayloads e b := by
  simp [portPayloads, List.filterMap_append]

private lemma portPayloads_emit_non_initiate (e p : Port) (s : State Port) (m : Packet)
    (hNon : initiateLevel? m = none) :
    (portPayloads e (emit s p m).outbox).filterMap initiateLevel? =
      (portPayloads e s.outbox).filterMap initiateLevel? := by
  simp only [emit, portPayloads_append, List.filterMap_append]
  have hTail : (portPayloads e [(p, m)]).filterMap initiateLevel? = [] := by
    simp only [portPayloads, List.filterMap_cons, List.filterMap_nil]
    by_cases hpe : p = e <;> simp [hpe, hNon]
  rw [hTail, List.append_nil]

private lemma relayReport_outbox_initiates (e : Port) (s : State Port) :
    (portPayloads e (relayReport s).outbox).filterMap initiateLevel? =
      (portPayloads e s.outbox).filterMap initiateLevel? := by
  unfold relayReport
  split
  · cases hPar : s.parent with
    | none => rfl
    | some p => exact portPayloads_emit_non_initiate e p {s with phase := .settled} _ rfl
  · rfl

private lemma probe_outbox_initiates (ports : List Port) (w : Port → Nat) (e : Port) (s : State Port) :
    (portPayloads e (probe ports w s).outbox).filterMap initiateLevel? =
      (portPayloads e s.outbox).filterMap initiateLevel? := by
  unfold probe
  cases least w (ports.filter fun d => s.status d == .basic) with
  | none => exact relayReport_outbox_initiates e {s with testing := none}
  | some p => exact portPayloads_emit_non_initiate e p {s with testing := some p} _ rfl

private lemma wake_outbox_initiates (ports : List Port) (w : Port → Nat) (e : Port) (s : State Port) :
    (portPayloads e (wake ports w s).outbox).filterMap initiateLevel? =
      (portPayloads e s.outbox).filterMap initiateLevel? := by
  unfold wake
  split
  · cases least w ports with
    | none => rfl
    | some p =>
      exact portPayloads_emit_non_initiate e p
        (select {s with phase := .settled, level := 0, reportsDue := 0} p) _ rfl
  · rfl

private lemma followBest_outbox_initiates (e : Port) (s : State Port) :
    (portPayloads e (followBest s).outbox).filterMap initiateLevel? =
      (portPayloads e s.outbox).filterMap initiateLevel? := by
  unfold followBest
  cases s.bestHop with
  | none => rfl
  | some p =>
    by_cases hSt : s.status p = .branch
    · simp only [hSt, ↓reduceIte]
      exact portPayloads_emit_non_initiate e p s .changeRoot rfl
    · simp only [hSt, ↓reduceIte]
      exact portPayloads_emit_non_initiate e p (select s p) (.connect s.level) rfl

private lemma nodup_map_initiate_filterMap_len (e : Port) (l f : Nat) (mode : Mode) :
    ∀ {xs : List Port}, xs.Nodup →
      ((portPayloads e (xs.map fun d => (d, Packet.initiate l f mode))).filterMap initiateLevel?).length ≤ 1
  | [], _ => by simp [portPayloads]
  | x :: xs, hNodup => by
    rw [List.nodup_cons] at hNodup
    obtain ⟨hNotMem, hRest⟩ := hNodup
    simp only [List.map_cons, portPayloads, List.filterMap_cons]
    by_cases hxe : x = e
    · subst hxe
      have hRestEmpty : portPayloads x (xs.map fun d => (d, Packet.initiate l f mode)) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro m hMem
        rw [mem_portPayloads, List.mem_map] at hMem
        rcases hMem with ⟨d, hd, hEq⟩
        cases hEq
        exact hNotMem hd
      simp only [↓reduceIte]
      change (List.filterMap initiateLevel?
        (Packet.initiate l f mode :: portPayloads x (xs.map fun d => (d, Packet.initiate l f mode)))).length ≤ 1
      rw [hRestEmpty]
      simp [initiateLevel?]
    · simp only [hxe, ↓reduceIte]
      exact nodup_map_initiate_filterMap_len e l f mode hRest

private lemma dispatch_outbox_initiate_len_le_one
    {ports : List Port} (hNodup : ports.Nodup) (w : Port → Nat)
    {s : State Port} (hOutEmpty : s.outbox = []) (p e : Port) (m : Packet) :
    ((portPayloads e (dispatch ports w s p m).outbox).filterMap initiateLevel?).length ≤ 1 := by
  cases m with
  | connect l =>
    simp only [dispatch, receiveConnect]
    have hWakeEmpty : (portPayloads e (wake ports w s).outbox).filterMap initiateLevel? = [] := by
      rw [wake_outbox_initiates, hOutEmpty]; rfl
    split
    · cases (wake ports w s).core with
      | none => simp [select, hWakeEmpty]
      | some f =>
        by_cases hPh : (wake ports w s).phase = .searching
        · simp only [hPh, ↓reduceIte, emit, portPayloads_append, List.filterMap_append, select, hWakeEmpty, List.nil_append]
          simp only [portPayloads, List.filterMap_cons, List.filterMap_nil]
          by_cases hpe : p = e <;> simp [hpe, initiateLevel?]
        · simp only [hPh, ↓reduceIte, emit, portPayloads_append, List.filterMap_append, select, hWakeEmpty, List.nil_append]
          simp only [portPayloads, List.filterMap_cons, List.filterMap_nil]
          by_cases hpe : p = e <;> simp [hpe, initiateLevel?]
    · split
      · simp [defer, hWakeEmpty]
      · simp only [emit, portPayloads_append, List.filterMap_append, hWakeEmpty, List.nil_append]
        simp only [portPayloads, List.filterMap_cons, List.filterMap_nil]
        by_cases hpe : p = e <;> simp [hpe, initiateLevel?]
  | initiate l f mode =>
    simp only [dispatch, receiveInitiate]
    have hCore :
        ((portPayloads e
          (s.outbox ++ (ports.filter fun d => d != p && s.status d == .branch).map
            fun d => (d, Packet.initiate l f mode))).filterMap initiateLevel?).length ≤ 1 := by
      rw [hOutEmpty, List.nil_append]
      exact nodup_map_initiate_filterMap_len e l f mode (hNodup.filter _)
    split
    · rw [probe_outbox_initiates]; exact hCore
    · exact hCore
  | test l f =>
    simp only [dispatch, receiveTest]
    have hWakeEmpty : (portPayloads e (wake ports w s).outbox).filterMap initiateLevel? = [] := by
      rw [wake_outbox_initiates, hOutEmpty]; rfl
    split
    · simp [defer, hWakeEmpty]
    · split
      · rw [portPayloads_emit_non_initiate e p _ _ rfl, hWakeEmpty]; simp
      · split
        · rw [probe_outbox_initiates]
          simp [rejectBasic]
          split <;> simp [hWakeEmpty]
        · rw [portPayloads_emit_non_initiate e p _ _ rfl]
          simp [rejectBasic]
          split <;> simp [hWakeEmpty]
  | accept =>
    simp only [dispatch]
    rw [relayReport_outbox_initiates]
    simp [updateBest]
    split <;> simp [hOutEmpty, portPayloads]
  | reject =>
    simp only [dispatch]
    rw [probe_outbox_initiates]
    simp [rejectBasic]
    split <;> simp [hOutEmpty, portPayloads]
  | report w0 =>
    simp only [dispatch, receiveReport]
    split
    · rw [relayReport_outbox_initiates]
      simp [updateBest]
      split <;> simp [hOutEmpty, portPayloads]
    · split
      · simp [defer, hOutEmpty, portPayloads]
      · split
        · rw [followBest_outbox_initiates]; simp [hOutEmpty, portPayloads]
        · split <;> simp [hOutEmpty, portPayloads]
  | changeRoot =>
    simp only [dispatch]
    rw [followBest_outbox_initiates]; simp [hOutEmpty, portPayloads]

omit [DecidableEq Port] in
private lemma relayReport_inbox_eq (s : State Port) : (relayReport s).inbox = s.inbox := by
  unfold relayReport
  split
  · cases s.parent <;> rfl
  · rfl

private lemma receiveInitiate_inbox_eq (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l f : Nat) (m : Mode) :
    (receiveInitiate ports w s p l f m).inbox = s.inbox := by
  unfold receiveInitiate
  by_cases hm : m = .searching
  · simp only [hm, ↓reduceIte, probe]
    cases least w _ with
    | none => exact relayReport_inbox_eq _
    | some _ => rfl
  · simp only [hm, ↓reduceIte]

private lemma mem_filterMap_initiateLevel? {l : Nat} {xs : List Packet} :
    l ∈ xs.filterMap initiateLevel? ↔ ∃ f mode, Packet.initiate l f mode ∈ xs := by
  constructor
  · intro hMem
    rw [List.mem_filterMap] at hMem
    rcases hMem with ⟨pkt, hPkt, hEq⟩
    cases pkt with
    | initiate l' f mode =>
      simp only [initiateLevel?, Option.some.injEq] at hEq
      subst hEq
      exact ⟨f, mode, hPkt⟩
    | connect _ | test _ _ | accept | reject | report _ | changeRoot =>
      simp [initiateLevel?] at hEq
  · rintro ⟨f, mode, hMem⟩
    rw [List.mem_filterMap]
    exact ⟨.initiate l f mode, hMem, rfl⟩

/-- Any failure of `StrictInitiateWave` on an `.internal i ()` step from a
`StrictInitiateWave`-valid state must be caused by a newly staged `Initiate`
packet in `i`'s outbox (classified by `InitiateOrigin`) that violates one of:
1. `StrictInitiatePending` (`l ≤ target.level`),
2. `StrictlyIncreasingInitiateWire` (an existing pending `Initiate` on `e` has level `≥ l`), or
3. `UniqueIncomingInitiatePort` (another port `e' ≠ e` with the same target has a pending `Initiate` in the post-state). -/
theorem strict_initiate_wave_internal_step
    (run : r.IsExecution (network G)) {k i t p m tail}
    (hEv : r.events.get? k = some (.internal i (), t))
    (head : (r.stateAt k (.inl i)).inbox = (p, m) :: tail)
    (hWave : StrictInitiateWave G (r.stateAt k))
    (hFail : ¬ StrictInitiateWave G (r.stateAt (k + 1))) :
    ∃ e l f mode,
      G.source e = i ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode ∧
      (e, Packet.initiate l f mode) ∈ (r.stateAt (k + 1) (.inl i)).outbox ∧
      (l ≤ (r.stateAt (k + 1) (.inl (G.target e))).level ∨
        (∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn G (r.stateAt k) e ∧ l ≤ l') ∨
        (∃ e' l' f' m', e' ≠ e ∧ G.target e' = G.target e ∧
          Packet.initiate l' f' m' ∈ pendingOn G (r.stateAt (k + 1)) e')) := by
  have hStep : (network G).step (r.stateAt k) (.internal i ()) t := run.2 k (.internal i ()) t hEv
  have hPost : r.stateAt (k + 1) = t := by simp only [Path.stateAt, hEv]
  rw [hPost] at hFail ⊢
  have hLocal : localStep G i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    have hP := hStep.2 (.inl i)
    unfold Participates at hP
    split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP
  have hOutEmpty : (r.stateAt k (.inl i)).outbox = [] := hLocal.2.2.2.2.1
  have hDisp : (t (.inl i) : State Port) =
      dispatch (G.incident i) G.weight {r.stateAt k (.inl i) with inbox := tail} p m :=
    service_head_effect run.2 hEv head
  -- Surviving prefix of `pendingOn G t e`: everything except `i`'s newly populated outbox.
  -- First establish the exact relationship between inbox/level in `t` vs `r.stateAt k`.
  have hOther : ∀ x, x ≠ i → (t (.inl x) : State Port) = r.stateAt k (.inl x) :=
    fun x hne => internal_other_node G hStep hne.symm
  have hWire : ∀ e, wirePackets t e = wirePackets (r.stateAt k) e :=
    fun e => internal_preserves_wire G hStep e
  -- For any `e`, characterize surviving prefix `P e` where `pendingOn G t e = P e ++ newlyStaged e`.
  let prefixOf (e : Port) : List Packet :=
    if G.source e = i then
      portPayloads (G.reverse e) (t (.inl (G.target e))).inbox ++ wirePackets t e
    else
      pendingOn G t e
  have hPendingSplit : ∀ e, pendingOn G t e =
      prefixOf e ++ if G.source e = i then portPayloads e (t (.inl i)).outbox else [] := by
    intro e
    by_cases hSrc : G.source e = i
    · simp only [prefixOf, hSrc, ↓reduceIte, pendingOn]
      rw [hSrc]
    · simp only [prefixOf, hSrc, ↓reduceIte, List.append_nil]
  -- Every `Initiate` in `prefixOf e` was already in `pendingOn G (r.stateAt k) e`,
  -- strictly exceeds `(t (.inl (G.target e))).level`, and `(prefixOf e).filterMap initiateLevel?` is `Pairwise (· < ·)`.
  have hPrefixProps : ∀ e,
      (∀ l f mode, Packet.initiate l f mode ∈ prefixOf e →
        Packet.initiate l f mode ∈ pendingOn G (r.stateAt k) e ∧
        (t (.inl (G.target e))).level < l) ∧
      ((prefixOf e).filterMap initiateLevel?).Pairwise (· < ·) := by
    intro e
    -- First relate `portPayloads (G.reverse e) (t (.inl (G.target e))).inbox` and `(t (.inl (G.target e))).level`.
    by_cases hTgt : G.target e = i
    · -- Target is `i`. Split on whether `m` is `.initiate`.
      by_cases hIsInit : ∃ l0 f0 m0, m = .initiate l0 f0 m0
      · rcases hIsInit with ⟨l0, f0, m0, rfl⟩
        have hInbEq : (t (.inl i)).inbox = tail := by
          rw [hDisp]; exact receiveInitiate_inbox_eq _ _ _ _ _ _ _
        have hLevEq : (t (.inl i)).level = l0 := by
          rw [hDisp]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hpSrc : G.source p = i :=
          (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
        have hpRevTgt : G.target (G.reverse p) = i := (G.target_reverse p).trans hpSrc
        have hpMem : Packet.initiate l0 f0 m0 ∈ pendingOn G (r.stateAt k) (G.reverse p) := by
          unfold pendingOn
          apply List.mem_append_left; apply List.mem_append_left
          rw [hpRevTgt, G.reverse_reverse, head]; simp [portPayloads]
        by_cases he : e = G.reverse p
        · -- `e = G.reverse p`: head of `pendingOn G (r.stateAt k) e` is `.initiate l0 f0 m0`.
          have hRevEq : G.reverse e = p := by rw [he, G.reverse_reverse]
          have hPreEq : pendingOn G (r.stateAt k) e =
              Packet.initiate l0 f0 m0 :: prefixOf e := by
            have hSub : portPayloads (G.reverse e) (r.stateAt k (.inl (G.target e))).inbox =
                Packet.initiate l0 f0 m0 :: portPayloads p tail := by
              rw [hTgt, hRevEq, head]; simp [portPayloads]
            have hTgtInb : portPayloads (G.reverse e) (t (.inl (G.target e))).inbox =
                portPayloads p tail := by
              rw [hTgt, hRevEq, hInbEq]
            by_cases hSrc : G.source e = i
            · have hOutK : portPayloads e (r.stateAt k (.inl (G.source e))).outbox = [] := by
                rw [hSrc, hOutEmpty]; rfl
              simp only [pendingOn, prefixOf, hSrc, ↓reduceIte, hSub, hTgtInb, hWire e, hOutK,
                List.append_nil, List.cons_append]
            · have hOutEq : (t (.inl (G.source e))).outbox = (r.stateAt k (.inl (G.source e))).outbox :=
                congrArg State.outbox (hOther (G.source e) hSrc)
              simp only [pendingOn, prefixOf, hSrc, ↓reduceIte, hSub, hTgtInb, hWire e, hOutEq,
                List.cons_append]
          have hPW : (l0 :: (prefixOf e).filterMap initiateLevel?).Pairwise (· < ·) := by
            have := hWave.increasingWire e
            rwa [hPreEq, List.filterMap_cons, initiateLevel?] at this
          rw [List.pairwise_cons] at hPW
          refine ⟨?_, hPW.2⟩
          intro l f mode hMem
          refine ⟨by rw [hPreEq]; exact List.mem_cons_of_mem _ hMem, ?_⟩
          rw [hTgt, hLevEq]
          exact hPW.1 l (mem_filterMap_initiateLevel?.mpr ⟨f, mode, hMem⟩)
        · -- `e ≠ G.reverse p`: `uniqueIncoming` forces NO `Initiate` in `pendingOn G (r.stateAt k) e`.
          have hNoInitPre : ∀ l f mode, Packet.initiate l f mode ∉ pendingOn G (r.stateAt k) e := by
            intro l f mode hMem
            exact he (hWave.uniqueIncoming e (G.reverse p) l f mode l0 f0 m0 (hTgt.trans hpRevTgt.symm) hMem hpMem)
          have hTgtInbEq : (t (.inl (G.target e))).inbox = tail := by rw [hTgt, hInbEq]
          have hNoInitPref : ∀ l f mode, Packet.initiate l f mode ∉ prefixOf e := by
            intro l f mode hMem
            apply hNoInitPre l f mode
            by_cases hSrc : G.source e = i
            · simp only [prefixOf, hSrc, ↓reduceIte, hTgtInbEq, hWire e, List.mem_append] at hMem
              unfold pendingOn
              rcases hMem with hIn | hW
              · apply List.mem_append_left; apply List.mem_append_left
                rw [hTgt, head]; rw [mem_portPayloads] at hIn ⊢; exact List.mem_cons_of_mem _ hIn
              · apply List.mem_append_left; exact List.mem_append_right _ hW
            · have hOutEq : (t (.inl (G.source e))).outbox = (r.stateAt k (.inl (G.source e))).outbox :=
                congrArg State.outbox (hOther (G.source e) hSrc)
              simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hTgtInbEq, hWire e, hOutEq,
                List.mem_append] at hMem
              unfold pendingOn
              rcases hMem with (hIn | hW) | hO
              · apply List.mem_append_left; apply List.mem_append_left
                rw [hTgt, head]; rw [mem_portPayloads] at hIn ⊢; exact List.mem_cons_of_mem _ hIn
              · apply List.mem_append_left; exact List.mem_append_right _ hW
              · exact List.mem_append_right _ hO
          have hFilterNil : (prefixOf e).filterMap initiateLevel? = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro l hMem
            rcases mem_filterMap_initiateLevel?.mp hMem with ⟨f, mode, hP⟩
            exact hNoInitPref l f mode hP
          refine ⟨fun l f mode hMem => (hNoInitPref l f mode hMem).elim, ?_⟩
          rw [hFilterNil]; exact List.Pairwise.nil
      · -- Non-initiate head: level unchanged, inbox filterMap initiateLevel? unchanged.
        have hmNone : initiateLevel? m = none := by
          cases m with
          | initiate l0 f0 m0 => exact (hIsInit ⟨l0, f0, m0, rfl⟩).elim
          | connect _ | test _ _ | accept | reject | report _ | changeRoot => rfl
        have hLevEq : (t (.inl i)).level = (r.stateAt k (.inl i)).level := by
          have hNon : ∀ p' l' f' m' tail', (.internal i () : Action Node Port) = .internal i () →
              (r.stateAt k (.inl i)).inbox ≠ (p', .initiate l' f' m') :: tail' := by
            intro p' l' f' m' tail' _ hEq
            rw [head] at hEq
            injection hEq with hPair _
            have hMeq : m = .initiate l' f' m' := congrArg Prod.snd hPair
            exact hIsInit ⟨l', f', m', hMeq⟩
          exact (local_noninstall_keeps_metadata hLocal
            (sleeping_core_invariant.stateAt run k i)
            (coreless_level_invariant.stateAt run k i) hNon).2.1
        have hInbShape := dispatch_inbox_shape (G.incident i) G.weight
          {r.stateAt k (.inl i) with inbox := tail} p m
        rw [← hDisp] at hInbShape
        have hInbFilter :
            (portPayloads (G.reverse e) (t (.inl i)).inbox).filterMap initiateLevel? =
              (portPayloads (G.reverse e) (r.stateAt k (.inl i)).inbox).filterMap initiateLevel? := by
          have hHeadNone : (portPayloads (G.reverse e) [(p, m)]).filterMap initiateLevel? = [] := by
            simp only [portPayloads, List.filterMap_cons, List.filterMap_nil]
            by_cases hpe : p = G.reverse e <;> simp [hpe, hmNone]
          have hPreHead : (portPayloads (G.reverse e) (r.stateAt k (.inl i)).inbox).filterMap initiateLevel? =
              (portPayloads (G.reverse e) tail).filterMap initiateLevel? := by
            rw [head]
            change (portPayloads (G.reverse e) ([(p, m)] ++ tail)).filterMap initiateLevel? = _
            rw [portPayloads_append, List.filterMap_append, hHeadNone, List.nil_append]
          rw [hPreHead]
          rcases hInbShape with hEq | hEq
          · rw [hEq]
          · rw [hEq, portPayloads_append, List.filterMap_append, hHeadNone, List.append_nil]
        have hInbMem : ∀ l f mode,
            Packet.initiate l f mode ∈ portPayloads (G.reverse e) (t (.inl i)).inbox ↔
              Packet.initiate l f mode ∈ portPayloads (G.reverse e) (r.stateAt k (.inl i)).inbox := by
          intro l f mode
          have hmNe : m ≠ Packet.initiate l f mode := fun hEq => hIsInit ⟨l, f, mode, hEq⟩
          rw [mem_portPayloads, mem_portPayloads, head]
          rcases hInbShape with hEq | hEq
          · rw [hEq]; simp [hmNe.symm]
          · rw [hEq]; simp [hmNe.symm]
        have hPrefFilter : (prefixOf e).filterMap initiateLevel? =
            (pendingOn G (r.stateAt k) e).filterMap initiateLevel? := by
          have hInbTgt : (portPayloads (G.reverse e) (t (.inl (G.target e))).inbox).filterMap initiateLevel? =
              (portPayloads (G.reverse e) (r.stateAt k (.inl (G.target e))).inbox).filterMap initiateLevel? := by
            rw [hTgt]; exact hInbFilter
          by_cases hSrc : G.source e = i
          · have hOutK : portPayloads e (r.stateAt k (.inl (G.source e))).outbox = [] := by
              rw [hSrc, hOutEmpty]; rfl
            simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hWire e, hOutK,
              List.append_nil, List.filterMap_append, hInbTgt]
          · have hOutEq : (t (.inl (G.source e))).outbox = (r.stateAt k (.inl (G.source e))).outbox :=
              congrArg State.outbox (hOther (G.source e) hSrc)
            simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hWire e, hOutEq,
              List.filterMap_append, hInbTgt]
        have hPrefMem : ∀ l f mode, Packet.initiate l f mode ∈ prefixOf e →
            Packet.initiate l f mode ∈ pendingOn G (r.stateAt k) e := by
          intro l f mode hMem
          by_cases hSrc : G.source e = i
          · simp only [prefixOf, hSrc, ↓reduceIte, hWire e, List.mem_append] at hMem
            unfold pendingOn
            rcases hMem with hIn | hW
            · apply List.mem_append_left; apply List.mem_append_left
              rw [hTgt] at hIn ⊢; exact (hInbMem l f mode).mp hIn
            · apply List.mem_append_left; exact List.mem_append_right _ hW
          · have hOutEq : (t (.inl (G.source e))).outbox = (r.stateAt k (.inl (G.source e))).outbox :=
              congrArg State.outbox (hOther (G.source e) hSrc)
            simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hWire e, hOutEq,
              List.mem_append] at hMem
            unfold pendingOn
            rcases hMem with (hIn | hW) | hO
            · apply List.mem_append_left; apply List.mem_append_left
              rw [hTgt] at hIn ⊢; exact (hInbMem l f mode).mp hIn
            · apply List.mem_append_left; exact List.mem_append_right _ hW
            · exact List.mem_append_right _ hO
        refine ⟨fun l f mode hMem => ?_, by rw [hPrefFilter]; exact hWave.increasingWire e⟩
        have hPreM := hPrefMem l f mode hMem
        refine ⟨hPreM, ?_⟩
        rw [hTgt, hLevEq]
        have hLt := hWave.strictPending e l f mode hPreM
        rwa [hTgt] at hLt
    · -- Target is not `i`: receiver inbox & level unchanged!
      have hTgtEq : (t (.inl (G.target e)) : State Port) = r.stateAt k (.inl (G.target e)) :=
        hOther (G.target e) hTgt
      have hPrefEq : prefixOf e = pendingOn G (r.stateAt k) e := by
        by_cases hSrc : G.source e = i
        · have hOutK : portPayloads e (r.stateAt k (.inl (G.source e))).outbox = [] := by
            rw [hSrc, hOutEmpty]; rfl
          simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hTgtEq, hWire e, hOutK, List.append_nil]
        · have hOutEq : (t (.inl (G.source e))).outbox = (r.stateAt k (.inl (G.source e))).outbox :=
            congrArg State.outbox (hOther (G.source e) hSrc)
          simp only [prefixOf, hSrc, ↓reduceIte, pendingOn, hTgtEq, hWire e, hOutEq]
      refine ⟨fun l f mode hMem => ?_, by rw [hPrefEq]; exact hWave.increasingWire e⟩
      rw [hPrefEq] at hMem
      refine ⟨hMem, ?_⟩
      rw [hTgtEq]
      exact hWave.strictPending e l f mode hMem
  -- Helper: any newly staged `Initiate` in `t (.inl i).outbox` has `InitiateOrigin`.
  have hOriginOf : ∀ e l f mode, (e, Packet.initiate l f mode) ∈ (t (.inl i)).outbox →
      InitiateOrigin (G.incident i) G.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode := by
    intro e l f mode hMem
    rw [hDisp] at hMem
    rcases dispatch_initiate_origin hMem with hOld | hOrig
    · rw [hOutEmpty] at hOld; cases hOld
    · exact hOrig
  -- Proof by contradiction: assume no newly staged `Initiate` violates (1), (2), or (3).
  by_contra hNoBad
  push Not at hNoBad
  apply hFail
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `StrictInitiatePending G t`
    intro e l f mode hMem
    rw [hPendingSplit e, List.mem_append] at hMem
    rcases hMem with hPref | hNew
    · exact ((hPrefixProps e).1 l f mode hPref).2
    · by_cases hSrc : G.source e = i
      · simp only [hSrc, ↓reduceIte, mem_portPayloads] at hNew
        exact (hNoBad e l f mode hSrc (hOriginOf e l f mode hNew) hNew).1
      · simp only [hSrc, ↓reduceIte, List.not_mem_nil] at hNew
  · -- 2. `StrictlyIncreasingInitiateWire G t`
    intro e
    rw [hPendingSplit e, List.filterMap_append]
    by_cases hSrc : G.source e = i
    · simp only [hSrc, ↓reduceIte]
      have hLen : ((portPayloads e (t (.inl i)).outbox).filterMap initiateLevel?).length ≤ 1 := by
        rw [hDisp]
        exact dispatch_outbox_initiate_len_le_one (G.incident_nodup i) G.weight
          (show ({r.stateAt k (.inl i) with inbox := tail} : State Port).outbox = [] from hOutEmpty) p e m
      cases hNewList : (portPayloads e (t (.inl i)).outbox).filterMap initiateLevel? with
      | nil =>
        rw [List.append_nil]
        exact (hPrefixProps e).2
      | cons l rest =>
        cases rest with
        | nil =>
          rw [List.pairwise_append]
          refine ⟨(hPrefixProps e).2, List.pairwise_singleton _ _, ?_⟩
          intro l' hl' x hx
          rw [List.mem_singleton.mp hx]
          have hNewMem : l ∈ (portPayloads e (t (.inl i)).outbox).filterMap initiateLevel? := by
            rw [hNewList]; exact List.mem_cons_self ..
          rcases mem_filterMap_initiateLevel?.mp hNewMem with ⟨f, mode, hOutP⟩
          rw [mem_portPayloads] at hOutP
          rcases mem_filterMap_initiateLevel?.mp hl' with ⟨f', m', hPrefP⟩
          have hPreP := ((hPrefixProps e).1 l' f' m' hPrefP).1
          exact (hNoBad e l f mode hSrc (hOriginOf e l f mode hOutP) hOutP).2.1 l' f' m' hPreP
        | cons l2 rest2 =>
          rw [hNewList] at hLen; simp at hLen
    · simp only [hSrc, ↓reduceIte, List.filterMap_nil, List.append_nil]
      exact (hPrefixProps e).2
  · -- 3. `UniqueIncomingInitiatePort G t`
    intro e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
    by_contra hNe
    have h1' := h1
    have h2' := h2
    rw [hPendingSplit e1, List.mem_append] at h1'
    rw [hPendingSplit e2, List.mem_append] at h2'
    rcases h1' with hPref1 | hNew1
    · rcases h2' with hPref2 | hNew2
      · exact hNe (hWave.uniqueIncoming e1 e2 l1 f1 m1 l2 f2 m2 hTgt
          ((hPrefixProps e1).1 l1 f1 m1 hPref1).1 ((hPrefixProps e2).1 l2 f2 m2 hPref2).1)
      · by_cases hSrc2 : G.source e2 = i
        · simp only [hSrc2, ↓reduceIte, mem_portPayloads] at hNew2
          exact (hNoBad e2 l2 f2 m2 hSrc2 (hOriginOf e2 l2 f2 m2 hNew2) hNew2).2.2
            e1 l1 f1 m1 hNe hTgt h1
        · simp only [hSrc2, ↓reduceIte, List.not_mem_nil] at hNew2
    · by_cases hSrc1 : G.source e1 = i
      · simp only [hSrc1, ↓reduceIte, mem_portPayloads] at hNew1
        exact (hNoBad e1 l1 f1 m1 hSrc1 (hOriginOf e1 l1 f1 m1 hNew1) hNew1).2.2
          e2 l2 f2 m2 (Ne.symm hNe) hTgt.symm h2
      · simp only [hSrc1, ↓reduceIte, List.not_mem_nil] at hNew1


end DistributedAlgorithms.GHS.Protocol

