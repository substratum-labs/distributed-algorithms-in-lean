import DistributedAlgorithms.IOA.AsyncGHSStrictInitiateWaveStep
import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryCounts
import DistributedAlgorithms.IOA.AsyncGHSZeroIncomingRefutation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The 7-component simultaneous safety invariant at event boundary `a`:
the 6-component `ExtendedBoundaryCertificate W r a` plus
`StrictInitiateWave W.toLinks (r.stateAt a)`. -/
structure WaveBoundaryCertificate (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (a : Nat) : Prop where
  ext : ExtendedBoundaryCertificate W r a
  wave : StrictInitiateWave W.toLinks (r.stateAt a)

/-- At initialization (`a = 0`), every inbox, FIFO, and outbox is empty, so
`WaveBoundaryCertificate W r 0` holds unconditionally. -/
theorem wave_boundary_certificate_initial
    (run : r.IsExecution (network W.toLinks)) :
    WaveBoundaryCertificate W r 0 :=
  ⟨extended_boundary_certificate_initial run, strict_initiate_wave_initial run⟩

/-- Earliest-failure classification for the 7-component `WaveBoundaryCertificate`:
under `∀ b < a, WaveBoundaryCertificate W r b`, every installed-level drop
(`z < a`) and every aligned same-level `.searching` reinstallation (`l = l_s`)
is unconditionally eliminated, leaving 7 lossless, genuinely refutable arms:
1. Component 1 (`upper`): `completedLevels W r a i < level(a, i)`.
2. Component 2 (`completedInitiate`): uncompleted `Initiate` send at `a`.
3. Component 3 (`staging`): `FreshConnectStaging` at `a` failing `MinimumFragmentExit` or tag match.
4. Component 4 (`counts`): latest searching epoch `s < k` (`k + 1 = a`) with stale start (`l_s < completedLevels s i`) or mid-search fresh join `j ∈ (s, k)`.
5. Component 5 (`origins`): cut-side replacement parent at `a`.
6. Component 6 (`quietWave`): non-quiet `.settled` `Initiate` service at `a` descending from a positive-incoming `SettledAbsorption` at `stage < a` backed by `WinningParentReportAt` at `k_w ≤ j_c < abs.connectSend`.
7. Component 7 (`wave`): newly staged `InitiateOrigin` at `k` (`k + 1 = a`) violating `StrictInitiatePending`, `StrictlyIncreasingInitiateWire`, or `UniqueIncomingInitiatePort`. -/
theorem first_wave_boundary_failure [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      -- Component 1 (`upper`, lossless)
      ((∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
       -- Component 2 (`completedInitiate`, lossless)
       (∃ p l f mode t,
          r.events.get? a = some (.send p (.initiate l f mode), t) ∧
          ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) ∨
       -- Component 3 (`staging`, lossless)
       (∃ e tag, FreshConnectStaging W r e tag a ∧
          ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
            tag = completedLevels W r a (W.source e))) ∨
       -- Component 4 (`counts`, 2-way searching epoch — drop & `l = l_s` eliminated)
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
          r.events.get? k = some (.internal i (), u) ∧
          (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
          ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
            0 < l_s ∧
            r.events.get? s = some (.internal i (), t_s) ∧
            (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
            NoInstallation r i (s + 1) k ∧
            (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
            (∀ h, s < h → h ≤ k →
              (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching) ∧
            (l_s < completedLevels W r s i ∨
             ∃ j e, s < j ∧ j < k ∧
               JoinCompletedAt W.toLinks r e j ∧
               ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
               completedLevels W r j i = l_s ∧
               l_s < completedLevels W r (j + 1) i ∧
               ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
                (CompletedJoinGraph W r j).Reachable (W.target e) i))) ∨
       -- Component 5 (`origins`, cut-side replacement parent — drop eliminated)
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
          let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
            ∃ q, W.source q = i ∧ q ≠ debit.port ∧
              ∃ replacement : ParentInstallation W.toLinks r a q,
                cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                  epoch.requestSend < replacement.installation)) ∨
       -- Component 6 (`quietWave`, positive-incoming `WinningParentReportAt` arm)
       (∃ i p l f u tail,
          r.events.get? a = some (.internal i (), u) ∧
          (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
          (r.stateAt a (.inl i)).phase = .searching ∧
          ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) ∧
          ∃ root stage, stage < a ∧
            ∃ abs : SettledAbsorption W.toLinks r root stage l f,
              0 < abs.incomingLevel ∧
              ∃ j_c < abs.connectSend,
                (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
                ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
                ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                  (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root)) ∨
       -- Component 7 (`StrictInitiateWave`, newly staged `InitiateOrigin` violation at `k + 1 = a`)
       (∃ k, k + 1 = a ∧ ∃ i t p m tail,
          r.events.get? k = some (.internal i (), t) ∧
          (r.stateAt k (.inl i)).inbox = (p, m) :: tail ∧
          ∃ e l f mode,
            W.source e = i ∧
            InitiateOrigin (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode ∧
            (e, Packet.initiate l f mode) ∈ (r.stateAt a (.inl i)).outbox ∧
            (l ≤ (r.stateAt a (.inl (W.target e))).level ∨
              (∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') ∨
              (∃ e' l' f' m', e' ≠ e ∧ W.target e' = W.target e ∧
                Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt a) e')))) := by
  classical
  have hEx : ∃ k, ¬ WaveBoundaryCertificate W r k := ⟨n, fails⟩
  let a := Nat.find hEx
  have haFail : ¬ WaveBoundaryCertificate W r a := Nat.find_spec hEx
  have haLe : a ≤ n := Nat.find_min' hEx fails
  have hEarlier : ∀ b < a, WaveBoundaryCertificate W r b := by
    intro b hb
    by_contra hnb
    exact Nat.find_min hEx hb hnb
  have haPos : 0 < a := by
    by_contra hZero
    have ha0 : a = 0 := by omega
    rw [ha0] at haFail
    exact haFail (wave_boundary_certificate_initial run)
  have hEarlierExt : ∀ b < a, ExtendedBoundaryCertificate W r b := fun b hb => (hEarlier b hb).ext
  have hEarlierBnd : ∀ b < a, BoundaryCertificate W r b := fun b hb => (hEarlierExt b hb).boundary
  have hEarlierQuiet : ∀ b < a, QuietSettledWaveAt r b := fun b hb => (hEarlierExt b hb).quietWave
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hInTree : BranchGraph W (r.stateAt a) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
      (fun b hb e tag act st ev absent queued fresh =>
        ((hEarlierBnd b hb).staging e tag ⟨act, st, ev, absent, queued, fresh⟩).1)
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti hInTree
  have hForestsBefore : ∀ m < a, (BranchGraph W (r.stateAt m)).IsAcyclic :=
    fun m hm => hForestA.anti (branch_graph_mono W run.2 hm.le)
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  by_cases hExt : ExtendedBoundaryCertificate W r a
  · -- Component 7: `StrictInitiateWave` fails at `a = k + 1`.
    have hWaveFail : ¬ StrictInitiateWave W.toLinks (r.stateAt a) := fun hW => haFail ⟨hExt, hW⟩
    obtain ⟨k, hka⟩ := Nat.exists_eq_add_of_le haPos
    have hka' : k + 1 = a := by omega
    have hkLt : k < a := by omega
    have hWaveK : StrictInitiateWave W.toLinks (r.stateAt k) := (hEarlier k hkLt).wave
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt a = r.stateAt k := by rw [← hka']; simp [Path.stateAt, hEv]
      exact (hWaveFail (hEq ▸ hWaveK)).elim
    | some next =>
      obtain ⟨act, t⟩ := next
      have hStep : (network W.toLinks).step (r.stateAt k) act t := run.2 k act t hEv
      have hPost : r.stateAt a = t := by rw [← hka']; simp only [Path.stateAt, hEv]
      cases act with
      | internal i u =>
        cases u
        have hLocal : localStep W.toLinks i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
          have hP := hStep.2 (.inl i)
          unfold Participates at hP
          split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hNonEmpty : (r.stateAt k (.inl i)).inbox ≠ [] := hLocal.2.2.2.1
        cases hInb : (r.stateAt k (.inl i)).inbox with
        | nil => exact (hNonEmpty hInb).elim
        | cons hd tail =>
          obtain ⟨p, m⟩ := hd
          have hWaveFailSucc : ¬ StrictInitiateWave W.toLinks (r.stateAt (k + 1)) := by
            rwa [hka']
          obtain ⟨e, l, f, mode, hSrc, hOrig, hOut, hViol⟩ :=
            strict_initiate_wave_internal_step run hEv hInb hWaveK hWaveFailSucc
          rw [hka'] at hOut hViol
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, hka', i, t, p, m, tail, hEv, hInb, e, l, f, mode, hSrc, hOrig, hOut, hViol⟩)))))
      | send e m =>
        exact (hWaveFail (hPost ▸ strict_initiate_wave_non_internal_preserved
          (sleeping_core_invariant.stateAt run k) (coreless_level_invariant.stateAt run k)
          hStep (fun _ _ h => by cases h) hWaveK)).elim
      | receive e m =>
        exact (hWaveFail (hPost ▸ strict_initiate_wave_non_internal_preserved
          (sleeping_core_invariant.stateAt run k) (coreless_level_invariant.stateAt run k)
          hStep (fun _ _ h => by cases h) hWaveK)).elim
      | invoke j x =>
        exact (hWaveFail (hPost ▸ strict_initiate_wave_non_internal_preserved
          (sleeping_core_invariant.stateAt run k) (coreless_level_invariant.stateAt run k)
          hStep (fun _ _ h => by cases h) hWaveK)).elim
      | respond j y => exact nomatch y
      | stop j =>
        exact (hWaveFail (hPost ▸ strict_initiate_wave_non_internal_preserved
          (sleeping_core_invariant.stateAt run k) (coreless_level_invariant.stateAt run k)
          hStep (fun _ _ h => by cases h) hWaveK)).elim
  · -- `ExtendedBoundaryCertificate W r a` fails.
    by_cases hBnd : BoundaryCertificate W r a
    · -- Component 6 (`QuietSettledWaveAt r a` fails).
      have hNotQuiet : ¬ QuietSettledWaveAt r a := fun hQ => hExt ⟨hBnd, hQ⟩
      have hExQ : ∃ i p l f u tail,
          r.events.get? a = some (.internal i (), u) ∧
          (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
          ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) := by
        by_contra hNone
        apply hNotQuiet
        intro i p l f u tail ev head
        by_contra hBad
        have hDisj : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue := by
          by_cases ht : (r.stateAt a (.inl i)).testing = none
          · right; exact Nat.pos_of_ne_zero (fun hd => hBad ⟨ht, hd⟩)
          · exact Or.inl ht
        exact hNone ⟨i, p, l, f, u, tail, ev, head, hDisj⟩
      obtain ⟨i, p, l, f, u, tail, evA, headA, hNonQuiet⟩ := hExQ
      have hSearch := (nonquiet_before_first_interruption_is_searching run hEarlierQuiet
        (fun m hm => (hEarlierBnd m hm).counts) hNonQuiet).1
      obtain ⟨root, stage, hStageLt, abs, hPosIn, j_c, hjc, hBest, hNotBr, root_w, k_w, hkw, hWin, hReach⟩ :=
        nonquiet_settled_installation_has_positive_incoming_absorption
          run distinct onePort hEarlierExt hForestA evA headA hNonQuiet
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, p, l, f, u, tail, evA, headA, hSearch, hNonQuiet,
          root, stage, hStageLt, abs, hPosIn, j_c, hjc, hBest, hNotBr, root_w, k_w, hkw, hWin, hReach⟩)))))
    · -- Components 1–5 (`BoundaryCertificate W r a` fails).
      rcases BoundaryCertificate.failure_cases hBnd with
        hUpper | hInit | hStage | hCounts | ⟨i, hDeb, hMiss⟩
      · exact Or.inl hUpper
      · exact Or.inr (Or.inl hInit)
      · exact Or.inr (Or.inr (Or.inl hStage))
      · -- Component 4 (`counts`): eliminate both drop arm and `l = l_s` arm!
        rcases extended_boundary_counts_failure_classified
            run distinct onePort hForestsBefore hEarlierExt hCounts with
          ⟨k, hka, i, hDrop⟩ | hUpper |
          ⟨k, hka, i, p, l, f, u, tail, evK, headK, s, hsk, t_s, p_s, l_s, f_s, tail_s,
            hlsPos, evS, headS, hNoInst, hLevS, hLiveS, hThree⟩
        · exact absurd hDrop (Nat.not_lt.mpr (hNoDrop k (by omega) i))
        · exact Or.inl hUpper
        · rcases hThree with ⟨hEqL, _⟩ | hStale | hMidJoin
          · exfalso
            have hStrict := strict_initiate_wave_strict_install run (hEarlier k (by omega)).wave headK
            have hLevK := hLevS k hsk (le_refl k)
            omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨k, hka, i, p, l, f, u, tail, evK, headK, s, hsk, t_s, p_s, l_s, f_s, tail_s,
                hlsPos, evS, headS, hNoInst, hLevS, hLiveS, Or.inl hStale⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨k, hka, i, p, l, f, u, tail, evK, headK, s, hsk, t_s, p_s, l_s, f_s, tail_s,
                hlsPos, evS, headS, hNoInst, hLevS, hLiveS, Or.inr hMidJoin⟩)))
      · -- Component 5 (`origins`): eliminate drop arm!
        rcases first_uncounted_debit_no_settled_of_quiet_settled_wave
            run distinct onePort hDeb hMiss hEarlierBnd hEarlierQuiet hForestA with
          ⟨h, hha, v, hDrop⟩ | hRep
        · exact absurd hDrop (Nat.not_lt.mpr (hNoDrop h hha v))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hRep⟩))))


end DistributedAlgorithms.GHS.Protocol

