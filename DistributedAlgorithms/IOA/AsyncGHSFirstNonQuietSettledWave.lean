import DistributedAlgorithms.IOA.AsyncGHSSearchingLiveSlotEpoch
import DistributedAlgorithms.IOA.AsyncGHSReportCreditInterruption
import DistributedAlgorithms.IOA.AsyncGHSSettledAbsorptionClassification

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Every `.settled` `Initiate` serviced at step `k` arrives at a quiet process
(`testing = none ∧ reportsDue = 0`). -/
def QuietSettledWaveAt
    (r : Path (Config Node Port) (Action Node Port)) (k : Nat) : Prop :=
  ∀ i p l f u tail,
    r.events.get? k = some (.internal i (), u) →
    (r.stateAt k (.inl i)).inbox = (p, .initiate l f .settled) :: tail →
    (r.stateAt k (.inl i)).testing = none ∧ (r.stateAt k (.inl i)).reportsDue = 0

omit [DecidableEq Port] in
private theorem relayReport_keeps_searching_of_testing_nonempty
    {s : State Port} (hs : s.phase = .searching) (ht : s.testing ≠ none) :
    (relayReport s).phase = .searching := by
  unfold relayReport
  have hnot : ¬ (s.reportsDue = 0 ∧ s.testing = none) := fun h => ht h.2
  rw [ite_eq_right hnot]
  exact hs

omit [DecidableEq Port] in
private theorem probe_keeps_searching_of_post_testing_nonempty
    {ports : List Port} {w : Port → Nat} {s : State Port}
    (hs : s.phase = .searching) (ht : (probe ports w s).testing ≠ none) :
    (probe ports w s).phase = .searching := by
  unfold probe at ht ⊢
  cases hleast : least w (ports.filter (fun e => s.status e == .basic)) with
  | none =>
    simp only [hleast] at ht ⊢
    exact relayReport_keeps_searching_of_testing_nonempty hs (by
      intro hnone
      apply ht
      unfold relayReport
      split
      · split <;> exact hnone
      · exact hnone)
  | some d =>
    simp only [hleast] at ht ⊢
    exact hs

private theorem dispatch_keeps_searching_of_noninitiate_and_testing_nonempty
    {ports : List Port} {w : Port → Nat} {s : State Port} {p : Port} {m : Packet}
    (hs : s.phase = .searching)
    (hNonInit : ∀ l f mode, m ≠ .initiate l f mode)
    (htPost : (dispatch ports w s p m).testing ≠ none) :
    (dispatch ports w s p m).phase = .searching := by
  cases m with
  | connect tag =>
    unfold dispatch receiveConnect
    dsimp only
    have hw : wake ports w s = s := by unfold wake; simp [hs]
    rw [hw]
    split
    · cases s.core with
      | none => exact hs
      | some f => split <;> exact hs
    · split <;> exact hs
  | initiate l f mode =>
    exact (hNonInit l f mode rfl).elim
  | test l f =>
    unfold dispatch receiveTest at htPost ⊢
    dsimp only at htPost ⊢
    have hw : wake ports w s = s := by unfold wake; simp [hs]
    rw [hw] at htPost ⊢
    by_cases hgt : l > s.level
    · rw [ite_eq_left hgt]; exact hs
    · rw [ite_eq_right hgt] at htPost ⊢
      by_cases hne : f ≠ s.core
      · rw [ite_eq_left hne]; exact hs
      · rw [ite_eq_right hne] at htPost ⊢
        by_cases htst : s.testing = some p
        · rw [ite_eq_left htst] at htPost ⊢
          exact probe_keeps_searching_of_post_testing_nonempty (by unfold rejectBasic; split <;> exact hs) htPost
        · rw [ite_eq_right htst]
          unfold rejectBasic; split <;> exact hs
  | accept =>
    unfold dispatch at htPost ⊢
    dsimp only at htPost ⊢
    have hnone : (relayReport (updateBest {s with testing := none} p (some (w p)))).testing = none := by
      unfold relayReport updateBest
      split <;> (try split) <;> (try split) <;> rfl
    exact (htPost hnone).elim
  | reject =>
    unfold dispatch at htPost ⊢
    dsimp only at htPost ⊢
    exact probe_keeps_searching_of_post_testing_nonempty (by unfold rejectBasic; split <;> exact hs) htPost
  | report v =>
    unfold dispatch receiveReport at htPost ⊢
    dsimp only at htPost ⊢
    by_cases hpar : s.parent ≠ some p
    · rw [ite_eq_left hpar] at htPost ⊢
      exact relayReport_keeps_searching_of_testing_nonempty
        (by unfold updateBest; split <;> exact hs)
        (by
          intro hnone
          apply htPost
          unfold relayReport
          split
          · split <;> exact hnone
          · exact hnone)
    · rw [ite_eq_right hpar, ite_eq_left hs]
      exact hs
  | changeRoot =>
    unfold dispatch followBest
    dsimp only
    split
    · exact hs
    · split <;> exact hs

/-- While `i` has `testing ≠ none` across `[lo, hi]` with `NoInstallation r i lo hi`,
if `i` is `.searching` at `lo` then `i` remains `.searching` at `hi`. -/
theorem searching_persists_while_testing_nonempty_without_installation
    (run : r.IsExecution (network W.toLinks)) {i lo hi}
    (hle : lo ≤ hi)
    (hSearchLo : (r.stateAt lo (.inl i)).phase = .searching)
    (hNoInst : NoInstallation r i lo hi)
    (hTest : ∀ h, lo ≤ h → h ≤ hi → (r.stateAt h (.inl i)).testing ≠ none) :
    (r.stateAt hi (.inl i)).phase = .searching := by
  induction hle with
  | refl => exact hSearchLo
  | @step k hlk ih =>
    have hSearchK := ih
      (fun m hm1 hm2 => hNoInst m hm1 (Nat.lt_trans hm2 (Nat.lt_succ_self k)))
      (fun h hh1 hh2 => hTest h hh1 (Nat.le_trans hh2 (Nat.le_succ k)))
    cases ev : r.events.get? k with
    | none => simpa only [Path.stateAt, ev] using hSearchK
    | some st =>
      obtain ⟨act, u⟩ := st
      have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, ev]
      rw [post]
      have part := (run.2 k act u ev).2 (.inl i)
      unfold Participates at part
      split at part
      · rw [part]; exact hSearchK
      · have actual : localStep W.toLinks i (r.stateAt k (.inl i)) act (u (.inl i)) := by
          simpa [endpoints, process, PointToPoint.family, PointToPoint.role, PointToPoint.control] using part
        cases act with
        | invoke j _ =>
          obtain ⟨rfl, hEq⟩ := actual
          rw [hEq]
          unfold wakeInput
          cases (r.stateAt k (.inl j)).stopped
          · simp only [Bool.false_eq_true, ↓reduceIte]
            unfold wake; simp [hSearchK]
          · simp only [↓reduceIte]; exact hSearchK
        | stop j =>
          obtain ⟨rfl, hEq⟩ := actual; rw [hEq]; exact hSearchK
        | send p m =>
          obtain ⟨_, _, _, _, hEq⟩ := actual; rw [hEq]; exact hSearchK
        | receive p m =>
          obtain ⟨_, hEq⟩ := actual; rw [hEq]; exact hSearchK
        | internal j _ =>
          obtain ⟨rfl, _, _, hIn, _, hEq⟩ := actual
          rw [hEq]
          cases hbox : (r.stateAt k (.inl j)).inbox with
          | nil => exact (hIn hbox).elim
          | cons hd tl =>
            obtain ⟨p, m⟩ := hd
            unfold handle
            rw [hbox]
            dsimp only
            have htPost : (dispatch (W.incident j) W.weight {r.stateAt k (.inl j) with inbox := tl} p m).testing ≠ none := by
              have ht := hTest (k + 1) (Nat.le_trans hlk (Nat.le_succ k)) le_rfl
              rw [post, hEq] at ht
              simpa [handle, hbox] using ht
            have hNonInit : ∀ l f mode, m ≠ .initiate l f mode := by
              intro l f mode hm
              subst hm
              exact hNoInst k hlk (Nat.lt_succ_self k) u p l f mode tl ev hbox
            exact dispatch_keeps_searching_of_noninitiate_and_testing_nonempty hSearchK hNonInit htPost
        | respond _ x => exact nomatch x

/-- Before any non-quiet `.settled` `Initiate` installation (`∀ m < k, QuietSettledWaveAt r m`),
under prefix `ProbeMessageInvariant`: every non-quiet process `i` at step `k`
(`testing ≠ none ∨ 0 < reportsDue`) satisfies:
1. `(r.stateAt k (.inl i)).phase = .searching`, and
2. if `(r.stateAt k (.inl i)).testing ≠ none`, then there is a latest searching
   installation `s < k` at `i` with `NoInstallation r i (s + 1) k` and both
   `testing ≠ none` and `phase = .searching` throughout `(s, k]`. -/
theorem nonquiet_before_first_interruption_is_searching
    (run : r.IsExecution (network W.toLinks)) {k i}
    (earlierQuiet : ∀ m < k, QuietSettledWaveAt r m)
    (counts : ∀ m < k, ProbeMessageInvariant W.toLinks (r.stateAt m))
    (nonQuiet : (r.stateAt k (.inl i)).testing ≠ none ∨ 0 < (r.stateAt k (.inl i)).reportsDue) :
    (r.stateAt k (.inl i)).phase = .searching ∧
    ((r.stateAt k (.inl i)).testing ≠ none →
      ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
        r.events.get? s = some (.internal i (), t_s) ∧
        (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
        NoInstallation r i (s + 1) k ∧
        ∀ h, s < h → h ≤ k →
          (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching) := by
  have hLiveEpoch : (r.stateAt k (.inl i)).testing ≠ none →
      ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
        r.events.get? s = some (.internal i (), t_s) ∧
        (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
        NoInstallation r i (s + 1) k ∧
        ∀ h, s < h → h ≤ k →
          (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching := by
    intro hLive
    obtain ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hLatest, hNonempty⟩ :=
      live_slot_has_latest_searching_epoch run hLive counts
    have hNoInst : NoInstallation r i (s + 1) k := by
      intro m hlo hhi u_m p_m l_m f_m mode_m tail_m evM headM
      cases mode_m with
      | searching =>
        exact hLatest m (by omega) hhi ⟨u_m, p_m, l_m, f_m, tail_m, evM, headM⟩
      | settled =>
        have hQuietM := earlierQuiet m hhi i p_m l_m f_m u_m tail_m evM headM
        exact hNonempty m (by omega) (Nat.le_of_lt hhi) hQuietM.1
    have hSearchPostS : (r.stateAt (s + 1) (.inl i)).phase = .searching := by
      have postS : r.stateAt (s + 1) = t_s := by simp only [Path.stateAt, evS]
      have htPost : (r.stateAt (s + 1) (.inl i)).testing ≠ none :=
        hNonempty (s + 1) (Nat.lt_succ_self s) (Nat.succ_le_of_lt hsk)
      rw [postS, service_head_effect run.2 evS headS] at htPost ⊢
      unfold dispatch receiveInitiate at htPost ⊢
      dsimp only at htPost ⊢
      exact probe_keeps_searching_of_post_testing_nonempty rfl htPost
    refine ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, fun h hsh hhk => ?_⟩
    refine ⟨hNonempty h hsh hhk, ?_⟩
    exact searching_persists_while_testing_nonempty_without_installation run
      (Nat.succ_le_of_lt hsh) hSearchPostS
      (fun m hm1 hm2 => hNoInst m hm1 (Nat.lt_of_lt_of_le hm2 hhk))
      (fun m hm1 hm2 => hNonempty m (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hm1) (Nat.le_trans hm2 hhk))
  refine ⟨?_, hLiveEpoch⟩
  rcases nonQuiet with hLive | hDue
  · obtain ⟨s, hsk, _, _, _, _, _, _, _, _, hInt⟩ := hLiveEpoch hLive
    exact (hInt k hsk le_rfl).2
  · by_contra hNotSearch
    obtain ⟨j, hjk, p_j, l_j, f_j, t_j, tail_j, evJ, headJ, _, hDueJ, _⟩ :=
      nonsearching_positive_counter_traces_to_settled_interruption run hNotSearch hDue
    have hQuietJ := earlierQuiet j hjk i p_j l_j f_j t_j tail_j evJ headJ
    omega

end DistributedAlgorithms.GHS.Protocol

