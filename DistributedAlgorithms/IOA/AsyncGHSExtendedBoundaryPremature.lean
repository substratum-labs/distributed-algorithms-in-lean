import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryUpper
import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Classifies Component 2 (`completedInitiate`: a premature `Initiate` send at
`a > 0` across an edge not yet in `CompletedJoinGraph W r a`) under
`∀ m < a, ExtendedBoundaryCertificate W r m` and `BranchGraph W (r.stateAt a) ≤ T`,
using `JoinLevelObstruction.drop_of_quiet_settled_wave` to completely
eliminate all `JoinLevelObstruction`-sourced `SettledAbsorption` bailouts:
every Component 2 failure reduces to:
1. an earlier installed-level drop `< a`,
2. the bounded off-core reciprocal completed-rank-rise join (from Component 1),
3. a lower-tag `Connect` handler `< a`,
4. a direct `SettledAbsorption` at `(l, f)` strictly before `a`, or
5. an off-core `SearchingWaveRoot` with completed-rank rise `< a`. -/
theorem extended_boundary_premature_initiate_classified [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {a T p l f mode t}
    (haPos : 0 < a)
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (hEarlier : ∀ m < a, ExtendedBoundaryCertificate W r m)
    (hInTree : BranchGraph W (r.stateAt a) ≤ T)
    (sent : r.events.get? a = some (.send p (.initiate l f mode), t))
    (uncomp : ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) :
    (∃ z < a, ∃ x, (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
    (∃ root h j b, h < j ∧ j < b ∧ b + 1 < a ∧
      JoinCompletedAt W.toLinks r root h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
      (∀ m, h + 1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
        completedLevels W r (h + 1) (W.source root)) ∧
      completedLevels W r (h + 1) (W.source root) < completedLevels W r (j + 1) (W.source root) ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
        let cut := (CompletedJoinGraph W r (j + 1)).deleteEdges {s(W.source root, W.target root)}
        (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
        (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) ∨
    (∃ b < a, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (), u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0, .connect tag) :: tail' ∧
      tag < (r.stateAt b (.inl (W.source q0))).level) ∨
    (∃ root absorbed, absorbed < a ∧ Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ m < a, ∃ root stage, ∃ r0 < stage, stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage l f last ∧
        completedLevels W r (r0 + 1) (W.source root) < completedLevels W r m (W.source root)) := by
  by_cases hUpper : (r.stateAt a (.inl (W.source p))).level ≤ completedLevels W r a (W.source p)
  · have hBnd : ∀ m < a, BoundaryCertificate W r m := fun m hm => (hEarlier m hm).boundary
    have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
    have hStaged : ∀ b < a, ∀ e tag action state,
        r.events.get? b = some (action, state) →
        (e, Packet.connect tag) ∉ (r.stateAt b (.inl (W.source e))).outbox →
        (e, Packet.connect tag) ∈ (state (.inl (W.source e))).outbox →
        ¬ (CompletedJoinGraph W r b).Adj (W.source e) (W.target e) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source e) (W.target e) ∧
          tag = completedLevels W r b (W.source e) :=
      fun b hb e tag action state ev abs que fresh =>
        (hBnd b hb).staging e tag ⟨action, state, ev, abs, que, fresh⟩
    have hPrevious : ∀ j < a, ∀ q, JoinCompletedAt W.toLinks r q j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source q) (W.target q) →
        CompletedJoinCertificate W r j q :=
      completed_join_certificates_of_certified_connect_staging run distinct onePort
        (fun b hb => (hBnd b hb).upper) hForestA
        (fun b hb => (hBnd b hb).completedInitiate) hStaged
    have hSupported : ∀ b < a, ∀ q tag s,
        r.events.get? b = some (.send q (.connect tag), s) →
        ¬ (CompletedJoinGraph W r b).Adj (W.source q) (W.target q) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source q) (W.target q) ∧
          tag = completedLevels W r b (W.source q) :=
      fun b hb q tag s sentQ freshQ =>
        physical_connect_certified_from_earlier_staging run distinct sentQ freshQ
          (fun k kb => hStaged k (kb.trans hb) q)
          (fun k kb => hPrevious k (kb.trans hb))
    rcases first_premature_initiate_reduces_to_physical_exception
        run distinct onePort sent uncomp hForestA hBnd hUpper hSupported hPrevious with
      hDrop | ⟨p', h, a', stage, tag, s, hsa, hah, hha, _, hObs⟩ | hLow | hSettled | hOffCore
    · exact Or.inl hDrop
    · obtain ⟨z, hzh, x, hDec⟩ := hObs.drop_of_quiet_settled_wave
        (fun m hm => (hEarlier m (hm.trans ((hsa.trans hah).trans hha))).quietWave)
      exact Or.inl ⟨z, hzh.trans hha, x, hDec⟩
    · obtain ⟨b, hba, q0, tag, u', tail', evB, headB, hTagLt⟩ := hLow
      have hWakeEq : (wake (W.incident (W.source q0)) W.weight
          {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level =
          (r.stateAt b (.inl (W.source q0))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run b (W.source q0)
            (sleeping_core_invariant.stateAt run b (W.source q0) hAsl))
      rw [hWakeEq] at hTagLt
      exact Or.inr (Or.inr (Or.inl ⟨b, hba, q0, tag, u', tail', evB, headB, hTagLt⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hSettled)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hOffCore)))
  · have hExcess : completedLevels W r a (W.source p) < (r.stateAt a (.inl (W.source p))).level :=
      Nat.lt_of_not_ge hUpper
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt haPos)
    rcases extended_boundary_upper_failure_classified run distinct onePort minimum hEarlier hExcess with
      ⟨z, hzk, x, hDec⟩ | ⟨root, h, j, b, hj, jb, bk, rest⟩
    · exact Or.inl ⟨z, hzk.trans (Nat.lt_succ_self k), x, hDec⟩
    · exact Or.inr (Or.inl ⟨root, h, j, b, hj, jb, Nat.succ_lt_succ bk, rest⟩)


end DistributedAlgorithms.GHS.Protocol

