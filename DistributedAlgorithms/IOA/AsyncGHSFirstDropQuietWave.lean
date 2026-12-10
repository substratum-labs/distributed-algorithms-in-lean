import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryUpper
import DistributedAlgorithms.IOA.AsyncGHSJointBoundarySummaryV6

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ m < a, ExtendedBoundaryCertificate W r m` and `BranchGraph`
acyclicity at `a`, any installed-level drop `z < a` directly yields a fitting
`FirstCoreOverlap` at the VERY FIRST overlap from `drop_before_boundary_has_earlier_core_join`
(completely bypassing `overhigh_has_fitting_predecessor_inside_old_source`, because
any over-high tag would produce a `JoinLevelObstruction` whose
`drop_of_quiet_settled_wave` contradicts `noDrop`), classified into either:
1. equal-rank core birth (`CompletedRankOrigin`),
2. searching low-tag `Connect` absorption at `overlap.service < a`, or
3. `SettledAbsorption` at `overlap.service < a`. -/
theorem first_level_drop_direct_fitting_overlap_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a z x}
    (hEarlier : ∀ m < a, ExtendedBoundaryCertificate W r m)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hzLt : z < a)
    (hDrop : (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level) :
    ∃ high low h, h < a ∧
      ∃ overlap : FirstCoreOverlap W r high low h,
        ∃ fitted : CertifiedOverlapConnect W r overlap.port overlap.service,
          CompletedRankOrigin W r overlap.port overlap.service (fitted.tag + 1) ∨
          (∃ tag u tail f,
            r.events.get? overlap.service = some (.internal (W.target overlap.port) (), u) ∧
            (r.stateAt overlap.service (.inl (W.target overlap.port))).inbox =
              (W.reverse overlap.port, .connect tag) :: tail ∧
            (r.stateAt overlap.service (.inl (W.target overlap.port))).phase = .searching ∧
            (r.stateAt overlap.service (.inl (W.target overlap.port))).core = some f ∧
            tag < (r.stateAt overlap.service (.inl (W.target overlap.port))).level) ∨
          (∃ l f, Nonempty (SettledAbsorption W.toLinks r (W.reverse overlap.port) overlap.service l f)) := by
  have hBnd : ∀ m < a, BoundaryCertificate W r m := fun m hm => (hEarlier m hm).boundary
  obtain ⟨first, fk, _, _, hNoDrop, h, hhLeFirst, _, _, _, high, low, _, _, overlap, _, _⟩ :=
    drop_before_boundary_has_earlier_core_join run distinct onePort hzLt hDrop forestA
      (fun m hm => (hBnd m hm).completedInitiate)
  have hFirstLtA : first < a := fk.trans_lt hzLt
  have hBeforeDrop : (BranchGraph W (r.stateAt first)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hFirstLtA.le)
  have hPrior : ∀ m < first, BoundaryCertificate W r m := fun m hm => hBnd m (hm.trans hFirstLtA)
  have hLocalForest : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    hBeforeDrop.anti (branch_graph_mono W run.2 hhLeFirst)
  obtain ⟨join⟩ := overlap.certified_physical_connect run distinct onePort hLocalForest
    (fun m hm => hPrior m (hm.trans_le hhLeFirst))
  have hServLtFirst : overlap.service < first := overlap.before.trans_le hhLeFirst
  have hServLtA : overlap.service < a := hServLtFirst.trans hFirstLtA
  have hFits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level := by
    by_contra hOver
    have hTooHigh : (r.stateAt overlap.service (.inl (W.target overlap.port))).level < join.tag :=
      Nat.lt_of_not_ge hOver
    obtain ⟨stage, hStageLt, _, _, _, _, hObs⟩ :=
      join.tag_exceeds_receiver_level_has_prior_obstruction run distinct onePort
        overlap.completed overlap.fresh
        (forestA.anti (branch_graph_mono W run.2 hServLtA.le))
        (fun k hk => (hBnd k (hk.trans hServLtA)).completedInitiate)
        (fun k hk => (hBnd k (hk.trans_lt hServLtA)).counts) hTooHigh
    have hStageLtServ : stage < overlap.service :=
      hStageLt.trans (join.beforeDelivery.trans join.beforeService)
    obtain ⟨d, hdLtServ, v, hDec⟩ := hObs.drop_of_quiet_settled_wave
      (fun m hm => (hEarlier m (hm.trans (hStageLtServ.trans hServLtA))).quietWave)
    exact (Nat.not_lt_of_ge (hNoDrop d (hdLtServ.trans hServLtFirst) v) hDec).elim
  refine ⟨high, low, h, hhLeFirst.trans_lt hFirstLtA, overlap, join, ?_⟩
  rcases overlap.fitting_service_is_absorption_or_equal_rank_birth run distinct onePort
      hhLeFirst join hFits hBeforeDrop hPrior hNoDrop with
    ⟨hTagLt, _⟩ | hOrigin
  · have hPosLev : 0 < (r.stateAt overlap.service (.inl (W.target overlap.port))).level :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) hTagLt
    have hCoreNe : (r.stateAt overlap.service (.inl (W.target overlap.port))).core ≠ none := by
      intro hNone
      have := coreless_level_invariant.stateAt run overlap.service (W.target overlap.port) hNone
      omega
    obtain ⟨f, hCore⟩ := Option.ne_none_iff_exists'.mp hCoreNe
    by_cases hSearch : (r.stateAt overlap.service (.inl (W.target overlap.port))).phase = .searching
    · exact Or.inr (Or.inl ⟨join.tag, join.serviceState, join.tail, f, join.service, join.head, hSearch, hCore, hTagLt⟩)
    · have hNotAsl : (r.stateAt overlap.service (.inl (W.target overlap.port))).phase ≠ .asleep := by
        intro hAsl
        have := sleeping_core_invariant.stateAt run overlap.service (W.target overlap.port) hAsl
        rw [hCore] at this; cases this
      have hWakeId : wake (W.incident (W.target overlap.port)) W.weight
          {r.stateAt overlap.service (.inl (W.target overlap.port)) with inbox := join.tail} =
          {r.stateAt overlap.service (.inl (W.target overlap.port)) with inbox := join.tail} := by
        simp [wake, hNotAsl]
      have hAbs : SettledAbsorption W.toLinks r (W.reverse overlap.port) overlap.service
          (r.stateAt overlap.service (.inl (W.target overlap.port))).level f := by
        refine ⟨join.tag, join.sendAt, join.sendState, join.serviceState, join.tail,
          join.beforeDelivery.trans join.beforeService,
          by simpa only [W.reverse_reverse] using join.sent,
          by rw [W.target_reverse]; exact (sent_connect_advertises_level run join.sent).symm,
          by rw [W.target_reverse, W.reverse_reverse]; exact sent_connect_has_branch run join.sent,
          by rw [W.source_reverse]; exact join.service,
          by rw [W.source_reverse]; exact join.head,
          hTagLt,
          by rw [W.source_reverse, hWakeId],
          by rw [W.source_reverse, hWakeId]; exact hCore,
          by rw [W.source_reverse, hWakeId]; exact hSearch⟩
      exact Or.inr (Or.inr ⟨(r.stateAt overlap.service (.inl (W.target overlap.port))).level, f, ⟨hAbs⟩⟩)
  · exact Or.inl hOrigin


end DistributedAlgorithms.GHS.Protocol

