import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryGlobal
import DistributedAlgorithms.IOA.AsyncGHSOneChangeRootReduction
import DistributedAlgorithms.IOA.AsyncGHSFullMessageBound

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Global unconditional trigger invariants (`NoDoubleTriggerAt`,
`ChangeRootFromParentAt`, `FreshWinningPeerReportAt`) at every step `j : Nat`. -/
theorem wave_boundary_trigger_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ j, NoDoubleTriggerAt r j ∧ ChangeRootFromParentAt W r j ∧ FreshWinningPeerReportAt W r j := by
  intro j
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : (BranchGraph W (r.stateAt (j + 1))).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort (j + 1))
  exact wave_boundary_trigger_master run distinct onePort
    (fun b _ => hCert b) hForest j (Nat.lt_succ_self j)

/-- Global unconditional monotonicity of installed levels at every step and node. -/
theorem wave_boundary_no_level_drop_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level := by
  intro k x
  exact strict_initiate_wave_no_level_drop run
    (wave_boundary_certificate_global run minimum distinct onePort k).wave x

/-- Global unconditional strict level increase on every `Initiate` installation. -/
theorem wave_boundary_strict_install_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ k i p l f mode tail u,
      r.events.get? k = some (.internal i (), u) →
      (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail →
      (r.stateAt k (.inl i)).level < (r.stateAt (k + 1) (.inl i)).level := by
  intro k i p l f mode tail u ev hd
  have hLt : (r.stateAt k (.inl i)).level < l :=
    strict_initiate_wave_strict_install run
      (wave_boundary_certificate_global run minimum distinct onePort k).wave hd
  have hEff := service_head_effect run.2 ev hd
  have hStep : (r.stateAt (k + 1) (.inl i)).level = l := by
    have hAt : r.stateAt (k + 1) = u := by simp only [Path.stateAt, ev]
    rw [hAt, hEff]
    cases mode
    · simp only [dispatch, receiveInitiate, probe, relayReport]
      split <;> (try split) <;> (try split_ifs) <;> rfl
    · simp [dispatch, receiveInitiate]
  omega

/-- Global unconditional positivity of `reportsDue` at every `ChildReportDebit`. -/
theorem wave_boundary_positive_reportsDue_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ k i, ChildReportDebit r i k → 0 < (r.stateAt k (.inl i)).reportsDue := by
  intro k i hDeb
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  exact counted_origins_exclude_zero_debit run
    (fun j _ => (hCert j).ext.boundary.counts)
    (fun actor j _ hD => (hCert j).ext.boundary.origins actor hD) hDeb

/-- **Global unconditional `oneChangeRootPerLevel`**: any two `.changeRoot` sends
by the same node occur at strictly increasing installed levels. -/
theorem oneChangeRootPerLevel_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ a b, a < b → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot, t) →
      r.events.get? b = some (.send q .changeRoot, u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level := by
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  rcases oneChangeRootPerLevel_or_same_level_reinstall_or_double_trigger run hNoDrop with
    hOne | ⟨i, L, a, b, p, q, j1, j2, hj1LtA, haLtJ2, hj2LtB, _, _, hConstLev, hArm⟩
  · exact hOne
  · exfalso
    rcases hArm with ⟨inst, r_in, f, mode, u_in, tail_in, hj1LtInst, hInstLtJ2, _, hdInst⟩ |
        ⟨hNoInst, ⟨u1, p1, m1, tl1, ev1, hd1, hTrig1⟩, ⟨u2, p2, m2, tl2, ev2, hd2, hTrig2⟩⟩
    · have hLt : (r.stateAt inst (.inl i)).level < L :=
        strict_initiate_wave_strict_install run
          (wave_boundary_certificate_global run minimum distinct onePort inst).wave hdInst
      have hEq : (r.stateAt inst (.inl i)).level = L :=
        hConstLev inst hj1LtInst.le (hInstLtJ2.le.trans hj2LtB.le)
      omega
    · have hNoDouble := (wave_boundary_trigger_global run minimum distinct onePort j2).1
      exact hNoDouble i j1 u1 p1 m1 tl1 u2 p2 m2 tl2 (by omega) hNoInst ev1 hd1 hTrig1 ev2 hd2 hTrig2

/-- **Global unconditional `ChangeRoot` send bound**: at every step `n : Nat`,
the number of physical `.changeRoot` sends is at most `|V| * (⌊log₂ |V|⌋ + 1)`. -/
theorem changeRoot_sends_le_card_mul_log2_succ_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat) :
    Nat.card (ChangeRootSends r n) ≤
      Fintype.card Node * (Nat.log 2 (Fintype.card Node) + 1) := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort n)
  have hOne := oneChangeRootPerLevel_global run minimum distinct onePort
  exact changeRoot_sends_le_card_mul_log2_succ W run n hForest
    (fun m _ x => (hCert m).ext.boundary.upper x)
    (fun a b hab _ p q t u hSrc evA evB => hOne a b hab p q t u hSrc evA evB)

/-- **Global `5N log N + 2|E|` physical packet bound** for any settled cutoff `n`
(discharging all 7 invariant/safety/trigger hypotheses unconditionally via the preceding GHS lemma). -/
theorem physical_packets_le_five_n_log_n_of_settled_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n : Nat}
    (settled : ∀ a < n, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < n ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels) :
    Nat.card (PhysicalPacketSends r n) ≤
      5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort n)
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
  have hPos := wave_boundary_positive_reportsDue_global run minimum distinct onePort
  have hOne := oneChangeRootPerLevel_global run minimum distinct onePort
  exact physical_packets_le_five_n_log_n W run onePort hForest
    (fun m _ x => (hCert m).ext.boundary.upper x)
    (fun m _ => (hCert m).ext.boundary.counts)
    (fun m _ i hD => hPos m i hD)
    (fun k _ x => hNoDrop k x)
    (fun k _ i p l f mode tail u ev hd => hStrict k i p l f mode tail u ev hd)
    settled
    (fun a b hab _ p q t u hSrc evA evB => hOne a b hab p q t u hSrc evA evB)


end DistributedAlgorithms.GHS.Protocol

