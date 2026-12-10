import DistributedAlgorithms.IOA.AsyncGHSCorelessQuiet
import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If a coreless process `i` with `Branch` port `w` services an `Initiate` on
port `q` at step `m` under `InitiatesUseCompletedLinks W r m` and `onePort`,
then `q = w`. -/
theorem coreless_first_initiate_uses_wake_port
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {m i w q l f mode u tail}
    (coreless : (r.stateAt m (.inl i)).core = none)
    (wakeBranch : HasBranch (r.stateAt m) i w)
    (hwSrc : W.source w = i)
    (linked : InitiatesUseCompletedLinks W r m)
    (_ev : r.events.get? m = some (.internal i (), u))
    (head : (r.stateAt m (.inl i)).inbox = (q, .initiate l f mode) :: tail) :
    q = w := by
  obtain ⟨d, hdLt, _, _, hLbl, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a, haLt, _, hSent, _⟩ := receive_has_wire_occurrence run hDeliv
  have hqSrc : W.source q = i := by
    obtain ⟨_, _, hTgt⟩ := (inbox_occurrence_label_is_delivery W.toLinks (hLbl ▸ List.mem_cons_self ..)).2
    rw [W.target_reverse] at hTgt
    exact hTgt
  have hAdj : (CompletedJoinGraph W r m).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) :=
    completed_join_graph_mono W (Nat.le_of_lt (Nat.lt_trans haLt hdLt))
      (linked a (Nat.lt_trans haLt hdLt) (W.reverse q) l f mode _ hSent)
  have hAdjI : (CompletedJoinGraph W r m).Adj (W.source w) (W.target q) := by
    rw [W.source_reverse, W.target_reverse, hqSrc, ← hwSrc] at hAdj
    exact hAdj.symm
  have hCoreW : (r.stateAt m (.inl (W.source w))).core = none := by
    rw [hwSrc]; exact coreless
  have hBrW : HasBranch (r.stateAt m) (W.source w) w := by
    rw [hwSrc]; exact wakeBranch
  have hTgtEq : W.target q = W.target w :=
    coreless_completed_neighbor_is_wake_target W run hCoreW hBrW hAdjI
  exact onePort (hqSrc.trans hwSrc.symm) hTgtEq

/-- If process `i` is coreless at `c` with `Branch` port `w` (`W.source w = i`)
and later holds `core ≠ none` at `k ≥ c` under `InitiatesUseCompletedLinks W r k`
and `onePort`, then the earliest step `m ∈ [c, k)` where `i` acquires a core is
an `Initiate` service on `w` itself (with an earlier physical `Initiate` send
on `W.reverse w` at `a < d < m < k`). -/
theorem coreless_nonzero_core_has_first_wake_port_initiate
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {c k i w}
    (hck : c ≤ k)
    (corelessC : (r.stateAt c (.inl i)).core = none)
    (wakeBranchC : HasBranch (r.stateAt c) i w)
    (hwSrc : W.source w = i)
    (hasCoreK : (r.stateAt k (.inl i)).core ≠ none)
    (linked : InitiatesUseCompletedLinks W r k) :
    ∃ m a d l f mode u uS tail,
      c ≤ m ∧ m < k ∧ a < d ∧ d < m ∧
      (r.stateAt m (.inl i)).core = none ∧
      r.events.get? a = some (.send (W.reverse w) (.initiate l f mode), uS) ∧
      r.events.get? m = some (.internal i (), u) ∧
      (r.stateAt m (.inl i)).inbox = (w, .initiate l f mode) :: tail := by
  classical
  let acquired := fun t => c ≤ t ∧ (r.stateAt t (.inl i)).core ≠ none
  have hEx : ∃ t, acquired t := ⟨k, hck, hasCoreK⟩
  let m1 := Nat.find hEx
  have hm1Spec : acquired m1 := Nat.find_spec hEx
  have hm1Le : m1 ≤ k := Nat.find_min' hEx ⟨hck, hasCoreK⟩
  have hm1Gt : c < m1 := by
    by_contra hle
    have hEq : m1 = c := by omega
    have hbad := hm1Spec.2
    rw [hEq] at hbad
    exact hbad corelessC
  let m := m1 - 1
  have hmEq : m + 1 = m1 := by omega
  have hcm : c ≤ m := by omega
  have hmk : m < k := by omega
  have hCoreM : (r.stateAt m (.inl i)).core = none := by
    by_contra hNe
    exact Nat.find_min hEx (by omega : m < m1) ⟨hcm, hNe⟩
  have hCoreM1 : (r.stateAt (m + 1) (.inl i)).core ≠ none := by
    simpa only [hmEq] using hm1Spec.2
  cases hCoreVal : (r.stateAt (m + 1) (.inl i)).core with
  | none => exact (hCoreM1 hCoreVal).elim
  | some f =>
    obtain ⟨m', hm'1, hm'2, u, q, l, mode, tail, evM', headM', _, _, _⟩ :=
      enter_core_has_initiate run (Nat.le_succ m) (by rw [hCoreM]; simp) hCoreVal
    have hmEq' : m' = m := by omega
    subst hmEq'
    have hLinkedM : InitiatesUseCompletedLinks W r m :=
      fun a ham => linked a (Nat.lt_trans ham hmk)
    have hBrM : HasBranch (r.stateAt m) i w :=
      branch_persists run.2 hcm wakeBranchC
    have hqw : q = w :=
      coreless_first_initiate_uses_wake_port run onePort hCoreM hBrM hwSrc hLinkedM evM' headM'
    subst hqw
    obtain ⟨d, hdLt, _, _, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run headM'
    obtain ⟨a, haLt, uS, hSent, _⟩ := receive_has_wire_occurrence run hDeliv
    exact ⟨m, a, d, l, f, mode, u, uS, tail, hcm, hmk, haLt, hdLt, hCoreM, hSent, evM', headM'⟩

/-- For any `SettledAbsorption` with `abs.incomingLevel = 0`, if at some
`k ≥ abs.connectSend` (with `InitiatesUseCompletedLinks W r k` and `onePort`)
the absorbed sender `W.target root` either holds `core ≠ none` or has a second
`Branch` port `e1 ≠ W.reverse root`, then `W.source root` already physically
sent an `Initiate` on `root` at `a < d < m < k` which `W.target root` serviced
on `W.reverse root` at `m ∈ [abs.connectSend, k)` while still coreless. -/
theorem zero_incoming_settled_absorption_target_needs_earlier_root_initiate
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {root stage l f k}
    (abs : SettledAbsorption W.toLinks r root stage l f)
    (zero : abs.incomingLevel = 0)
    (hck : abs.connectSend ≤ k)
    (linked : InitiatesUseCompletedLinks W r k)
    (nonTrivial : (r.stateAt k (.inl (W.target root))).core ≠ none ∨
      ∃ e1 ≠ W.reverse root, HasBranch (r.stateAt k) (W.target root) e1) :
    ∃ m a d l' f' mode' u uS tail,
      abs.connectSend ≤ m ∧ m < k ∧ a < d ∧ d < m ∧
      (r.stateAt m (.inl (W.target root))).core = none ∧
      r.events.get? a = some (.send root (.initiate l' f' mode'), uS) ∧
      r.events.get? m = some (.internal (W.target root) (), u) ∧
      (r.stateAt m (.inl (W.target root))).inbox = (W.reverse root, .initiate l' f' mode') :: tail := by
  obtain ⟨hCoreC, _, _, hUniqC⟩ := settled_absorption_zero_incoming_sender_quiet run abs zero
  have hHasCoreK : (r.stateAt k (.inl (W.target root))).core ≠ none := by
    rcases nonTrivial with hNe | ⟨e1, hne1, hbr1⟩
    · exact hNe
    · intro hCoreK
      have hBrRev : HasBranch (r.stateAt k) (W.target root) (W.reverse root) :=
        branch_persists run.2 hck abs.connectSenderBranch
      have h1 := coreless_branch_is_wake_choice run hCoreK hbr1
      have h2 := coreless_branch_is_wake_choice run hCoreK hBrRev
      exact hne1 (Option.some.inj (h1.symm.trans h2))
  obtain ⟨m, a, d, l', f', mode', u, uS, tail, hcm, hmk, had, hdm, hCoreM, hSent, evM, headM⟩ :=
    coreless_nonzero_core_has_first_wake_port_initiate run onePort hck hCoreC
      abs.connectSenderBranch (W.source_reverse root) hHasCoreK linked
  rw [W.reverse_reverse] at hSent
  exact ⟨m, a, d, l', f', mode', u, uS, tail, hcm, hmk, had, hdm, hCoreM, hSent, evM, headM⟩

end DistributedAlgorithms.GHS.Protocol

