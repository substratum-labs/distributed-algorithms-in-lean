import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentMaster
import DistributedAlgorithms.IOA.AsyncGHSConnectTagUpperOfQuiet

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `fair_alignment_or_halt_or_obstruction` under global
`ProbeMessageInvariant` (`counts`) and `QuietSettledWaveAt` (`quiet`):
via `sent_connect_level_le_target_or_rejected_staging_of_quiet_settled_wave`
, any completed `(W.reverse e, .connect tag)` whose receiver wake level
is strictly below `tag` forces `status e = .rejected` at an earlier staging
index `q < comp`. This eliminates the high-tag `Connect` arm of Disjunct 5
(and the strict `u.level < tag` subcase of Disjunct 3) into a rejected-port
staging witness `∃ e q, (r.stateAt q (.inl (W.source e))).status e = .rejected`
(with `Connect` sent on `e` after `q`). -/
theorem fair_alignment_or_halt_or_obstruction_v2 [Fintype Node]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    (woken : ∀ x, ∃ wk, (r.stateAt wk (.inl x)).phase ≠ .asleep)
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : ∀ k, InitiatesUseCompletedLinks W r k)
    (upper : ∀ k x, (r.stateAt k (.inl x)).level ≤ completedLevels W r k x)
    (noDrop : ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level)
    (counts : ∀ k, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (quiet : ∀ k, QuietSettledWaveAt r k) :
    (∃ a, ∀ k ≥ a, ∀ x, (r.stateAt k (.inl x)).level = completedLevels W r k x) ∨
    (∃ k x, (r.stateAt k (.inl x)).phase = .halted) ∨
    (∃ e q cSend tag t, q < cSend ∧
      r.events.get? cSend = some (.send e (.connect tag), t) ∧
      (r.stateAt q (.inl (W.source e))).status e = .rejected) ∨
    (∃ core stage L tag after tail,
      1 < L ∧
      CompletedRankOrigin W r core stage L ∧
      r.events.get? stage = some (.internal (W.target core) (), after) ∧
      (r.stateAt stage (.inl (W.target core))).inbox = (W.reverse core, .connect tag) :: tail ∧
      let u := wake (W.incident (W.target core)) W.weight
        {r.stateAt stage (.inl (W.target core)) with inbox := tail}
      ((tag < u.level ∧ u.level < L) ∨ (u.level = tag ∧ u.level + 1 < L))) ∨
    (∃ e L comp t0 sendAt j cSend,
      0 < L ∧
      comp < t0 ∧ cSend < j ∧ j < sendAt ∧ sendAt < t0 ∧
      (r.stateAt cSend (.inl (W.source e))).level = L - 1 ∧
      HasBranch (r.stateAt cSend) (W.source e) e ∧
      (comp < cSend ∨
        (cSend ≤ comp ∧ (r.stateAt comp (.inl (W.source e))).level = L - 1 ∧
          (r.stateAt comp (.inl (W.source e))).status e = .branch ∧
          ∃ tag afterC tailC,
            r.events.get? comp = some (.internal (W.source e) (), afterC) ∧
            (r.stateAt comp (.inl (W.source e))).inbox = (e, .connect tag) :: tailC ∧
            tag < L - 1))) ∨
    (∃ e L comp t0 L' f mode after tail,
      0 < L ∧ L ≤ L' ∧
      JoinCompletedAt W.toLinks r e comp ∧
      (r.stateAt t0 (.inl (W.source e))).level < L ∧
      (r.stateAt (t0 + 1) (.inl (W.source e))).level = L' ∧
      r.events.get? t0 = some (.internal (W.source e) (), after) ∧
      (r.stateAt t0 (.inl (W.source e))).inbox = (e, .initiate L' f mode) :: tail) := by
  have hHighConnectToRej : ∀ {e comp tag tail},
      (r.stateAt comp (.inl (W.target e))).inbox = (W.reverse e, .connect tag) :: tail →
      (wake (W.incident (W.target e)) W.weight
        {r.stateAt comp (.inl (W.target e)) with inbox := tail}).level < tag →
      ∃ q cSend t, q < cSend ∧
        r.events.get? cSend = some (.send e (.connect tag), t) ∧
        (r.stateAt q (.inl (W.source e))).status e = .rejected := by
    intro e comp tag tail headC hLtTag
    obtain ⟨d, hdLt, _, _, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks fair.1 headC
    obtain ⟨cSend, hcLt, tS, hSent, _⟩ := receive_has_wire_occurrence fair.1 hDeliv
    rw [W.reverse_reverse] at hSent
    have hWakeEq : (wake (W.incident (W.target e)) W.weight
        {r.stateAt comp (.inl (W.target e)) with inbox := tail}).level =
        (r.stateAt comp (.inl (W.target e))).level :=
      wake_keeps_level_of_sleep_zero
        (s := {r.stateAt comp (.inl (W.target e)) with inbox := tail})
        (fun asleep => coreless_level_invariant.stateAt fair.1 comp (W.target e)
          (sleeping_core_invariant.stateAt fair.1 comp (W.target e) asleep))
    rcases sent_connect_level_le_target_or_rejected_staging_of_quiet_settled_wave fair.1 hSent
      (Nat.le_of_lt (Nat.lt_trans hcLt hdLt))
      (fun k => noDrop k (W.target e))
      (fun k _ => counts k) (fun k _ => quiet k) with hLe | ⟨q, hqc, hRej⟩
    · omega
    · exact ⟨q, cSend, tS, hqc, hSent, hRej⟩
  rcases fair_alignment_or_halt_or_obstruction fair distinct onePort live woken forest linked upper noDrop with
    hAligned | hHalted |
    ⟨core, stage, L, tag, after, tail, hL1, hOrig, hEv, hHead, hLow | ⟨hLeTag, hUSuccLt⟩⟩ |
    hRev |
    ⟨e, L, comp, t0, L', hPosL, hLL', hJoin, hLt0, hLev1, hInit | ⟨_, tag, _, tailC, _, _, _, _, hHeadC, hWakeLt, _⟩⟩
  · exact Or.inl hAligned
  · exact Or.inr (Or.inl hHalted)
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨core, stage, L, tag, after, tail, hL1, hOrig, hEv, hHead, Or.inl hLow⟩)))
  · rcases lt_or_eq_of_le hLeTag with hStrict | hEq
    · obtain ⟨q, cSend, tS, hqc, hSent, hRej⟩ := hHighConnectToRej hHead hStrict
      exact Or.inr (Or.inr (Or.inl ⟨core, q, cSend, tag, tS, hqc, hSent, hRej⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨core, stage, L, tag, after, tail, hL1, hOrig, hEv, hHead, Or.inr ⟨hEq, hUSuccLt⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRev))))
  · obtain ⟨f, mode, after, tail, hEv, hHead⟩ := hInit
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e, L, comp, t0, L', f, mode, after, tail, hPosL, hLL', hJoin, hLt0, hLev1, hEv, hHead⟩))))
  · obtain ⟨q, cSend, tS, hqc, hSent, hRej⟩ := hHighConnectToRej hHeadC hWakeLt
    exact Or.inr (Or.inr (Or.inl ⟨e, q, cSend, tag, tS, hqc, hSent, hRej⟩))

end DistributedAlgorithms.GHS.Protocol

