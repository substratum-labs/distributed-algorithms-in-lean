import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentCompletedEdge
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `fair_completed_reverse_join_below_level_forces_parent_edge`
 using `sent_initiate_handler_cases_with_branch`: since `W.target e`
stays strictly below `L` forever, the level-raising `Initiate` that
`W.source e` services on port `e` at `t0` cannot be a relay or absorption from
`W.target e` (both preserve sender level `< L`). It MUST be a core-birth
announcement staged at `j < sendAt < t0` on `W.target e`, forcing exact level
`L' = L`, `f = W.weight e`, `mode = .searching`, exact pre-announcement level
`L - 1` at `W.target e`, and an earlier physical `(e, .connect (L - 1))` send
by `W.source e` at `cSend < j` with `HasBranch`. -/
theorem fair_completed_reverse_join_below_level_forces_exact_core_announcement
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e L comp}
    (posL : 0 < L)
    (liveSrc : ∀ m, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m, (r.stateAt m (.inl (W.target e))).phase ≠ .halted)
    (noDropSrc : ∀ k, (r.stateAt k (.inl (W.source e))).level ≤
      (r.stateAt (k + 1) (.inl (W.source e))).level)
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : ∀ k, InitiatesUseCompletedLinks W r k)
    (reachesL : ∃ t, L ≤ (r.stateAt t (.inl (W.source e))).level)
    (belowForever : ∀ k, (r.stateAt k (.inl (W.target e))).level < L)
    (joined : JoinCompletedAt W.toLinks r (W.reverse e) comp) :
    ∃ t0 sendAt j cSend after u cAfter,
      comp < t0 ∧ cSend < j ∧ j < sendAt ∧ sendAt < t0 ∧
      (r.stateAt (t0 + 1) (.inl (W.source e))).level = L ∧
      (r.stateAt sendAt (.inl (W.target e))).level + 1 = L ∧
      r.events.get? cSend = some (.send e (.connect (L - 1)), cAfter) ∧
      (r.stateAt cSend (.inl (W.source e))).level = L - 1 ∧
      HasBranch (r.stateAt cSend) (W.source e) e ∧
      r.events.get? j = some (.internal (W.target e) (), u) ∧
      r.events.get? sendAt = some (.send (W.reverse e) (.initiate L (W.weight e) .searching), after) := by
  obtain ⟨t0, L', f, mode, after0, tail0, compLt, LLeL', ltBefore, levSucc, ev0, head0⟩ :=
    fair_completed_reverse_join_below_level_forces_parent_edge fair distinct onePort posL
      liveSrc liveTgt wokenTgt notHaltedTgt noDropSrc forest linked reachesL belowForever joined
  obtain ⟨d, dLtT0, _, _, _, recEv⟩ := inbox_head_occurrence_has_delivery W.toLinks fair.1 head0
  obtain ⟨sendAt, sendLtD, afterS, sentEv, _⟩ := receive_has_wire_occurrence fair.1 recEv
  have sendLtT0 : sendAt < t0 := sendLtD.trans dLtT0
  obtain ⟨j, jLtSend, u, evJ, hwin, casesInit⟩ := sent_initiate_handler_cases_with_branch fair.1 sentEv
  have hsrc : W.toLinks.source (W.reverse e) = W.target e := W.source_reverse e
  rw [hsrc] at evJ hwin casesInit
  have levAtSendLt : (r.stateAt sendAt (.inl (W.target e))).level < L := belowForever sendAt
  rcases casesInit with ⟨lEq, _, _⟩ | ⟨kTag, tailJ, headJ, _, ⟨_, lEq⟩ | ⟨ready, lEq, fEq, modeEq⟩⟩
  · omega
  · omega
  · have memJ : (W.reverse e, .connect kTag) ∈ (r.stateAt j (.inl (W.target e))).inbox := by
      rw [headJ]; exact List.mem_cons_self ..
    obtain ⟨_, cSend, cLtJ, cAfter, cEv, cLev, cBr⟩ := inbox_connect_has_level_witness fair.1 memJ
    rw [W.reverse_reverse] at cEv cBr
    rw [W.target_reverse] at cLev cBr
    have cLtT0 : cSend < t0 := (cLtJ.trans jLtSend).trans sendLtT0
    have levMono : ∀ {a b}, a ≤ b →
        (r.stateAt a (.inl (W.source e))).level ≤ (r.stateAt b (.inl (W.source e))).level := by
      intro a b ab
      induction b, ab using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => exact ih.trans (noDropSrc m)
    have cLevLtL : (r.stateAt cSend (.inl (W.source e))).level < L :=
      (levMono cLtT0.le).trans_lt ltBefore
    have wakeLevEq :
        (wake (W.incident (W.target e)) W.weight
          {r.stateAt j (.inl (W.target e)) with inbox := tailJ}).level =
        (r.stateAt j (.inl (W.target e))).level :=
      wake_keeps_level_of_sleep_zero (s := {r.stateAt j (.inl (W.target e)) with inbox := tailJ})
        (fun asleep => coreless_level_invariant.stateAt fair.1 j (W.target e)
          (sleeping_core_invariant.stateAt fair.1 j (W.target e) asleep))
    have levJLtL : (r.stateAt j (.inl (W.target e))).level < L := belowForever j
    have L'Eq : L' = L := by omega
    have wakeLeK : (r.stateAt j (.inl (W.target e))).level ≤ kTag := by
      rw [← wakeLevEq]; exact ready
    -- Also pin kTag = L - 1 from cLev, wakeLeK, and lEq:
    -- Wait: we know L' = level(sendAt) + 1 and level(sendAt) < L ≤ L', so level(sendAt) = L - 1!
    -- For kTag: we need level(j) = level(sendAt), which follows from `sent_initiate_handler_cases_with_branch`
    -- (wait: `lEq` is `L' = level(sendAt) + 1`, and `ready` is `level(j) ≤ kTag`).
    -- Let's check if we even need `kTag = L - 1` or if `kTag < L` is enough; wait: `cLev : level(cSend) = kTag < L`!
    -- Wait: let's check if `level(j) = level(sendAt)`: between `j+1` and `sendAt`, `(W.reverse e, .initiate ...)` stays in outbox,
    -- so `nonempty_outbox_window_preserves_level` gives `level(sendAt) = level(j + 1) = level(j)`!
    have levSendEqJ : (r.stateAt sendAt (.inl (W.target e))).level =
        (r.stateAt j (.inl (W.target e))).level := by
      -- Already proved inside `sent_initiate_handler_cases_with_branch`? We can prove directly in 3 lines!
      have levJ1 : (r.stateAt (j + 1) (.inl (W.target e))).level =
          (r.stateAt j (.inl (W.target e))).level := by
        have postJ : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
        rw [postJ, service_head_effect fair.1.2 evJ headJ]
        unfold dispatch receiveConnect
        dsimp only
        rw [ite_eq_right (Nat.not_lt_of_ge ready)]
        split <;> simp [emit, defer, wakeLevEq]
      have win : ∀ m, j + 1 ≤ m → m < sendAt →
          (r.stateAt m (.inl (W.target e))).outbox ≠ [] := fun m h1 h2 emp => by
        have hmem := hwin m (Nat.lt_of_succ_le h1) h2.le
        rw [emp] at hmem
        contradiction
      exact (nonempty_outbox_window_preserves_level fair.1 jLtSend win).trans levJ1
    have kTagEq : kTag = L - 1 := by omega
    subst L'Eq
    subst fEq
    subst modeEq
    rw [W.weight_reverse] at sentEv
    exact ⟨t0, sendAt, j, cSend, afterS, u, cAfter, compLt, cLtJ, jLtSend, sendLtT0,
      levSucc, by omega, kTagEq ▸ cEv, by omega, cBr, evJ, sentEv⟩


end DistributedAlgorithms.GHS.Protocol

