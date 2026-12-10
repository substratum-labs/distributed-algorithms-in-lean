import DistributedAlgorithms.IOA.AsyncGHSQuietSettledWaveElimination
import DistributedAlgorithms.IOA.AsyncGHSJoinLevelObstruction

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `ProbeMessageInvariant` through `n` and `QuietSettledWaveAt` before
`n`, a buffered `Accept` on a `.basic` port `p` at `(n, i)` admits a live
`AcceptExchange` with NO `Initiate` installation (neither `.searching` nor
`.settled`) in `[x.testSend, n)`, so `(r.stateAt n (.inl i)).level = x.testLevel`
and `(r.stateAt n (.inl i)).core = x.testCore`. -/
theorem buffered_basic_accept_tag_preserved_of_quiet_settled_wave
    (run : r.IsExecution (network G)) {n i p}
    (mem : (p, Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k))
    (quietBefore : ∀ k < n, QuietSettledWaveAt r k) :
    ∃ x : AcceptExchange G r n i p,
      NoInstallation r i x.testSend n ∧
      (r.stateAt n (.inl i)).level = x.testLevel ∧
      (r.stateAt n (.inl i)).core = x.testCore := by
  obtain ⟨x, _, live, _⟩ := buffered_basic_accept_has_live_exchange run mem basic counts
  have hNoInst : NoInstallation r i x.testSend n := by
    intro k hlo hhi u q l f mode tail ev head
    cases mode with
    | searching =>
      have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, ev]
      have hBefore := counts k (Nat.le_of_lt hhi)
      have hAfter : ProbeMessageInvariant G u := post ▸ counts (k + 1) hhi
      exact (searching_initiate_preserves_iff_no_owned_slot G run ev head hBefore).1 hAfter
        p x.sourcePort (live k hlo (Nat.le_of_lt hhi))
    | settled =>
      have hq := quietBefore k hhi i q l f u tail ev head
      have hLive := live k hlo (Nat.le_of_lt hhi)
      rw [hLive] at hq
      exact absurd hq.1 (by simp)
  have hEq : (r.stateAt n (.inl i)).level = x.testLevel ∧
      (r.stateAt n (.inl i)).core = x.testCore := by
    by_contra hNe
    have hChanged : (r.stateAt n (.inl i)).level ≠ x.testLevel ∨
        (r.stateAt n (.inl i)).core ≠ x.testCore := by
      by_cases hl : (r.stateAt n (.inl i)).level = x.testLevel
      · exact Or.inr (fun hc => hNe ⟨hl, hc⟩)
      · exact Or.inl hl
    obtain ⟨k, hlo, hhi, u, q, l, f, mode, tail, ev, head⟩ :=
      x.tag_change_requires_installation run hChanged
    exact hNoInst k hlo hhi u q l f mode tail ev head
  exact ⟨x, hNoInst, hEq.1, hEq.2⟩

/-- Sharpens `staged_basic_connect_level_or_stale_probe` (`AsyncGHSJoinLevelObstruction.lean`)
under `QuietSettledWaveAt`: when a `Connect` is staged on a `.basic` port `e` at
`q ≤ n`, under prefix `ProbeMessageInvariant` through `q` and `QuietSettledWaveAt`
before `q`, the advertised tag `l` is at most `(r.stateAt n (.inl (W.target e))).level`
unless the target's installed level dropped between `x.replyService` and `n`
(completely eliminating the `.settled` `Initiate` arm of `JoinLevelObstruction`). -/
theorem staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave
    (W : WeightedLinks Node Port)
    (run : r.IsExecution (network W.toLinks)) {e l q n a u}
    (later : q ≤ n)
    (event : r.events.get? q = some (a, u))
    (absent : (e, Packet.connect l) ∉ (r.stateAt q (.inl (W.source e))).outbox)
    (staged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox)
    (basic : (r.stateAt q (.inl (W.source e))).status e = .basic)
    (counts : ∀ k ≤ q, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (quietBefore : ∀ k < q, QuietSettledWaveAt r k) :
    l ≤ (r.stateAt n (.inl (W.target e))).level ∨
      ∃ j < q, ∃ x : AcceptExchange W.toLinks r j (W.source e) e,
        LevelDropsBetween r (W.target e) x.replyService n := by
  have hMonoOrDrop : ∀ {a0 b0} (i : Node), a0 ≤ b0 →
      (r.stateAt a0 (.inl i)).level ≤ (r.stateAt b0 (.inl i)).level ∨
        LevelDropsBetween r i a0 b0 := by
    intro a0 b0 i hab
    induction hab with
    | refl => exact Or.inl le_rfl
    | @step k hle ih =>
      rcases ih with hSteady | ⟨d, hd1, hd2, hDrop⟩
      · rcases le_or_gt (r.stateAt k (.inl i)).level (r.stateAt (k + 1) (.inl i)).level with hle' | hlt'
        · exact Or.inl (hSteady.trans hle')
        · exact Or.inr ⟨k, hle, Nat.lt_succ_self k, hlt'⟩
      · exact Or.inr ⟨d, hd1, hd2.trans (Nat.lt_succ_self k), hDrop⟩
  have chosen (best : (r.stateAt q (.inl (W.source e))).bestHop = some e)
      (tag : l = (r.stateAt q (.inl (W.source e))).level) :
      l ≤ (r.stateAt n (.inl (W.target e))).level ∨
        ∃ j < q, ∃ x : AcceptExchange W.toLinks r j (W.source e) e,
          LevelDropsBetween r (W.target e) x.replyService n := by
    obtain ⟨j, jq, u', tail, service, stable, accept | report⟩ := best_hop_has_uninterrupted_origin run best
    · have mem : (e, Packet.accept) ∈ (r.stateAt j (.inl (W.source e))).inbox :=
        accept.1 ▸ List.mem_cons_self ..
      have priorBasic : (r.stateAt j (.inl (W.source e))).status e = .basic := by
        by_contra nonbasic
        exact nonbasic_persists run.2 jq.le nonbasic basic
      obtain ⟨x, _, hLevEq, _⟩ :=
        buffered_basic_accept_tag_preserved_of_quiet_settled_wave run mem priorBasic
          (fun k kj => counts k (kj.trans jq.le))
          (fun k kj => quietBefore k (Nat.lt_trans kj jq))
      have tagAtAccept : l = (r.stateAt j (.inl (W.source e))).level :=
        tag.trans (metadata_preserved_without_installation run jq.le stable).2.1
      have prior : x.replyService < j := x.timeSend.trans (x.timeDelivery.trans x.timeBuffered)
      have replyLevel := wake_keeps_level_of_sleep_zero (ports := W.incident (W.target e))
        (w := W.weight) (s := {r.stateAt x.replyService (.inl (W.target e)) with inbox := x.replyTail})
        (fun sleeping => coreless_level_invariant.stateAt run x.replyService (W.target e)
          (sleeping_core_invariant.stateAt run x.replyService (W.target e) sleeping))
      have ready : x.testLevel ≤ (r.stateAt x.replyService (.inl (W.target e))).level :=
        replyLevel ▸ x.replyReady
      rcases hMonoOrDrop (W.target e) ((prior.trans jq).le.trans later) with conserved | dropped
      · left
        have h1 : l = x.testLevel := tagAtAccept.trans hLevEq
        omega
      · exact Or.inr ⟨j, jq, x, dropped⟩
    · obtain ⟨v, head, _, _⟩ := report
      have nonbasic := inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)
      exact (nonbasic_persists run.2 jq.le nonbasic basic).elim
  rcases actual_connect_generation run event absent staged with ⟨_, wake⟩ |
    ⟨p, msg, tail, _, _, cause⟩
  · exact Or.inl (wake.2.2.symm ▸ Nat.zero_le _)
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact Or.inl (woke.2.2.symm ▸ Nat.zero_le _)
    | parentReport route | changeRoot route => exact chosen route.1 route.2.2

end DistributedAlgorithms.GHS.Protocol

