import DistributedAlgorithms.IOA.AsyncGHSRejectedBestQuietElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If a physical `(e, .connect l)` sent at `cSend ≤ n` was staged while
`status e = .rejected` (i.e. `l ≤ level(n, W.target e)` fails under `noDropTgt`,
`counts`, and `quietBefore`), then at the staging step `q < cSend` the sender
held `bestHop = some e ∧ status e = .rejected`, so under an acyclic branch
forest, completed-link `Initiate`s, `noDrop`, `counts`, and `quietBefore`, one
of the two peer-side core-changing `Initiate` installations occurs on
`W.target e` strictly before `q`. -/
theorem sent_connect_level_le_target_or_peer_core_change_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e l cSend n t}
    (sent : r.events.get? cSend = some (.send e (.connect l), t))
    (hle : cSend ≤ n)
    (forest : (BranchGraph W (r.stateAt cSend)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r cSend)
    (noDrop : ∀ k, ∀ y : Node,
      (r.stateAt k (.inl y)).level ≤ (r.stateAt (k + 1) (.inl y)).level)
    (counts : ∀ k < cSend, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (quietBefore : ∀ k < cSend, QuietSettledWaveAt r k) :
    l ≤ (r.stateAt n (.inl (W.target e))).level ∨
      ∃ k < cSend, ∃ name j, j < k ∧ ∃ xchg : AcceptExchange W.toLinks r j (W.source e) e,
        ∃ s < k, ∃ lv v, r.events.get? s = some (.send (W.reverse e) (.test lv (some name)), v) ∧
          ((∃ m, s ≤ m ∧ m < xchg.replyService ∧ ∃ u p_in level core mode rest,
            core ≠ name ∧ r.events.get? m = some (.internal (W.target e) (), u) ∧
            (r.stateAt m (.inl (W.target e))).inbox = (p_in, .initiate level core mode) :: rest ∧
            (r.stateAt xchg.replyService (.inl (W.target e))).core = some core) ∨
          (∃ m, xchg.replyService ≤ m ∧ m < s ∧ ∃ u p_in mode rest,
            r.events.get? m = some (.internal (W.target e) (), u) ∧
            (r.stateAt m (.inl (W.target e))).inbox = (p_in, .initiate lv name mode) :: rest ∧
            (r.stateAt m (.inl (W.target e))).core ≠ some name ∧
            (r.stateAt m (.inl (W.target e))).level = lv ∧ (u (.inl (W.target e))).level = lv)) := by
  obtain ⟨q, hqc, a, u, evQ, absent, window⟩ := sent_connect_has_staging_snapshot run sent
  have hpostQ : r.stateAt (q + 1) = u := by simp only [Path.stateAt, evQ]
  have hStaged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox :=
    hpostQ ▸ (window (q + 1) (Nat.lt_succ_self q) hqc).1
  cases hSt : (r.stateAt q (.inl (W.source e))).status e with
  | basic =>
    rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
      (Nat.le_trans (Nat.le_of_lt hqc) hle) evQ absent hStaged hSt
      (fun k hk => counts k (Nat.lt_of_le_of_lt hk hqc))
      (fun k hk => quietBefore k (Nat.lt_trans hk hqc)) with hLe | ⟨_, _, _, d, _, _, hDrop⟩
    · exact Or.inl hLe
    · exact (Nat.not_lt_of_ge (noDrop d (W.target e)) hDrop).elim
  | branch =>
    rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
    · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
      rw [hBasic] at hSt; cases hSt
    · cases hCause with
      | wakingConnect hWake | wakingTest hWake =>
        have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hSt; cases hSt
      | parentReport hRoute | changeRoot hRoute =>
        exact (hRoute.2.1 hSt).elim
  | rejected =>
    have hBestQ : (r.stateAt q (.inl (W.source e))).bestHop = some e := by
      rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
      · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hSt; cases hSt
      · cases hCause with
        | wakingConnect hWake | wakingTest hWake =>
          have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
          rw [hBasic] at hSt; cases hSt
        | parentReport hRoute | changeRoot hRoute =>
          exact hRoute.1
    have hForestQ : (BranchGraph W (r.stateAt q)).IsAcyclic :=
      forest.anti (branch_graph_mono W run.2 hqc.le)
    have hLinkedQ : InitiatesUseCompletedLinks W r q :=
      fun a' ha' => linked a' (Nat.lt_trans ha' hqc)
    obtain ⟨k, hkq, name, j, hjk, xchg, s, hsk, lv, v, sentS, hPeer⟩ :=
      rejected_best_hop_forces_peer_installation_of_quiet_settled_wave run distinct onePort q
        hForestQ hLinkedQ
        (fun m _ y => noDrop m y)
        (fun m hm => counts m (Nat.lt_trans hm hqc))
        (fun m hm => quietBefore m (Nat.lt_trans hm hqc))
        hBestQ hSt
    exact Or.inr ⟨k, Nat.lt_trans hkq hqc, name, j, hjk, xchg, s, hsk, lv, v, sentS, hPeer⟩

end DistributedAlgorithms.GHS.Protocol

