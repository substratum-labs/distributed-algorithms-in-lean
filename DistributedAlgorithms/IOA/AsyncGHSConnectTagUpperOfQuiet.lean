import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `noDrop` at `W.target e`, `ProbeMessageInvariant` before `cSend`, and
`QuietSettledWaveAt` before `cSend`, any physical `(e, .connect l)` sent at
`cSend ≤ n` satisfies `l ≤ (r.stateAt n (.inl (W.target e))).level`, unless `e`
was already `.rejected` at the staging step `q < cSend`. -/
theorem sent_connect_level_le_target_or_rejected_staging_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks)) {e l cSend n t}
    (sent : r.events.get? cSend = some (.send e (.connect l), t))
    (hle : cSend ≤ n)
    (noDropTgt : ∀ k, (r.stateAt k (.inl (W.target e))).level ≤
      (r.stateAt (k + 1) (.inl (W.target e))).level)
    (counts : ∀ k < cSend, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (quietBefore : ∀ k < cSend, QuietSettledWaveAt r k) :
    l ≤ (r.stateAt n (.inl (W.target e))).level ∨
      ∃ q < cSend, (r.stateAt q (.inl (W.source e))).status e = .rejected := by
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
    · exact (Nat.not_lt_of_ge (noDropTgt d) hDrop).elim
  | rejected =>
    exact Or.inr ⟨q, hqc, hSt⟩
  | branch =>
    -- `actual_connect_generation` forbids staging `Connect` on an already `.branch` port.
    rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
    · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
      rw [hBasic] at hSt; cases hSt
    · cases hCause with
      | wakingConnect hWake | wakingTest hWake =>
        have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hSt; cases hSt
      | parentReport hRoute | changeRoot hRoute =>
        exact (hRoute.2.1 hSt).elim

end DistributedAlgorithms.GHS.Protocol

