import DistributedAlgorithms.IOA.AsyncGHSCorelessQuiet
import DistributedAlgorithms.IOA.AsyncGHSChangeRootComponent
import DistributedAlgorithms.IOA.AsyncGHSSettledSnapshotCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Every `SettledAbsorption` divides cleanly by `abs.incomingLevel`:
1. If `abs.incomingLevel = 0`, then at `abs.connectSend < stage` the absorbed
   sender `W.target root` is coreless and quiet (`core = none`, `testing = none`,
   `reportsDue = 0`) with `W.reverse root` as its unique `Branch` port.
2. If `0 < abs.incomingLevel`, then `abs.connect` cannot be a `WakeConnect`
   (which forces level `0`), so `sent_connect_has_wake_or_winning_component`
   traces `abs.connect` to a `WinningParentReportAt r root_w k_w` with
   `k_w ≤ j_c < abs.connectSend < stage` and
   `(BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root)`. -/
theorem settled_absorption_zero_or_winning_component
    (run : r.IsExecution (network W.toLinks)) {root stage l f}
    (abs : SettledAbsorption W.toLinks r root stage l f) :
    (abs.incomingLevel = 0 ∧
      (r.stateAt abs.connectSend (.inl (W.target root))).core = none ∧
      (r.stateAt abs.connectSend (.inl (W.target root))).testing = none ∧
      (r.stateAt abs.connectSend (.inl (W.target root))).reportsDue = 0 ∧
      (∀ q, HasBranch (r.stateAt abs.connectSend) (W.target root) q → q = W.reverse root)) ∨
    (0 < abs.incomingLevel ∧
      ∃ j_c < abs.connectSend,
        (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
        ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
        ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
          (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root)) := by
  by_cases hZero : abs.incomingLevel = 0
  · exact Or.inl ⟨hZero, settled_absorption_zero_incoming_sender_quiet run abs hZero⟩
  · have hPos : 0 < abs.incomingLevel := Nat.pos_of_ne_zero hZero
    obtain ⟨j_c, hjcLt, a, u, _, hCases⟩ :=
      sent_connect_has_wake_or_winning_component W run abs.connect
    have hSrcRev : W.source (W.reverse root) = W.target root := W.source_reverse root
    rcases hCases with hWake | ⟨hBest, hNotBr, root_w, k_w, hkwLe, hWin, hReach⟩
    · exact (hZero hWake.2.2).elim
    · rw [hSrcRev] at hBest hNotBr hReach
      exact Or.inr ⟨hPos, j_c, hjcLt, hBest, hNotBr, root_w, k_w, hkwLe, hWin, hReach⟩

/-- Any `.settled` `Initiate` installation at step `k` (with
`InitiatesUseCompletedLinks W r k`) traces to a connected `SettledAbsorption`
at `stage < k` whose absorbed `Connect` sender is either a level-0 coreless
quiet node with unique `Branch` port `W.reverse root` at `connectSend < stage`,
or a positive-level sender reached in `BranchGraph W (r.stateAt j_c)` from a
`WinningParentReportAt r root_w k_w` (`k_w ≤ j_c < connectSend < stage`). -/
theorem settled_installation_has_zero_sender_or_winning_component
    (run : r.IsExecution (network W.toLinks)) {k i p l f u tail}
    (ev : r.events.get? k = some (.internal i (), u))
    (head : (r.stateAt k (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (linked : InitiatesUseCompletedLinks W r k) :
    ∃ root stage, stage < k ∧
      ∃ abs : SettledAbsorption W.toLinks r root stage l f,
        (CompletedJoinGraph W r k).Reachable (W.source root) i ∧
        ((abs.incomingLevel = 0 ∧
          (r.stateAt abs.connectSend (.inl (W.target root))).core = none ∧
          (r.stateAt abs.connectSend (.inl (W.target root))).testing = none ∧
          (r.stateAt abs.connectSend (.inl (W.target root))).reportsDue = 0 ∧
          (∀ q, HasBranch (r.stateAt abs.connectSend) (W.target root) q → q = W.reverse root)) ∨
         (0 < abs.incomingLevel ∧
          ∃ j_c < abs.connectSend,
            (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
            ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
            ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
              (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))) := by
  obtain ⟨hSrcP, a, d, had, hdk, chain, _, _⟩ := settled_installation_has_chain run ev head
  obtain ⟨root, stage, hStageLt, ⟨abs⟩, hReach⟩ :=
    chain.completed_absorption_origin run (Nat.lt_trans had hdk) linked
  have hTgtRev : W.target (W.reverse p) = i := by
    rw [W.target_reverse, hSrcP]
  rw [hTgtRev] at hReach
  exact ⟨root, stage, hStageLt, abs, hReach, settled_absorption_zero_or_winning_component run abs⟩

end DistributedAlgorithms.GHS.Protocol

