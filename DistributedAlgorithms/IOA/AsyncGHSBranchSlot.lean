import DistributedAlgorithms.IOA.AsyncGHSProbeSafety
import DistributedAlgorithms.IOA.AsyncGHSWakeSafety

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

structure LiveBranchPromotion (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) (i : Node) (p : Port) where
  index : Nat
  prior : index < n
  action : Action Node Port
  after : Config Node Port
  event : r.events.get? index = some (action,after)
  beforeBranch : (r.stateAt index (.inl i)).status p ≠ .branch
  afterBranch : (after (.inl i)).status p = .branch
  liveThrough : ∀ j, index ≤ j → j ≤ n → (r.stateAt j (.inl i)).testing = some p

/-- If a probe is currently on a Branch port, the port was promoted after
the probe started. The slot was already live at that event and has stayed
live on this same port through the observed state. -/
theorem active_branch_has_live_promotion (run : r.IsExecution (network G))
    (n : Nat) (i : Node) (p : Port)
    (active : (r.stateAt n (.inl i)).testing = some p)
    (branch : (r.stateAt n (.inl i)).status p = .branch) :
    Nonempty (LiveBranchPromotion r n i p) := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, initialized, initial] at active
  | succ n ih =>
    have extend (older : Nonempty (LiveBranchPromotion r n i p)) :
        Nonempty (LiveBranchPromotion r (n+1) i p) := by
      obtain ⟨w⟩ := older
      refine ⟨⟨w.index, w.prior.trans (Nat.lt_succ_self n), w.action, w.after, w.event,
        w.beforeBranch, w.afterBranch, ?_⟩⟩
      intro j after before
      rcases Nat.lt_or_eq_of_le before with prior | rfl
      · exact w.liveThrough j after (Nat.le_of_lt_succ prior)
      · exact active
    cases event : r.events.get? n with
    | none =>
      exact extend (ih (by simpa only [Path.stateAt,event] using active)
        (by simpa only [Path.stateAt,event] using branch))
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      have now : (t (.inl i)).testing = some p := next ▸ active
      have marked : (t (.inl i)).status p = .branch := next ▸ branch
      have before : (r.stateAt n (.inl i)).testing = some p := by
        obtain ⟨retained, _⟩ | basic := (network_active_slot_step (run.2 n a t event)) p now
        · exact retained
        · rw [marked] at basic
          cases basic
      by_cases wasBranch : (r.stateAt n (.inl i)).status p = .branch
      · exact extend (ih before wasBranch)
      · refine ⟨⟨n, Nat.lt_succ_self n, a, t, event, wasBranch, marked, ?_⟩⟩
        intro j first last
        obtain rfl | rfl : j = n ∨ j = n+1 := by omega
        · exact before
        · exact active


end DistributedAlgorithms.GHS.Protocol

