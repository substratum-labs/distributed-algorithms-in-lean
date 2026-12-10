import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTasks
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochWindow
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {bound : (tasks G root width).Task → Option Duration} {time : Nat → ℝ≥0}

omit [Countable Node] [Countable Edge] in
private theorem physical_nonstop_controlled {a : Act Node Edge} (live : ∀ i, a ≠ .stop i) :
    LocallyControlled (network G root width) a := by
  have output (c : PointToPoint.Component Node Edge)
      (role : PointToPoint.role G.toTopology c a = .output) :
      LocallyControlled (network G root width) a := by
    left
    have actual := familyRole_of_participant (PointToPoint.family (endpoints G root width))
      (PointToPoint.compatible (endpoints G root width)) c a
    rw [PointToPoint.family_role,role] at actual
    exact actual
  have internal (c : PointToPoint.Component Node Edge)
      (role : PointToPoint.role G.toTopology c a = .internal) :
      LocallyControlled (network G root width) a := by
    right
    have actual := familyRole_of_participant (PointToPoint.family (endpoints G root width))
      (PointToPoint.compatible (endpoints G root width)) c a
    rw [PointToPoint.family_role,role] at actual
    exact actual
  cases a with
  | invoke _ x => exact x.elim
  | stop i => exact (live i rfl).elim
  | respond i d => exact output (.inl i) (by simp [PointToPoint.role,PointToPoint.control])
  | internal i c => exact internal (.inl i) (by simp [PointToPoint.role,PointToPoint.control])
  | send e p => exact output (.inl (G.source e)) (by simp [PointToPoint.role,PointToPoint.control])
  | receive e p => exact output (.inr e) (by simp [PointToPoint.role,PointToPoint.control])

/-- With a common finite upper bound on every controlled task's deadline,
each present physical event takes at most that long from its prior boundary. -/
theorem actual_event_gap_bound (run : r.IsExecution (network G root width)) (live : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    {δ : ℝ≥0} (cap : ∀ c, ∃ b, bound c = some b ∧ b.val ≤ δ)
    {n : Nat} {a : Act Node Edge} {t : Config Node Edge} (hit : r.events.get? n = some (a,t)) :
    time (n+1) ≤ time n+δ := by
  have controlled := physical_nonstop_controlled (G := G) (root := root) (width := width)
    (fun i same => live n i t (same ▸ hit))
  obtain ⟨c,member⟩ := ((tasks G root width).covers a).mp controlled
  obtain ⟨b,has,bounded⟩ := cap c
  obtain ⟨j,later,_,byTime⟩ := clock.wait c n b has ⟨a,t,member,run.2 _ _ _ hit⟩
  exact ((clock.mono (Nat.succ_le_succ later)).trans byTime).trans (add_le_add le_rfl bounded)

/-- The duration of a finite present event window is bounded by its length
times the common task deadline bound. The initial boundary need not be zero. -/
theorem actual_window_time_bound (run : r.IsExecution (network G root width)) (live : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    {δ : ℝ≥0} (cap : ∀ c, ∃ b, bound c = some b ∧ b.val ≤ δ)
    (first length : Nat) (present : ∀ k < length, (r.events.get? (first+k)).isSome) :
    time (first+length) ≤ time first+(length : ℝ≥0)*δ := by
  induction length with
  | zero => simp
  | succ k ih =>
    have earlier := ih (fun j before => present j (before.trans (Nat.lt_succ_self k)))
    obtain ⟨⟨a,t⟩,hit⟩ := Option.isSome_iff_exists.mp (present k (Nat.lt_succ_self k))
    have gap := actual_event_gap_bound run live clock cap hit
    calc
      time (first+(k+1)) = time ((first+k)+1) := rfl
      _ ≤ time (first+k)+δ := gap
      _ ≤ (time first+(k : ℝ≥0)*δ)+δ := add_le_add earlier le_rfl
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,add_assoc]


end DistributedAlgorithms.HybridBFS.Epochs

