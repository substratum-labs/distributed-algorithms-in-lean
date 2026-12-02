import DistributedAlgorithms.MutualExclusion.TournamentInvariant
import DistributedAlgorithms.MutualExclusion.ReturningUsers

/-! Lynch §10.5.3, Lemma 10.18. Safety of the complete binary Tournament
under arbitrary cyclic users, at every finite execution boundary. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA
variable {h : Nat} {U : Collection (signature h)} {s : Config U}

/-- The scan-history strengthening of Assertion 10.5.7. The saved read
can be stale; a newly published flag alone does not make j a competitor. -/
theorem saved_competitor_turn (reach : Reachable (machine h) U s) {i j k R L}
    (scan : localPC s i = .round k (.scan R L)) (opp : j ∈ opponents i k)
    (saved : j ∈ L) (peer : Competitor s k j) : turns s (comp i k) ≠ role i k := by
  apply (reachable_invariant reach).history k i j opp _ peer
  simpa [view,scan,status,Phase.status,Protected] using saved

/-- Assertion 10.5.7. An opposing competitor forces a winner's turn away. -/
theorem assertion_10_5_7 (reach : Reachable (machine h) U s) {i j k}
    (win : Winner s k i) (opp : j ∈ opponents i k) (peer : Competitor s k j) :
    turns s (comp i k) ≠ role i k :=
  (reachable_invariant reach).history k i j opp
    (win ▸ (show Protected (.won : Status h) j from trivial)) peer

theorem reachable_competitor_flag (reach : Reachable (machine h) U s) {i k}
    (peer : Competitor s k i) : k.val < (flags s i).val := by
  rw [((reachable_invariant reach).aligned i).1]
  exact active_flag peer

theorem root_eq {m : Nat} (i j : Leaf (m+1)) : comp i (Fin.last m) = comp j (Fin.last m) := by
  unfold comp
  congr 2
  simp only [childPrefix,Fin.val_last,Nat.div_div_eq_div_mul,← Nat.pow_succ,
    Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt]

/-- Lemma 10.18. At height zero the sole identity suffices. At positive
height each critical user still holds its victory at the root. -/
theorem lemma_10_18 (reach : Reachable (machine h) U s) (i j : Leaf h)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  cases h with
  | zero =>
    have fi : i.val < 1 := i.isLt
    have fj : j.val < 1 := j.isLt
    exact Fin.ext (by omega)
  | succ m =>
    have winner {a} (reg : regionAt U s a = .critical) : Winner s (Fin.last m) a := by
      have hr := ((reachable_invariant reach).aligned a).2.symm.trans reg
      have pc : localPC s a = .critical := by
        cases hp : localPC s a <;> simp_all [PC.region]
      simp [Winner,view,pc,status]
    exact assertion_10_5_6 reach (root_eq i j) (winner hi) (winner hj)

theorem mutex_at_prefix {r : Path (Config U) (Label (signature h))}
    (run : r.IsExecution (closed (machine h) U)) (n i j)
    (hi : At r n i = .critical) (hj : At r n j = .critical) : i = j :=
  lemma_10_18 (reachable_at run n) i j hi hj

end DistributedAlgorithms.MutualExclusion.Tournament
