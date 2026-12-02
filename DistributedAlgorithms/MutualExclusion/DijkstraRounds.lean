import DistributedAlgorithms.MutualExclusion.DijkstraProgress

/-! Finite process-deadline intervals used in Lynch §10.3.4. Indices count
actual path positions. A disabled process needs no action in an interval. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
variable {n : Nat} {r : Run n} {c : Convention}

/-- One interval covers an action or a disabled boundary for each process. -/
def Round (r : Run n) (a b : Nat) := ∀ i : Fin n,
  (∃ k, a ≤ k ∧ k ≤ b ∧ ¬ Active (Now r k i).region) ∨
  ∃ k, a ≤ k ∧ k < b ∧ ∃ e, performed r k = some (i,e) ∧ e.localTask

structure Rounds (r : Run n) where
  cut : Nat → Nat
  mono : Monotone cut
  covers : ∀ m, Round r (cut m) (cut (m+1))

def NoGrant (r : Run n) (a b : Nat) := ∀ k, a ≤ k → k < b → ¬ Emits r k .grant

theorem NoGrant.event {a b k i e} (ng : NoGrant r a b) (lo : a ≤ k) (hi : k < b)
    (act : performed r k = some (i,e)) : e ≠ .output .grant :=
  fun h => ng k lo hi ⟨i, occurs_iff.mpr (h ▸ act)⟩

/-- A finite-window variant may depend on the entire state, for example on
the current value of a cached participant's flag. -/
structure WindowRank (r : Run n) (i : Fin n) (a b : Nat) (w : Nat → Nat) : Prop where
  down : ∀ k, a ≤ k → k < b → w (k+1) ≤ w k
  active : ∀ k, a ≤ k → k ≤ b → w k ≠ 0 → Active (Now r k i).region
  drop : ∀ k, a ≤ k → k < b → ∀ e, performed r k = some (i,e) → e.localTask →
    w k ≠ 0 → w (k+1) < w k

theorem WindowRank.between {i a b w} (rank : WindowRank r i a b w)
    {x y} (lo : a ≤ x) (xy : x ≤ y) (hi : y ≤ b) : w y ≤ w x := by
  induction xy with
  | refl => rfl
  | @step y xy ih => exact (rank.down y (lo.trans xy) hi).trans (ih (by omega))

/-- The same cut works for all processes, independently of the population. -/
theorem Rounds.clear {i h d b w} (R : Rounds r) (rank : WindowRank r i (R.cut h) b w)
    (budget : w (R.cut h) ≤ d) {y} (done : R.cut (h+d) ≤ y) (hi : y ≤ b) : w y = 0 := by
  have count (j : Nat) (hj : j ≤ d) : w (R.cut (h+j)) ≤ d-j := by
    induction j with
    | zero => simpa using budget
    | succ j ih =>
      have le := ih (by omega)
      let x := R.cut (h+j)
      let z := R.cut (h+j+1)
      have ax : R.cut h ≤ x := R.mono (by omega)
      have zb : z ≤ b := ((R.mono (show h+j+1 ≤ h+d by omega)).trans done).trans hi
      change w z ≤ d-(j+1)
      by_cases zero : w z = 0
      · simp [zero]
      have nz (k) (xk : x ≤ k) (kz : k ≤ z) : w k ≠ 0 := by
        have := rank.between (ax.trans xk) kz zb
        omega
      rcases R.covers (h+j) i with ⟨k,xk,kz,off⟩ | ⟨k,xk,kz,e,act,own⟩
      · exact (off (rank.active k (ax.trans xk) (kz.trans zb) (nz k xk kz))).elim
      · have before := rank.between ax xk (kz.le.trans zb)
        have step := rank.drop k (ax.trans xk) (lt_of_lt_of_le kz zb) e act own (nz k xk kz.le)
        have after := rank.between (by omega : R.cut h ≤ k+1) (show k+1 ≤ z from kz) zb
        change w x ≤ d-j at le
        omega
  have last := count d le_rfl
  have := rank.between (R.mono (show h ≤ h+d by omega)) done hi
  omega

theorem local_window_rank {i a b} (legal : Legal c r) (w : PC n → Nat)
    (active : ∀ k, a ≤ k → k ≤ b → w (Now r k i) ≠ 0 → Active (Now r k i).region)
    (law : ∀ k, a ≤ k → k < b → ∀ e, performed r k = some (i,e) →
      Desc w (Now r k i) e (Now r (k+1) i)) :
    WindowRank r i a b (fun k => w (Now r k i)) where
  active := active
  down k lo hi := by
    rcases local_view legal k i with eq | ⟨e,act,_⟩
    · rw [eq]
    · exact (law k lo hi e act).1
  drop k lo hi e act := (law k lo hi e act).2

end DistributedAlgorithms.MutualExclusion.Dijkstra
