import DistributedAlgorithms.MutualExclusion.PetersonNPInvariant

/-! Lynch, *Distributed Algorithms*, §10.5.2, Lemma 10.15.
The printed level corresponding to index `k` is `k.val + 1`. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

variable {m : Nat} {U : Collection (signature m)} {s : Config U}

def Winner (s : Config U) (k : Level m) (i : Id m) := view s k i = .won
def Competitor (s : Config U) (k : Level m) (i : Id m) := view s k i ≠ .outside

/-- Translate the projection back to the local variables in the printed algorithm. -/
theorem winner_iff (s : Config U) (k : Level m) (i : Id m) :
    Winner s k i ↔ k < (localPC s i).level ∨
      k = (localPC s i).level ∧
        (localPC s i = .leaveTry ∨ localPC s i = .critical ∨ localPC s i = .reset) := by
  unfold Winner view
  cases localPC s i <;> simp [status,PC.level,focus] <;>
    first | split_ifs <;> simp_all | exact (Fin.le_last k).lt_or_eq

theorem competitor_iff (s : Config U) (k : Level m) (i : Id m) :
    Competitor s k i ↔ Winner s k i ∨ (∃ S, localPC s i = .checkFlag k S) ∨
      localPC s i = .checkTurn k := by
  unfold Competitor Winner view
  cases localPC s i <;> simp [status,focus] <;> split_ifs <;> simp_all [eq_comm]

/-- Every current competitor displays at least the printed level in its
actual flag register, including while preparing its next set-flag write. -/
theorem reachable_competitor_flag (reach : Reachable (machine m) U s) {k i}
    (comp : Competitor s k i) : k.val + 1 ≤ (flags s i).val := by
  rw [((reachable_invariant reach).aligned i).1]
  exact competitor_flag comp

theorem reachable_wellFormed (reach : Reachable (machine m) U s) {i b t}
    (step : (closed (machine m) U).step s ⟨i,.port .output b⟩ t) :
    regionAt U s i = b.source := by
  rw [((reachable_invariant reach).aligned i).2.1]
  cases b <;> obtain ⟨src,_⟩ := step.1.1.1 <;>
    unfold localPC Local.pc <;> rw [src] <;> rfl

theorem reachable_cyclic (reach : Reachable (machine m) U s) {i op t}
    (step : (closed (machine m) U).step s ⟨i,op⟩ t) :
    (match op with
     | .port .input b => regionAt U s i = b.source ∧ regionAt U t i = b.target
     | .port .output b => regionAt U s i = b.source ∧ regionAt U t i = b.target
     | _ => regionAt U t i = regionAt U s i) ∧
    ∀ j, j ≠ i → regionAt U t j = regionAt U s j := by
  refine ⟨?_, fun j ne => congrArg U.region (step.2.2 j ne)⟩
  cases op with
  | port d b => cases d with
    | input => exact U.sends step.2.1
    | output => exact ⟨reachable_wellFormed reach step, U.receives step.2.1⟩
  | user => exact U.silent step.2.1
  | access => exact congrArg U.region step.2.1
  | internal a => exact nomatch a

theorem saved_competitor_turn (reach : Reachable (machine m) U s) {k i j S}
    (scan : localPC s i = .checkFlag k S) (saved : j ∈ S) (ne : j ≠ i)
    (peer : Competitor s k j) : turns s k ≠ i := by
  intro mine
  have inv := (reachable_invariant reach).owner k
  rw [OwnerInvariant,mine] at inv
  have unseen := inv j ne peer
  simp [view,scan,status,permits,saved] at unseen

theorem winner_competitor_turn (reach : Reachable (machine m) U s) {k i j}
    (won : Winner s k i) (ne : j ≠ i) (peer : Competitor s k j) : turns s k ≠ i := by
  intro mine
  have inv := (reachable_invariant reach).owner k
  rw [OwnerInvariant,mine] at inv
  have h := inv j ne peer
  exact (show permits .won j from won ▸ h)

/-- The two turn inequalities for a scanner and a winner, respectively. -/
theorem assertion_10_5_3 (reach : Reachable (machine m) U s) (k : Level m) :
    (∀ i j S, localPC s i = .checkFlag k S → j ∈ S → j ≠ i → Competitor s k j →
      turns s k ≠ i) ∧
    (∀ i j, Winner s k i → j ≠ i → Competitor s k j → turns s k ≠ i) :=
  ⟨fun _ _ _ => saved_competitor_turn reach, fun _ _ => winner_competitor_turn reach⟩

theorem competitor_turn (reach : Reachable (machine m) U s) {k i}
    (peer : Competitor s k i) : Competitor s k (turns s k) := by
  by_cases eq : i = turns s k
  · exact eq ▸ peer
  · intro outside
    have h := (reachable_invariant reach).owner k i eq peer
    exact (show permits .outside i from outside ▸ h)

theorem assertion_10_5_4 (reach : Reachable (machine m) U s) (k : Level m) :
    (∃ i, Competitor s k i) → Competitor s k (turns s k) :=
  fun ⟨_,h⟩ => competitor_turn reach h

def winners (s : Config U) (k : Level m) : Finset (Id m) :=
  Finset.univ.filter fun i => view s k i = .won

@[simp] theorem mem_winners {k i} : i ∈ winners s k ↔ Winner s k i := by
  simp [winners,Winner]

theorem Winner.competitor {k i} (h : Winner s k i) : Competitor s k i :=
  (competitor_iff ..).2 (.inl h)

theorem competitor_won_below {k l : Level m} (below : k < l) {i}
    (comp : Competitor s l i) : Winner s k i := by
  rcases (competitor_iff ..).1 comp with win | ⟨S,h⟩ | h
  · rcases (winner_iff ..).1 win with lt | ⟨eq,_⟩
    · exact (winner_iff ..).2 (.inl (below.trans lt))
    · exact (winner_iff ..).2 (.inl (eq ▸ below))
  · exact (winner_iff ..).2 (.inl (by rwa [h]))
  · exact (winner_iff ..).2 (.inl (by rwa [h]))

/-- B contains all candidates for this level. If its available capacity is
exhausted by winners, the turn owner must be one of those winners. All
the other winners are then excluded by Assertion 10.5.3. -/
private theorem one_fewer (reach : Reachable (machine m) U s) (k : Level m)
    (B : Finset (Id m)) (covers : ∀ i, Competitor s k i → i ∈ B)
    {capacity : Nat} (room : 2 ≤ capacity) (bound : B.card ≤ capacity) :
    (winners s k).card < capacity := by
  by_contra! full
  have subset : winners s k ⊆ B := fun i hi => covers i (mem_winners.mp hi).competitor
  have eq := Finset.eq_of_subset_of_card_le subset (bound.trans full)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (winners s k).card by omega)
  have active := competitor_turn reach (mem_winners.mp ha).competitor
  have owner : Winner s k (turns s k) := mem_winners.mp (eq ▸ covers _ active)
  have unique {j} (win : j ∈ winners s k) : j = turns s k := by
    by_contra ne
    exact winner_competitor_turn reach owner ne (mem_winners.mp win).competitor rfl
  have small : (winners s k).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun ha hb => (unique ha).trans (unique hb).symm)
  omega

/-- Assertion 10.5.5. At printed level k+1 at most n−(k+1) processes win. -/
theorem assertion_10_5_5 (reach : Reachable (machine m) U s) (k : Level m) :
    (winners s k).card ≤ (m+2) - (k.val+1) := by
  obtain ⟨r,hr⟩ := k
  induction r with
  | zero =>
    -- At the first level all n identities are candidates. If all won,
    -- even the identity stored in turn would be a winner with a peer.
    have h := one_fewer reach (0 : Level m) Finset.univ (fun i _ => Finset.mem_univ i)
      (capacity := m+2) (by omega) (by simp)
    change (winners s 0).card ≤ (m+2)-1
    omega
  | succ r ih =>
    let prev : Level m := ⟨r,by omega⟩
    let next : Level m := ⟨r+1,hr⟩
    have below : prev < next := Nat.lt_succ_self r
    have limit : (winners s prev).card ≤ (m+2)-(r+1) := ih prev.isLt
    have h := one_fewer reach next (winners s prev)
      (fun _ comp => mem_winners.mpr (competitor_won_below below comp)) (by omega) limit
    change (winners s next).card ≤ (m+2)-(r+1+1)
    omega

/-- Lemma 10.15. At each reachable boundary of any cyclic user
composition, two users in their critical regions have the same identity. -/
theorem lemma_10_15 (reach : Reachable (machine m) U s) (i j : Id m)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  let last := Fin.last m
  have critical {a} (h : regionAt U s a = .critical) : a ∈ winners s last := by
    have reg := ((reachable_invariant reach).aligned a).2.1.symm.trans h
    have pc : localPC s a = .critical := by
      cases hp : localPC s a <;> simp_all [PC.region]
    exact mem_winners.mpr (by simp [Winner,view,pc,status])
  have bound := assertion_10_5_5 reach last
  have small : (winners s last).card ≤ 1 := by simpa [last] using bound
  exact Finset.card_le_one_iff.mp small (critical hi) (critical hj)

end DistributedAlgorithms.MutualExclusion.PetersonNP
