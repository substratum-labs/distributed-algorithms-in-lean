import DistributedAlgorithms.StoppingTree

namespace DistributedAlgorithms.StoppingTree
open StoppingConsensus

/-- The number of occupied directed ports in a round, including empty bundles. -/
def packetRoundMessages {n : Nat} {V : Type} (s : Schedule n) (g : PartialSends n)
    (h : Nat) (trees : Fin n → Tree n V) : Nat :=
  ((List.finRange n).flatMap fun p =>
    (List.finRange n).filter fun q => (treePacket s g h p q (trees p)).isSome).length

/-- Occupancy of the concrete packets agrees with the physical emission count. -/
theorem packetRoundMessages_eq {n : Nat} {V : Type} (s : Schedule n) (g : PartialSends n)
    (h : Nat) (trees : Fin n → Tree n V) :
    packetRoundMessages s g h trees = roundMessages s g h := by
  unfold packetRoundMessages roundMessages
  congr 2
  funext p
  congr 1
  funext q
  cases e : emitted s g h p q <;> simp [treePacket, e]

/-- Concrete packet count through the protocol's active rounds. -/
def packetMessages {n : Nat} {V : Type} (input : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (f t : Nat) : Nat :=
  ((List.range (min t (f+1))).map fun h =>
    packetRoundMessages s g h (treeRun input s g f h)).sum

theorem packetMessages_eq_bundleMessages {n : Nat} {V : Type} (input : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) :
    packetMessages input s g f t = bundleMessages s g f t := by
  unfold packetMessages bundleMessages
  generalize min t (f+1) = k
  induction k with
  | zero => simp [messages]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [packetRoundMessages_eq, messages, ← ih]

theorem packetMessages_bound {n : Nat} {V : Type} (input : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) :
    packetMessages input s g f t ≤ min t (f+1) * (n * (n-1)) := by
  rw [packetMessages_eq_bundleMessages]
  exact bundle_messages_bound s g f t

/-- Bundle length counts all slots, even those containing `none`. -/
theorem bundle_length {n : Nat} {V : Type} (h : Nat) (p : Fin n) (tree : Tree n V) :
    (bundle h p tree).length = ((paths n h).filter fun path => p ∉ path).length := by
  simp [bundle]

private theorem candidate_count {n : Nat} (p : Fin n) :
    ((List.finRange n).filter fun q => q != p).length ≤ n-1 := by
  let xs := (List.finRange n).filter fun q => q != p
  have nd : (p :: xs).Nodup := List.nodup_cons.mpr
    ⟨by simp [xs], (List.nodup_finRange n).filter _⟩
  have bound := nd.length_le_of_subset (show p :: xs ⊆ List.finRange n from
    fun q _ => List.mem_finRange q)
  simp only [List.length_cons, List.length_finRange] at bound
  change xs.length ≤ n-1
  omega

private def extensions {n : Nat} (path : List (Fin n)) : List (List (Fin n)) :=
  (List.finRange n).filterMap fun q => if q ∈ path then none else some (path ++ [q])

private theorem extensions_bound {n : Nat} (p : Fin n) (path : List (Fin n)) :
    ((extensions path).filter fun a => p ∉ a).length ≤ n-1 := by
  have eq : ((extensions path).filter fun a => p ∉ a) =
      (((List.finRange n).filter fun q => q != p).filterMap fun q =>
        if q ∈ path then none else some (path ++ [q])).filter fun a => p ∉ a := by
    simp only [extensions, List.filter_filterMap, List.filterMap_filter]
    congr 1
    funext q
    by_cases qp : q = p <;> by_cases mem : q ∈ path <;> simp [qp, mem]
  rw [eq]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filterMap_le _ _) (candidate_count p))

private theorem extensions_empty {n : Nat} (p : Fin n) (path : List (Fin n)) (hp : p ∈ path) :
    ((extensions path).filter fun a => p ∉ a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  simp only [List.mem_filter, extensions, List.mem_filterMap] at ha
  obtain ⟨⟨q, _, hq⟩, hpa⟩ := ha
  split at hq
  · simp at hq
  · simp only [Option.some.injEq] at hq
    subst a
    simp [hp] at hpa

private theorem filtered_flat_bound {n : Nat} (p : Fin n) (xs : List (List (Fin n))) :
    ((xs.flatMap extensions).filter fun a => p ∉ a).length ≤
      (xs.filter fun a => p ∉ a).length * (n-1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases hp : p ∈ a
    · have empty := extensions_empty p a hp
      simp only [List.flatMap_cons, List.filter_append, empty, List.nil_append,
        List.filter_cons, hp]
      exact ih
    · have bound := extensions_bound p a
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
        hp, not_false_eq_true, decide_true, ite_true, List.length_cons, Nat.succ_mul]
      omega

/-- Every concrete bundle has at most `(n-1)^h` entries, including bottom entries. -/
theorem bundle_length_le_pow {n : Nat} {V : Type} (h : Nat) (p : Fin n) (tree : Tree n V) :
    (bundle h p tree).length ≤ (n-1)^h := by
  rw [bundle_length]
  induction h with
  | zero => simp [paths]
  | succ h ih =>
    have step := filtered_flat_bound p (paths n h)
    change ((paths n (h+1)).filter fun a => p ∉ a).length ≤ _
    change (((paths n h).flatMap extensions).filter fun a => p ∉ a).length ≤ _
    exact Nat.le_trans step (by simpa [Nat.pow_succ] using Nat.mul_le_mul_right (n-1) ih)

end DistributedAlgorithms.StoppingTree
