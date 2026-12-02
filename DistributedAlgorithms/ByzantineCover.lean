import DistributedAlgorithms.ByzantineAgreement
namespace DistributedAlgorithms.ByzantineTree
variable {n : Nat} {V : Type} [DecidableEq V]
/-- A mark at the root or a cover in every eligible child. -/
def Covered (mark : List (Fin n) → Prop) : Nat → List (Fin n) → Prop
  | 0, l => mark l
  | h+1, l => mark l ∨ ∀ p ∈ eligible l, Covered mark h (l++[p])
theorem subtree_cover_common (x y : List (Fin n) → V) (d : V)
    (mark : List (Fin n) → Prop) (h : Nat) (l : List (Fin n))
    (cover : Covered mark h l)
    (common : ∀ k u, l.IsPrefix u → u.length+k=l.length+h → mark u → resolve x d k u = resolve y d k u) :
    resolve x d h l = resolve y d h l := by
  induction h generalizing l with
  | zero => exact common 0 l (List.prefix_refl _) rfl cover
  | succ h ih =>
    rcases cover with hit | below
    · exact common _ _ (List.prefix_refl _) rfl hit
    · apply vote_congr
      intro p mem
      apply ih (l++[p]) (below p mem)
      intro k u descendant level marked
      apply common k u ((List.prefix_append l [p]).trans descendant) _ marked
      simp [List.length_append] at level
      omega
/-- Positions along a continuation, including both endpoints. -/
def positions {n} (l : List (Fin n)) : List (Fin n) → List (List (Fin n))
  | [] => [l]
  | p::ps => l :: positions (l++[p]) ps
def admissible {n} (l : List (Fin n)) : List (Fin n) → Prop
  | [] => True
  | p::ps => p ∈ eligible l ∧ admissible (l++[p]) ps
theorem covered_iff_paths (mark : List (Fin n) → Prop) (h : Nat) (l : List (Fin n)) :
    Covered mark h l ↔ ∀ tail, tail.length=h → admissible l tail →
      ∃ u ∈ positions l tail, mark u := by
  induction h generalizing l with
  | zero => simp [Covered,positions,admissible]
  | succ h ih =>
    constructor
    · intro cover tail len valid
      cases tail with
      | nil => simp at len
      | cons p ps =>
        obtain ⟨eligibleP,rest⟩ := valid
        rcases cover with hit | below
        · exact ⟨l,by simp [positions],hit⟩
        · obtain ⟨u,m,hit⟩ := (ih _).mp (below _ eligibleP) ps (by simpa using len) rest
          exact ⟨u,List.mem_cons_of_mem _ m,hit⟩
    · intro all
      by_cases hit : mark l
      · exact Or.inl hit
      · apply Or.inr
        intro p m
        apply (ih _).mpr
        intro tail len adm
        obtain ⟨u,member,yes⟩ := all (p::tail) (by simp [len]) ⟨m,adm⟩
        rcases List.mem_cons.mp member with rfl | below
        · contradiction
        · exact ⟨u,below,yes⟩
/-- A prefix reached along a continuation is one of its positions. -/
theorem position_append (l pre post : List (Fin n)) :
    l ++ pre ∈ positions l (pre ++ post) := by
  induction pre generalizing l with
  | nil => cases post <;> simp [positions]
  | cons p pre ih =>
    simp only [List.cons_append, positions, List.mem_cons]
    right
    simpa [List.append_assoc] using ih (l ++ [p])

/-- Admissible continuations preserve distinctness of the complete path. -/
theorem admissible_nodup (l tail : List (Fin n)) (nd : l.Nodup)
    (ok : admissible l tail) : (l ++ tail).Nodup := by
  induction tail generalizing l with
  | nil => simpa using nd
  | cons p tail ih =>
    obtain ⟨mem, rest⟩ := ok
    have fresh : p ∉ l := by simpa [eligible] using mem
    have next : (l ++ [p]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd, by simp, ?_⟩
      intro a ha b hb eq
      have bp : b = p := by simpa using hb
      exact fresh ((eq.trans bp) ▸ ha)
    simpa [List.append_assoc] using ih (l ++ [p]) next rest

/-- The honest-ended positions cover the full tree by the fault budget. -/
theorem honest_ended_cover (good : Fin n → Bool) (f : Nat)
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f) :
    Covered (fun l => l.Nodup ∧ ∃ stem p, l = stem ++ [p] ∧ good p = true) (f+1) [] := by
  apply (covered_iff_paths _ _ _).mpr
  intro tail len adm
  have nd : tail.Nodup := by simpa using admissible_nodup [] tail (by simp) adm
  obtain ⟨stem,p,post,eq,hp⟩ := honest_prefix_cover good tail budget nd len
  have prefixNd : (stem ++ [p]).Nodup := by
    rw [eq] at nd
    exact (List.nodup_append.mp (by simpa [List.append_assoc] using nd)).1
  refine ⟨stem ++ [p], ?_, prefixNd, stem, p, rfl, hp⟩
  rw [eq]
  simpa [List.append_assoc] using position_append ([] : List (Fin n)) (stem ++ [p]) post

/-- The earlier honest-ended argument is a specialization of arbitrary cover. -/
theorem agreement_via_honest_cover (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q r : Fin n) : decision e f q = decision e f r := by
  unfold decision
  apply subtree_cover_common _ _ _ _ _ _ (honest_ended_cover e.good f budget)
  intro k u _ level marked
  obtain ⟨nd, stem, p, rfl, hp⟩ := marked
  have parts := List.nodup_append.mp nd
  have fresh : p ∉ stem := fun m => parts.2.2 p m p (by simp) rfl
  have lev : (stem ++ [p]).length + k = f+1 := by simpa using level
  rw [honest_last e f size budget k stem p q parts.1 fresh hp lev,
      honest_last e f size budget k stem p r parts.1 fresh hp lev]

end DistributedAlgorithms.ByzantineTree
