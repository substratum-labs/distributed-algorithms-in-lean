import DistributedAlgorithms.CrashComplexFillings

/-! # Gluing augmented chains across one-round crash images

For Lynch §7.1.3, with the round operator and codimension of Herlihy, Rajsbaum
and Tuttle, *A New Synchronous Lower Bound for Set Agreement*, §§4–5. A face is a finite set of named receiver records. Support
in an intersection of images allows a different whole execution in each
parent. For a nonempty face we build a single completion in all the parents.

For example, let two three-process parents agree at 0 and 1 and disagree at
2. With one crash, receiver 0 can hear exactly 0 and 1 while receiver 1 hears
all three. Giving receiver 1 the common two-sender view completes the observed row at 0.
With zero crashes the two images share only the empty face.

The chain results use cell cardinality, so an even pair of vertices is a
cycle at cardinality one. `common_supported_iff` identifies the overlap and
`fills_crash_union` fills cycles in the union. Applying the carried-chain
`SetAgreementDecisions.decision_obstruction` through ⌊f/k⌋ rounds still
requires iterating the carrier and realizing its chains by complete executions.
For k > 0, n ≥ f+k+1 and k+1 possible inputs, the target is an admissible
execution with a survivor undecided through that boundary.
-/

namespace DistributedAlgorithms.CrashImageGluing

open SetAgreementRounds CrashComplexFillings

variable {n ℓ : Nat} {V ι : Type*}

theorem supported_down {S : Simplex n V} {D T : Finset (Vertex n V)}
    (sub : D ⊆ T) (h : Supported ℓ S T) : Supported ℓ S D := by
  obtain ⟨Q, run, ht⟩ := h
  exact ⟨Q, run, sub.trans ht⟩

theorem supported_empty (ℓ : Nat) (S : Simplex n V) : Supported ℓ S ∅ :=
  ⟨_, reachable_interpret (legal_clean (ids S) ℓ), Finset.empty_subset _⟩

section Parents

variable [Fintype ι] [DecidableEq V] (S : ι → Simplex n V) (i₀ : ι)

include i₀

/-- Complete a nonempty observation using the exact witness `R` of a
largest parent. All survivors keep their identities and old labels. Each
unobserved survivor receives the whole labeled intersection. -/
theorem simultaneous_completion_of_witness {D : Finset (Vertex n V)} (observed : D.Nonempty)
    (each : ∀ i, Supported ℓ (S i) D) (j : ι)
    (largest : ∀ i, (ids (S i)).card ≤ (ids (S j)).card)
    {R : Output n V} (run : Reachable ℓ (S j) R) (seen : D ⊆ rows R) :
    ∃ Q, survivors Q = survivors R ∧ D ⊆ rows Q ∧ ∀ i, Reachable ℓ (S i) Q := by
  classical
  let I := intersection S i₀
  have image := image_of_reachable run
  have upper {p a W} (h : (p, a, W) ∈ D) : Face W I := by
    apply (face_intersection_iff S i₀ W).mpr
    intro i
    obtain ⟨T, ht, sub⟩ := each i
    exact ((image_of_reachable ht).views p a W (mem_rows.mp (sub h))).2
  obtain ⟨⟨p,a,W⟩, hp⟩ := observed
  have inside : Face (survivors R) I :=
    ((image.views p a W (mem_rows.mp (seen hp))).1).trans (upper hp)
  let Q : Output n V := fun q =>
    (R q).map fun r => (r.1, if (q,r) ∈ D then r.2 else I)
  have unchanged : survivors Q = survivors R := by
    funext q
    cases h : R q <;> simp [survivors, Q, h]
  refine ⟨Q, unchanged, ?_, ?_⟩
  · rintro ⟨q,b,U⟩ h
    exact mem_rows.mpr (by simp [Q, mem_rows.mp (seen h), h])
  · intro i
    have parent : Face I (S i) := fun q b h => (intersection_some_iff S i₀ q b).mp h i
    apply reachable_of_image
    refine ⟨unchanged ▸ inside.trans parent, ?_, ?_⟩
    · rw [unchanged]
      exact (Nat.sub_le_sub_right (largest i) _).trans image.budget
    · intro q b U row
      obtain ⟨⟨v,T⟩, old, eq⟩ := Option.map_eq_some_iff.mp row
      rw [unchanged]
      by_cases liveRow : (q,v,T) ∈ D
      · simp only [liveRow, ite_true, Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨(image.views _ _ _ old).1, (upper liveRow).trans parent⟩
      · simp only [liveRow, ite_false, Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨inside, parent⟩

/-- Every separately supported nonempty observation has a common whole completion. -/
theorem simultaneous_completion {D : Finset (Vertex n V)} (observed : D.Nonempty)
    (each : ∀ i, Supported ℓ (S i) D) :
    ∃ Q, D ⊆ rows Q ∧ ∀ i, Reachable ℓ (S i) Q := by
  obtain ⟨j, _, largest⟩ := Finset.univ.exists_max_image (fun i => (ids (S i)).card)
    ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨R, run, seen⟩ := each j
  obtain ⟨Q, _, sub, runs⟩ := simultaneous_completion_of_witness S i₀ observed each j
    (fun i => largest i (Finset.mem_univ _)) run seen
  exact ⟨Q, sub, runs⟩

/-- Exact overlap of downward closures after paying the maximum labeled loss.
The empty face has a clean witness even when there are no participants. -/
theorem common_supported_iff {D : Finset (Vertex n V)} (enough : codimension S i₀ ≤ ℓ) :
    (∀ i, Supported ℓ (S i) D) ↔ Supported (ℓ - codimension S i₀) (intersection S i₀) D := by
  constructor
  · intro each
    rcases D.eq_empty_or_nonempty with rfl | obs
    · exact supported_empty _ _
    · obtain ⟨Q, sub, runs⟩ := simultaneous_completion S i₀ obs each
      exact ⟨Q, (common_successor_iff S i₀ ℓ Q enough).mp runs, sub⟩
  · rintro ⟨Q, run, sub⟩ i
    exact ⟨Q, (common_successor_iff S i₀ ℓ Q enough).mpr run i, sub⟩

/-- Above budget the common augmented complex consists of the empty face. -/
theorem common_supported_iff_empty {D : Finset (Vertex n V)} (over : ℓ < codimension S i₀) :
    (∀ i, Supported ℓ (S i) D) ↔ D = ∅ := by
  constructor
  · intro each
    by_contra ne
    obtain ⟨Q, _, runs⟩ := simultaneous_completion S i₀ (Finset.nonempty_iff_ne_empty.mpr ne) each
    have fits := (face_intersection_iff S i₀ (survivors Q)).mpr
      fun i => (image_of_reachable (runs i)).face
    apply Nat.not_le_of_gt over
    apply Finset.sup_le
    intro i _
    exact (Nat.sub_le_sub_left fits.card_le _).trans (image_of_reachable (runs i)).budget
  · rintro rfl i
    exact supported_empty _ _

end Parents

section Chains

variable {U : Type*} [DecidableEq U] {A B : Finset U → Prop}

/-- Closure of a face predicate under deleting vertices. -/
def Downward (A : Finset U → Prop) : Prop := ∀ {D T}, D ⊆ T → A T → A D

/-- A shared vertex suffices to fill the augmented empty-face generator. -/
theorem fills_zero_of_vertex {v : U} (hv : A {v}) : Fills A 0 := by
  intro z hz cycle
  refine ⟨cone v z, on_cone _ _ ?_, ?_⟩
  · intro D hd _
    have eq := Finset.card_eq_zero.mp (hz D hd).1
    simpa [eq] using hv
  · simpa [cycle] using cone_identity v z

/-- Split a cycle between two complexes. Their two pieces have the same
boundary over ℤ/2. Fill that boundary in the overlap and add the resulting
chain to each piece. The two copies cancel in the sum of the fillings. -/
theorem fills_union {s : Nat} (pos : 0 < s) (downA : Downward A) (downB : Downward B)
    (left : Fills A s) (right : Fills B s) (overlap : Fills (fun D => A D ∧ B D) (s-1)) :
    Fills (fun D => A D ∨ B D) s := by
  classical
  intro z hz cycle
  let x := z.filter A
  let y := z.filter (¬ A ·)
  have split : x + y = z := Finsupp.filter_add_filter_not z A
  have hx : On x (fun D => D.card = s ∧ A D) := by
    intro D hd
    obtain ⟨mem, ha⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, ha⟩
  have hy : On y (fun D => D.card = s ∧ B D) := by
    intro D hd
    obtain ⟨mem, ha⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, (hz D mem).2.resolve_left ha⟩
  have same : boundary x = boundary y := by
    have zero : boundary x + boundary y = 0 := by rw [← map_add, split, cycle]
    calc boundary x = boundary x + (boundary y + boundary y) := by simp
         _ = boundary y := by rw [← add_assoc, zero, zero_add]
  have onB : On (boundary x) B := by
    rw [same]
    exact on_boundary _ fun D hd u _ => downB (Finset.erase_subset u D) (hy D hd).2
  have onA : On (boundary x) (fun D => D.card = s-1 ∧ A D) := by
    apply on_boundary
    intro D hd u hu
    exact ⟨by rw [Finset.card_erase_of_mem hu, (hx D hd).1], downA (Finset.erase_subset u D)
      (hx D hd).2⟩
  obtain ⟨t, ht, rim⟩ := overlap _ (fun D hd => ⟨(onA D hd).1, (onA D hd).2, onB D hd⟩)
    (boundary_boundary x)
  have size : s - 1 + 1 = s := by omega
  rw [size] at ht
  obtain ⟨a, ha, ba⟩ := left (x+t) (hx.add (ht.mono fun _ h => ⟨h.1, h.2.1⟩))
    (by rw [map_add, rim, chain_add_self])
  obtain ⟨b, hb, bb⟩ := right (y+t) (hy.add (ht.mono fun _ h => ⟨h.1, h.2.2⟩))
    (by rw [map_add, rim, same, chain_add_self])
  refine ⟨a+b, (ha.mono fun _ h => ⟨h.1, Or.inl h.2⟩).add
    (hb.mono fun _ h => ⟨h.1, Or.inr h.2⟩), ?_⟩
  rw [map_add, ba, bb, add_add_add_comm, chain_add_self, add_zero, split]

/-- Union and intersection refer to the original predicates on named cells. -/
def coverUnion (K : Finset ι) (E : ι → Finset U → Prop) (D : Finset U) : Prop :=
  ∃ i ∈ K, E i D

def coverIntersection (K : Finset ι) (E : ι → Finset U → Prop) (D : Finset U) : Prop :=
  ∀ i ∈ K, E i D

omit [DecidableEq U] in
private theorem down_union {K : Finset ι} {E : ι → Finset U → Prop}
    (down : ∀ i ∈ K, Downward (E i)) : Downward (coverUnion K E) := by
  rintro _ _ sub ⟨i,hi,h⟩
  exact ⟨i, hi, down i hi sub h⟩

/-- At cardinality zero a nonzero input chain can only use the empty cell.
One member containing that cell can therefore fill the entire chain. -/
private theorem fills_zero_cover {K : Finset ι} {E : ι → Finset U → Prop}
    (each : ∀ i ∈ K, Fills (E i) 0) : Fills (coverUnion K E) 0 := by
  intro z hz cycle
  by_cases ne : z.support.Nonempty
  · obtain ⟨D, hd⟩ := ne
    obtain ⟨size, i, hi, member⟩ := hz D hd
    have same (T) (ht : T ∈ z.support) : T = D :=
      (Finset.card_eq_zero.mp (hz T ht).1).trans (Finset.card_eq_zero.mp size).symm
    obtain ⟨w, hw, bd⟩ := each i hi z (fun T ht => ⟨(hz T ht).1, same T ht ▸ member⟩) cycle
    exact ⟨w, hw.mono fun _ h => ⟨h.1, i, hi, h.2⟩, bd⟩
  · have zero := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp ne)
    exact ⟨0, by simp [On], by simp [zero]⟩

/-- A finite homological gluing rule. For a cycle of cell cardinality s,
each nonempty j-member intersection through j = s+1 must fill at s+1−j.
The last condition is in augmented degree −1. -/
theorem fills_finite_union (K : Finset ι) (E : ι → Finset U → Prop) (s : Nat)
    (nonempty : K.Nonempty) (down : ∀ i ∈ K, Downward (E i))
    (localFill : ∀ J ⊆ K, J.Nonempty → J.card ≤ s+1 →
      Fills (coverIntersection J E) (s+1-J.card)) : Fills (coverUnion K E) s := by
  classical
  induction K using Finset.induction_on generalizing E s with
  | empty => simp at nonempty
  | @insert i K fresh ih =>
    have single (a) (ha : a ∈ insert i K) : Fills (E a) s := by
      have f := localFill {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
        (by simp)
      have eq : coverIntersection {a} E = E a := by funext D; simp [coverIntersection]
      simpa [eq] using f
    by_cases empty : K = ∅
    · subst K
      have eq : coverUnion {i} E = E i := by funext D; simp [coverUnion]
      simpa [eq] using single i (by simp)
    have old := Finset.nonempty_iff_ne_empty.mpr empty
    have incl : K ⊆ insert i K := Finset.subset_insert _ _
    cases s with
    | zero => exact fills_zero_cover single
    | succ t =>
      let H := fun a D => E i D ∧ E a D
      have rim : Fills (coverUnion K H) t := by
        apply ih H t old
        · intro a ha D T sub h
          exact ⟨down i (by simp) sub h.1, down a (incl ha) sub h.2⟩
        · intro J sub witness small
          have newIndex : i ∉ J := fun h => fresh (sub h)
          have card := Finset.card_insert_of_notMem newIndex
          have oneMore : (insert i J).card ≤ t+1+1 := by rw [card]; omega
          have f := localFill (insert i J) (Finset.insert_subset_insert i sub)
            (Finset.insert_nonempty _ _) oneMore
          have inter : coverIntersection (insert i J) E = coverIntersection J H := by
            funext D
            apply propext
            obtain ⟨a,ha⟩ := witness
            simp only [coverIntersection, Finset.forall_mem_insert, H]
            exact ⟨fun h b hb => ⟨h.1, h.2 b hb⟩, fun h => ⟨(h a ha).1, fun b hb => (h b hb).2⟩⟩
          rwa [inter, card, Nat.add_sub_add_right] at f
      have unionEq : coverUnion (insert i K) E = fun D => E i D ∨ coverUnion K E D := by
        funext D
        simp [coverUnion]
      have overlapEq : (fun D => E i D ∧ coverUnion K E D) = coverUnion K H := by
        funext D
        apply propext
        exact ⟨fun ⟨h,a,ha,ea⟩ => ⟨a,ha,h,ea⟩,
          fun ⟨a,ha,h,ea⟩ => ⟨h,a,ha,ea⟩⟩
      rw [unionEq]
      apply fills_union (Nat.succ_pos _) (down i (by simp)) (down_union fun a ha => down a (incl ha))
        (single i (by simp)) (ih E (t+1) old (fun a ha => down a (incl ha))
          (fun J sub => localFill J (sub.trans incl)))
      simpa [overlapEq] using rim

end Chains

section CrashImages

variable [labelEq : DecidableEq V]

/-- After the labeled loss is paid, the guaranteed survivor count is the
largest parent size minus the original budget (natural subtraction). -/
theorem residual_survivor_count [Fintype ι] (S : ι → Simplex n V) (i₀ : ι)
    (enough : codimension S i₀ ≤ ℓ) :
    (ids (intersection S i₀)).card - (ℓ - codimension S i₀) =
      (Finset.univ.sup fun i => (ids (S i)).card) - ℓ := by
  let m := Finset.univ.sup fun i => (ids (S i)).card
  obtain ⟨j, _, maxEq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => (ids (S i)).card)
  change m = _ at maxEq
  have bound (i) : (ids (S i)).card ≤ m :=
    Finset.le_sup (f := fun k => (ids (S k)).card) (Finset.mem_univ i)
  let I := intersection S i₀
  have loss : codimension S i₀ = m - (ids I).card := by
    refine le_antisymm (Finset.sup_le fun i _ => Nat.sub_le_sub_right (bound i) _) ?_
    rw [maxEq]
    exact Finset.le_sup (f := fun i => (ids (S i)).card - (ids I).card) (Finset.mem_univ j)
  have sub : Face I (S j) := fun p a h => (intersection_some_iff S i₀ p a).mp h j
  have := sub.card_le
  change (ids I).card - (ℓ - codimension S i₀) = m - ℓ
  omega

/-- Single-image filling in all augmented cardinalities below the survivor count. -/
theorem fills_supported {S : Simplex n V} {s : Nat} (room : s < (ids S).card - ℓ) :
    Fills (Supported ℓ S) s := by
  cases s with
  | zero =>
    obtain ⟨v, hv⟩ := supported_vertex (S := S) (by omega) ℓ
    exact fills_zero_of_vertex hv
  | succ t =>
    cases Subsingleton.elim (Classical.typeDecidableEq V) labelEq
    exact fill_cycle (Nat.succ_pos t) room

/-- For an inhabited finite cover of actual crash images, size and labeled
codimension conditions suffice. Each member has more than ℓ+s vertices.
Every nonempty subfamily of at most s+1 members pays its maximum loss within
ℓ. The corresponding overlap has the filling guaranteed by its residual
one-parent image, including a supported vertex at cardinality zero. -/
theorem fills_crash_union (K : Finset ι) (S : ι → Simplex n V) {s : Nat}
    (nonempty : K.Nonempty) (room : ∀ i ∈ K, ℓ+s < (ids (S i)).card)
    (loss : ∀ J ⊆ K, J.card ≤ s+1 → ∀ j : J, codimension (fun i : J => S i) j ≤ ℓ) :
    Fills (coverUnion K (fun i => Supported ℓ (S i))) s := by
  apply fills_finite_union K (fun i => Supported ℓ (S i)) s nonempty (fun _ _ => supported_down)
  intro J sub inhabited small
  obtain ⟨a, ha⟩ := inhabited
  let j : J := ⟨a,ha⟩
  let T (i : J) := S i
  let I := intersection T j
  let b := ℓ - codimension T j
  have enough := loss J sub small j
  have eq : coverIntersection J (fun i => Supported ℓ (S i)) = Supported b I := by
    funext D
    apply propext
    rw [← common_supported_iff T j enough]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [eq]
  have maxBound : (ids (T j)).card ≤ Finset.univ.sup (fun i => (ids (T i)).card) :=
    Finset.le_sup (f := fun i => (ids (T i)).card) (Finset.mem_univ j)
  have size : ℓ+s < (ids (T j)).card := room a (sub ha)
  have count : (ids I).card - b = _ := residual_survivor_count T j enough
  have cardPos : 0 < J.card := Finset.card_pos.mpr ⟨a, ha⟩
  exact fills_supported (S := I) (ℓ := b) (by omega)

end CrashImages

end DistributedAlgorithms.CrashImageGluing
