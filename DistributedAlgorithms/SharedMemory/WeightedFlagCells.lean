import DistributedAlgorithms.SetAgreementDecisions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import DistributedAlgorithms.SharedMemory.WeaklySynchronousFlags

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

variable {n : Nat}

theorem finite_flagRep (J : Finset (Fin n)) (m : Nat) : Finite (FlagRep J m) := by
  let : Finite (Block n) := Finite.of_injective Block.actors (fun _ _ h => Block.ext h)
  let : Finite (Flag J) := Finite.of_injective Flag.view (fun _ _ h => Flag.ext h)
  let encode (R : FlagRep J m) : (Fin m → Option (Block n)) × Flag J :=
    (fun i => R.stem[i.val]?, R.flag)
  refine Finite.of_injective encode ?_
  intro R S enc
  have flagEq : R.flag = S.flag := congrArg Prod.snd enc
  refine FlagRep.ext ?_ flagEq
  apply List.ext_getElem?
  intro j
  by_cases hj : j < m
  · exact congrFun (congrArg Prod.fst enc) ⟨j, hj⟩
  · have Rlen := (length_le_weight R.stem).trans R.stem_weight_le
    have Slen := (length_le_weight S.stem).trans S.stem_weight_le
    rw [List.getElem?_eq_none (by omega : R.stem.length ≤ j),
      List.getElem?_eq_none (by omega : S.stem.length ≤ j)]

/-- Enumerate the finite family of full flag cells on each face at a cutoff. -/
noncomputable def weightedFlagCells (m : Nat) (J : Finset (Fin n)) :
    Finset (Finset (FlagVertex n)) := by
  classical
  letI := finite_flagRep J m
  letI := Fintype.ofFinite (FlagRep J m)
  exact (Finset.univ : Finset (FlagRep J m)).image FlagRep.cell

theorem mem_weightedFlagCells {m : Nat} {J : Finset (Fin n)} {C : Finset (FlagVertex n)} :
    C ∈ weightedFlagCells m J ↔ ∃ R : FlagRep J m, R.cell = C := by
  classical
  unfold weightedFlagCells
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem weightedFlagCells_dimension {m : Nat} {J : Finset (Fin n)}
    {C : Finset (FlagVertex n)} (h : C ∈ weightedFlagCells m J) : C.card = J.card := by
  obtain ⟨R, rfl⟩ := mem_weightedFlagCells.mp h
  exact R.card_cell

private theorem weight_replicate_singletonBlock (a : Fin n) (m : Nat) :
    weight (List.replicate m (singletonBlock a)) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih, Nat.add_comm]

private def singletonFlagRep (m : Nat) (a : Fin n) : FlagRep {a} m where
  stem := List.replicate m (singletonBlock a)
  flag :=
    { view := fun _ => {a}
      subset := fun _ => Finset.Subset.rfl
      self_mem := Subtype.property
      nested := fun _ _ => Or.inl Finset.Subset.rfl
      coherent := fun _ _ _ => Finset.Subset.rfl }
  stem_actors_subset := by
    intro j hj
    obtain ⟨B, hB, ha⟩ := mem_activeActors_iff.mp hj
    rwa [List.eq_of_mem_replicate hB, singletonBlock_actors] at ha
  stem_weight_le := by rw [weight_replicate_singletonBlock]
  cutoff_lt := by intro _; simp [weight_replicate_singletonBlock]

private theorem eq_singletonFlagRep {m : Nat} {a : Fin n} (R : FlagRep {a} m) :
    R = singletonFlagRep m a := by
  have viewEq (i : {i // i ∈ ({a} : Finset (Fin n))}) : R.flag.view i = {a} := by
    refine Finset.Subset.antisymm (R.flag.subset i) (Finset.singleton_subset_iff.mpr ?_)
    have hi := R.flag.self_mem i
    rwa [Finset.mem_singleton.mp i.property] at hi
  have weightEq : weight R.stem = m := by
    have low := R.stem_weight_le
    have high := R.cutoff_lt ⟨a, Finset.mem_singleton_self a⟩
    rw [viewEq, Finset.card_singleton] at high
    omega
  have only (B : Block n) (hb : B ∈ R.stem) : B = singletonBlock a := by
    apply Block.ext
    refine Finset.Subset.antisymm ?_ ?_
    · intro j hj
      exact R.stem_actors_subset (mem_activeActors_iff.mpr ⟨B, hb, hj⟩)
    · simp only [singletonBlock_actors, Finset.singleton_subset_iff]
      obtain ⟨j, hj⟩ := B.nonempty
      have mem := R.stem_actors_subset (mem_activeActors_iff.mpr ⟨B, hb, hj⟩)
      rwa [Finset.mem_singleton.mp mem] at hj
  have stemEq := List.eq_replicate_of_mem only
  have len : R.stem.length = m := by
    rw [stemEq, weight_replicate_singletonBlock] at weightEq
    exact weightEq
  exact FlagRep.ext (by simpa [singletonFlagRep, len] using stemEq) (Flag.ext (funext viewEq))

theorem weightedFlagCells_singleton_card (m : Nat) (a : Fin n) :
    (weightedFlagCells m ({a} : Finset (Fin n))).card = 1 := by
  classical
  have eq : weightedFlagCells m ({a} : Finset (Fin n)) = {(singletonFlagRep m a).cell} := by
    ext C
    rw [mem_weightedFlagCells, Finset.mem_singleton]
    constructor
    · rintro ⟨R, rfl⟩
      rw [eq_singletonFlagRep R]
    · rintro rfl
      exact ⟨singletonFlagRep m a, rfl⟩
  rw [eq, Finset.card_singleton]

/-- Two full cells have the same facet opposite an owner precisely when all
their other owners' vertices agree. -/
theorem FlagRep.same_erased_cell_iff {m : Nat} {J : Finset (Fin n)}
    (R S : FlagRep J m) (p : {i // i ∈ J}) :
    R.cell.erase (R.vertex p) = S.cell.erase (S.vertex p) ↔
      ∀ i : {i // i ∈ J}, i.val ≠ p.val → R.vertex i = S.vertex i := by
  constructor
  · intro h i diff
    have mem : R.vertex i ∈ R.cell.erase (R.vertex p) :=
      Finset.mem_erase.mpr ⟨fun eq => diff (congrArg FlagVertex.owner eq), R.vertex_mem_cell i⟩
    rw [h] at mem
    obtain ⟨j, eq⟩ := (S.mem_cell_iff _).mp (Finset.mem_erase.mp mem).2
    have same : j = i := Subtype.ext (congrArg FlagVertex.owner eq)
    exact eq.symm.trans (congrArg S.vertex same)
  · intro same
    ext v
    constructor
    · intro mem
      obtain ⟨ne, existsR⟩ := Finset.mem_erase.mp mem
      obtain ⟨i, rfl⟩ := (R.mem_cell_iff _).mp existsR
      have diff : i.val ≠ p.val := fun eq => ne (congrArg R.vertex (Subtype.ext eq))
      rw [same i diff]
      exact Finset.mem_erase.mpr ⟨fun eq => diff (congrArg FlagVertex.owner eq), S.vertex_mem_cell i⟩
    · intro mem
      obtain ⟨ne, existsS⟩ := Finset.mem_erase.mp mem
      obtain ⟨i, rfl⟩ := (S.mem_cell_iff _).mp existsS
      have diff : i.val ≠ p.val := fun eq => ne (congrArg S.vertex (Subtype.ext eq))
      rw [← same i diff]
      exact Finset.mem_erase.mpr ⟨fun eq => diff (congrArg FlagVertex.owner eq), R.vertex_mem_cell i⟩

end DistributedAlgorithms.SharedMemory.WeaklySynchronous

namespace DistributedAlgorithms.SetAgreementDecisions

variable {U : Type} [DecidableEq U]

private theorem erase_injective_on (cell : Finset U) : Set.InjOn cell.erase cell := by
  intro x hx y _ same
  by_contra different
  have member : x ∈ cell.erase y := Finset.mem_erase.mpr ⟨different, hx⟩
  rw [← same] at member
  exact (Finset.notMem_erase x cell) member

private theorem count_value_finset {A : Type} [DecidableEq A] (s : Finset A) (a : A) :
    s.val.count a = if a ∈ s then 1 else 0 := by
  by_cases mem : a ∈ s
  · exact ite_eq_left mem ▸ Multiset.count_eq_one_of_mem s.nodup mem
  · exact ite_eq_right mem ▸ Multiset.count_eq_zero.mpr mem

/-- A cell contains at most one vertex whose deletion gives a fixed facet.
Counting the boundary multiplicity of a facet therefore counts incident cells. -/
theorem boundary_count_eq_incident_cells (cells : Finset (Finset U)) (facet : Finset U) :
    (boundary cells).count facet =
      (cells.filter fun cell => facet ∈ cell.image cell.erase).card := by
  simp only [boundary, Multiset.count_sum']
  have term (cell : Finset U) :
      (cell.val.map cell.erase).count facet =
        if facet ∈ cell.image cell.erase then 1 else 0 := by
    rw [← Finset.image_val_of_injOn (erase_injective_on cell)]
    exact count_value_finset _ _
  simp only [term, Finset.sum_boole]
  simp

theorem erased_faces_count {I : Type} [DecidableEq I] (cells : Finset I → Finset (Finset U))
    (face : Finset I) (facet : Finset U) :
    (∑ a ∈ face, (cells (face.erase a)).val).count facet =
      (face.filter fun a => facet ∈ cells (face.erase a)).card := by
  simp only [Multiset.count_sum', count_value_finset, Finset.sum_boole]
  simp

end DistributedAlgorithms.SetAgreementDecisions

namespace DistributedAlgorithms.SetAgreementDecisions

/-- Pointwise parity equality gives the pair-cancellation equation used for
the boundary of a finite cell chain. -/
theorem pair_cancellation_of_count_parity {A : Type} [DecidableEq A]
    (left right : Multiset A)
    (counts : ∀ a, left.count a % 2 = right.count a % 2) :
    ∃ L R : Multiset A, left + (L + L) = right + (R + R) := by
  let joined := left + right
  let halves : Multiset A := ∑ a ∈ joined.toFinset, Multiset.replicate (joined.count a / 2) a
  have halfCount (a : A) : halves.count a = joined.count a / 2 := by
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    by_cases member : a ∈ joined.toFinset
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h
        simp [h]
      · exact fun h => (h member).elim
    · have zero : joined.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using member)
      rw [zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have ne : b ≠ a := fun eq => member (eq ▸ hb)
      simp [ne]
  have double : halves + halves = joined := Multiset.ext.mpr fun a => by
    rw [Multiset.count_add, halfCount, show joined.count a = left.count a + right.count a from
      Multiset.count_add _ _ _]
    have parity := counts a
    omega
  refine ⟨right, halves, ?_⟩
  rw [double]
  dsimp [joined]
  ac_rfl

end DistributedAlgorithms.SetAgreementDecisions
